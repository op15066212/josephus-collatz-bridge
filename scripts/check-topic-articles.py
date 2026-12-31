"""Check that the public ranking, topic articles and result register agree."""

from collections import Counter, defaultdict
from html import unescape
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
TOPICS = ROOT / "docs" / "topics"


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def doc_id(topic: int) -> str:
    return f"D{86 + topic:05d}"


def check_local_links(path: Path, body: str) -> None:
    for link in re.findall(r"\]\(<?([^)\s>]+)>?\)", body):
        u = urlsplit(link)
        if u.scheme or link.startswith("//") or not u.path:
            continue
        target = (path.parent / unquote(u.path)).resolve()
        require(target.is_relative_to(ROOT) and target.is_file(),
                f"{path.name}: missing or non-public link {link}")


def check_groups(register: str, ranking: str) -> None:
    rows = re.findall(r"^\| (\d+) \| \[#(\d+) [^\n]+? \| ([0-3]/[1-3]/[1-3]) \| .*? \| 第(\d+)组 \| ", register, re.M)
    require(len(rows) == 51, "missing importance profiles")
    axes = {int(n): tuple(map(int, key.split("/"))) for _, n, key, _ in rows}
    require(len(axes) == len(rows), "duplicate profile")
    remaining = set(axes)
    expected = []
    group = 0
    while remaining:
        group += 1
        front = sorted(n for n in remaining if not any(
            axes[m] != axes[n] and all(a >= b for a, b in zip(axes[m], axes[n]))
            for m in remaining))
        require(bool(front), "no maximal element")
        for n in front:
            expected.append((str(len(expected)+1), str(n), "/".join(map(str, axes[n])), str(group)))
        remaining.difference_update(front)
    require(expected == rows, "register disagrees with dominance order")
    html = re.findall(r'<article id="topic-(\d+)" data-band="(\d+)" data-axes="([^"]+)"[^>]*>(.*?)</article>', ranking, re.S)
    require([(n, b, key) for n, b, key, _ in html] ==
            [(n, b, key) for _, n, key, b in expected], "group order differs on page")
    for pos, (_, band, _, body) in enumerate(html, 1):
        require(f">序{pos}</span>" in body and f">第{band}组</span>" in body, "visible group or position drift")


def main() -> None:
    register = read(ROOT / "docs" / "ResearchRegister.md")
    ranking = read(ROOT / "index.html")
    catalog = read(ROOT / "documents.html")
    cards = re.findall(r'<article id="topic-(\d+)"[^>]*>(.*?)</article>', ranking, re.S)
    titles = {
        int(n): title for n, title in
        re.findall(r"^\| \d+ \| \[#(\d+) (.*?)\]\([^)]+\)", register, re.M)
    }
    require(len(cards) == len(titles) and Counter(int(n) for n, _ in cards) == Counter(titles.keys()),
            "ranking and register contain different or duplicate topics")
    check_groups(register, ranking)
    entries = defaultdict(list)
    all_keys = set()
    for key, topic, state in re.findall(r"^\| (M\d\S*) \| (\d+) \| ([^|]+) \|", register, re.M):
        n = int(topic)
        require(n in titles and key not in all_keys, f"orphan or duplicate register entry {key}")
        all_keys.add(key)
        entries[n].append((key, state.strip() == "待证"))

    doc_rows = re.findall(r'<tr id="(D\d{5})"><td>.*?</td><td><a href="([^"]+)">([^<]+)</a><small>([^<]+)</small>', catalog)
    docs = {i: (href, unescape(title), unescape(source)) for i, href, title, source in doc_rows}
    require(len(doc_rows) == len(docs), "duplicate public document number")
    require(f"共 {len(docs)} 份" in catalog, "public document count is stale")
    index = TOPICS / "topic-index.md"
    idx = read(index)
    require(docs.get(doc_id(52)) == ("index.html#D00138", "数学成果：主题文章目录", "docs/topics/topic-index.md"),
            "missing public topic index")
    require('href="#D00138"' in ranking, "ranking does not link the topic index")
    check_local_links(index, idx)
    require({f.name for f in TOPICS.glob("topic-*.md")} ==
            {index.name, *(f"topic-{n:02d}.md" for n in titles)}, "contents of docs/topics differ from topic inventory")
    pending = 0
    for raw, card in cards:
        n = int(raw)
        doc = doc_id(n)
        path = TOPICS / f"topic-{n:02d}.md"
        title = f"主题 #{n}：{titles[n]}"
        require(docs.get(doc) == (f"index.html#{doc}", title, path.relative_to(ROOT).as_posix()),
                f"catalog does not map #{n} to {path.name}")
        require(re.findall(r'<a class="topic-article" href="([^"]+)">', card) == ["#" + doc],
                f"ranking card #{n} has no unique article link")
        require(idx.count(f"]({path.name})") == 1 and f"../../index.html#{doc}" in idx,
                f"topic index omits #{n}")
        require(re.search(rf"^\| #{n} \| .*? \| {len(entries[n])} \|$", idx, re.M),
                f"topic #{n} count differs from register")
        body = read(path)
        require(body.startswith(f"# 主题 {n}：{titles[n]}\n"), f"{path.name}: title drift")
        require(body.count("\n## 主题介绍\n") == body.count("\n## 主题下的成果\n") ==
                body.count("\n## 仍未解决\n") == 1 and "\n### 1. 主题主结论\n" in body,
                f"{path.name}: incomplete article")
        parts = body.split("\n## 仍未解决\n")
        seen = {}
        for is_pending_section, part in enumerate(parts):
            for h, payload in re.findall(r"^### [^\n]* · \x60(M[^\x60]+)\x60\n(.*?)(?=^### |\Z)", part, re.M | re.S):
                require(h not in seen and "**证据与范围：**" in payload and len(payload.strip()) > 35,
                        f"{path.name}: duplicate entry or missing explanation {h}")
                is_pending = "**状态：待证。**" in payload
                require(is_pending == bool(is_pending_section), f"{h}: pending/result placement differs")
                seen[h] = is_pending
        require(seen == dict(entries[n]), f"#{n}: article's registered results differ from register")
        pending += sum(seen.values())
        check_local_links(path, body)
    print(f"{len(titles)} topic articles; {len(all_keys)} registered entries "
          f"({pending} pending); all ranking and catalog links agree")


if __name__ == "__main__":
    main()
