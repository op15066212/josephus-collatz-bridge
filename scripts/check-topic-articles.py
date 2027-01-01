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
    return f"D{773 + topic:05d}" if topic >= 52 else f"D{86 + topic:05d}"


def check_local_links(path: Path, body: str) -> None:
    for link in re.findall(r"\]\(<?([^)\s>]+)>?\)", body):
        u = urlsplit(link)
        if u.scheme or link.startswith("//") or not u.path:
            continue
        target = (path.parent / unquote(u.path)).resolve()
        require(target.is_relative_to(ROOT) and target.is_file(),
                f"{path.name}: missing or non-public link {link}")


def check_scores(register: str, ranking: str, index: str) -> None:
    """Independently reproduce the visible fixed-point scores, ranks and sensitivity."""
    rows = re.findall(
        r"^\| (\d+) \| \[#(\d+) (.*?)\]\(topics/topic-(\d+)\.md\) \| (\d+\.\d{6}) "
        r"\| ([0-4](?:/[0-4]){6}) \| ([\d–]+) \| ([^|]+) \|", register, re.M)
    require(len(rows) == 54 and {int(r[1]) for r in rows} == set(range(1, 55)), "missing or duplicate topic")
    axes = {n: tuple(map(int, raw.split("/"))) for _, n, _, _, _, raw, _, _ in rows}
    names = "少特设 保区别 跨域稳定 高压缩 可重复检验 可形式验证 可持续修正".split()
    def value(n: str, axis: int = -1, sign: int = 0) -> int:
        a, b, c, d, e, f, g = axes[n]
        base = (a + b + c + d + e + f + g) * (2 if sign else 1) + sign * axes[n][axis]
        return base * 1000000 + b * 100000 + c * 10000 + a * 1000 + d * 100 + e * 10 + f

    scores = [value(n) for n in axes]
    require(len(set(scores)) == len(rows), "duplicate AWM display scores")
    audit = read(ROOT / "Audit.lean")
    audited = {m.split(".")[-1] for m in re.findall(r"^#print axioms (\S+)", audit, re.M)}
    require(all(x > y for x, y in zip(scores, scores[1:])), "tied or inverted AWM scores")
    require(len(set(s // 10 for s in scores)) < len(scores), "recheck minimum display precision")
    trials = []
    for axis in range(7):
        for sign in (-1, 1):
            varied = {n: value(n, axis, sign) for n in axes}
            require(len(set(varied.values())) == len(rows), "unresolved sensitivity tie")
            trials.append(sorted(axes, key=varied.get, reverse=True))
    flips = sum(any(t.index(i) > t.index(j) for t in trials)
                for i, j in zip(list(axes), list(axes)[1:]))
    require(f"有 {flips} 对至少换序一次" in register, "outdated sensitivity summary")
    require(f"{len(rows)-1} 对相邻主题有 {flips} 对至少换序一次" in ranking,
            "outdated ranking sensitivity summary")
    cards = re.findall(r'<article id="topic-(\d+)" data-score="([^"]+)" data-axes="([^"]+)"[^>]*>(.*?)</article>', ranking, re.S)
    require(len(cards) == len(rows), "missing scores on cards")
    for rank, (row, card) in enumerate(zip(rows, cards), 1):
        pos, n, title, link_id, shown, raw, interval, why = row
        topic, score, profile, body = card
        exact = f"{value(n) // 1000000}.{value(n) % 1000000:06d}"
        places = [rank] + [t.index(n)+1 for t in trials]
        span = str(rank) if min(places) == max(places) else f"{min(places)}–{max(places)}"
        require(int(pos) == rank and n == topic and int(n) == int(link_id), f"topic order mismatch #{n}")
        require(score == shown == exact and profile == raw, f"AWM calculation mismatch #{n}")
        require(f">第{rank}名</span>" in body and f">{exact}</span>" in body and
                f"<strong>{title}</strong>" in body, f"visible ranking drift #{n}")
        require(f"| #{n} | 第 {rank} 名 · {exact} |" in index, f"topic index score drift #{n}")
        require(interval == span and f"权重试验名次 {span}。" in body and why in body and
                f"基本分 {sum(axes[n])}/28" in body, f"rationale or sensitivity drift #{n}")
        evidence = register.split(f"### #{n} {title}\n", 1)
        require(len(evidence) == 2, f"evidence absent #{n}")
        parts = re.findall(r"<li><b>([^<]+)</b> · ([^<]+)</li>", body)
        require(len(parts) == 7, f"missing sub-scores #{n}")
        if axes[n][5] == 4:
            require(parts[5][1] in audited, f"missing formal audit anchor #{n}")
        for (label, anchor), key, mark in zip(parts, names, axes[n]):
            require(label == f"{key} {mark}" and f"{label}（{unescape(anchor)}）" in evidence[1].strip().split("\n\n", 1)[0],
                    f"evidence mismatch #{n} {key}")
    print(f"{len(rows)} unique AWM totals, 6 decimals, {flips} sensitive adjacent pairs")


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
    require(docs.get("D00138") == ("index.html#D00138", "数学成果：主题文章目录", "docs/topics/topic-index.md"),
            "missing public topic index")
    require('href="#D00138"' in ranking, "ranking does not link the topic index")
    check_scores(register, ranking, idx)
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
    require(len(all_keys) == 111 and pending == 3, "review registration and pending counts")
    print(f"{len(titles)} topic articles; {len(all_keys)} registered entries "
          f"({pending} pending); all ranking and catalog links agree")


if __name__ == "__main__":
    main()
