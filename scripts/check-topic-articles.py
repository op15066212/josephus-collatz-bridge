"""Check that the public ranking, topic articles and result register agree."""

from collections import Counter, defaultdict
from html import unescape
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
TOPICS = ROOT / "docs" / "topics"


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def doc_id(topic: int) -> str:
    if topic >= 55:
        return f"D{777 + topic:05d}"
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
        r"^\| (\d+) \| \[#(\d+) (.*?)\]\(topics/topic-(\d+)\.md\) \| (\d+\.\d{2}) "
        r"\| ([0-4]/[0-4]/[0-4]) \| ([0-4](?:/[0-4]){6}) \| ([\d–]+) \| ([^|]+) \|", register, re.M)
    require(len(rows) == 57 and {int(r[1]) for r in rows} == set(range(1, 58)), "missing or duplicate topic")
    axes = {row[1]: tuple(map(int, (row[5] + "/" + row[6]).split("/"))) for row in rows}
    names = "少特设 保区别 跨域稳定 高压缩 可重复检验 可形式验证 可持续修正".split()
    # One unit is 0.05 points. Keep all comparisons exact.
    weights = (105, 95, 100, 25, 46, 29, 19, 31, 30, 20)
    require(sum(weights[:3]) == 300 and sum(weights) == 500, "weight budget")
    require("105、95、100、25、46、29、19、31、30、20" in register, "weight documentation")
    totals = {n: sum(a*w for a, w in zip(profile, weights)) for n, profile in axes.items()}
    scores = list(totals.values())
    require(len(set(scores)) == len(rows), "duplicate scores: revisit evidence before publishing")
    audit = read(ROOT / "Audit.lean")
    audited = {m.split(".")[-1] for m in re.findall(r"^#print axioms (\S+)", audit, re.M)}
    baseline = sorted(axes, key=totals.get, reverse=True)
    priority = "28 49 56 50 4 55 57 39 27 8".split()
    require(list(axes) == priority + [n for n in baseline if n not in priority], "research priority drift")
    trials = []
    for axis, weight in enumerate(weights):
        for sign in (-1, 1):
            varied = {n: (2*totals[n] + sign*weight*profile[axis], totals[n])
                      for n, profile in axes.items()}
            trials.append(sorted(axes, key=varied.get, reverse=True))
    flips = sum(any(t.index(i) > t.index(j) for t in trials)
                for i, j in zip(baseline, baseline[1:]))
    summary = f"{len(rows)-1} 对相邻主题有 {flips} 对至少换序一次"
    require(summary in register and summary in ranking, "outdated sensitivity summary")
    cards = re.findall(r'<article id="topic-(\d+)" data-score="([^"]+)" data-core="([^"]+)" '
                       r'data-axes="([^"]+)"[^>]*>(.*?)</article>', ranking, re.S)
    require(len(cards) == len(rows), "missing scores on cards")
    for rank, (row, card) in enumerate(zip(rows, cards), 1):
        pos, n, title, link_id, shown, core, raw, interval, why = row
        topic, score, focus, profile, body = card
        exact = f"{totals[n] // 20}.{totals[n] % 20 * 5:02d}"
        base_rank = baseline.index(n) + 1
        places = [base_rank] + [t.index(n)+1 for t in trials]
        span = str(base_rank) if min(places) == max(places) else f"{min(places)}–{max(places)}"
        require(int(pos) == rank and n == topic and int(n) == int(link_id), f"topic order mismatch #{n}")
        require(score == shown == exact and focus == core and profile == raw, f"score mismatch #{n}")
        require(f">第{rank}名</span>" in body and f">{exact}</span>" in body and
                f"<strong>{title}</strong>" in body, f"visible ranking drift #{n}")
        require(f"| #{n} | 第 {rank} 名 · {exact} |" in index, f"topic index score drift #{n}")
        survival, knowledge, existence = axes[n][:3]
        points = sum(w*x for w, x in zip(weights[:3], axes[n]))
        require(interval == span and f"权重试验名次 {span}。" in body and why in unescape(body) and
                f"三问 {points/20:.2f}/60" in body and f"证据 {(totals[n]-points)/20:.2f}/40" in body and
                f"生存 {survival}/4 · 认识 {knowledge}/4 · 存在 {existence}/4" in body, f"rationale or sensitivity drift #{n}")
        evidence = register.split(f"### #{n} {title}\n", 1)
        require(len(evidence) == 2, f"evidence absent #{n}")
        parts = re.findall(r"<li><b>([^<]+)</b> · ([^<]+)</li>", body)
        require(len(parts) == 7, f"missing sub-scores #{n}")
        if axes[n][8] == 4:
            require(parts[5][1] in audited, f"missing formal audit anchor #{n}")
        for (label, anchor), key, mark in zip(parts, names, axes[n][3:]):
            require(label == f"{key} {mark}" and f"{label}（{unescape(anchor)}）" in evidence[1].strip().split("\n\n", 1)[0],
                    f"evidence mismatch #{n} {key}")
    print(f"{len(rows)} unique weighted totals, 2 decimals, {flips} sensitive adjacent pairs")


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
    routes = re.findall(r"^\| (\d) \| (#\d+(?: \+ #\d+)+) \| (.*?) \| (.*?) \|$", read(ROOT / "RESEARCH.md"), re.M)
    combinations = read(ROOT / "combinations.html")
    groups = re.findall(r'<tr id="route-\d"><td>(\d)</td><th scope="row">(.*?)</th>'
                        r'<td class="members">(.*?)</td><td>(.*?)</td>', combinations)
    require(len(routes) == len(groups) == 8, "missing combination")
    for (pos, ids, name, question), (rank, heading, links, prompt) in zip(routes, groups):
        expected = "".join(f'<a href="index.html#topic-{n}">#{n} {titles[int(n)]}</a>'
                           for n in re.findall(r"\d+", ids))
        require((pos, name, question, expected) == (rank, heading, prompt.split("<div")[0], links),
                f"combination drift {pos}")
    overview = read(ROOT / "README.md")
    diagram = re.sub(r"<[^>]*>", "", read(ROOT / "assets/survivor-route.svg"))
    for n in (8, 49, 4, 28, 55, 56):
        require(f"#{n} {titles[n]}" in diagram, f"route diagram title drift #{n}")
    for pos, ids, name, question in routes:
        row = f"| {pos} | {name} | " + " + ".join(
            f"[#{n} {titles[int(n)]}](docs/topics/topic-{int(n):02d}.md)"
            for n in re.findall(r"\d+", ids))
        require(row + " | " + question in overview, f"README route drift {pos}")
    for page in (ranking, combinations):
        for number, label in re.findall(r">#(\d+) ([^<]+)</a>", page):
            require(unescape(label) == titles[int(number)], f"topic label drift #{number}")
    for source in ("README.md", "RESEARCH.md", "docs/ResetLanguage.md", "docs/topics/topic-39.md"):
        for number, label in re.findall(r"\[#(\d+) ([^]\n]+)\]", read(ROOT / source)):
            require(label.split(" · ")[0] == titles[int(number)], f"{source}: label drift #{number}")
    directory = read(ROOT / "RESEARCH.md")
    for n, title in titles.items():
        require(f"[{title}](topic-{n:02d}.md)" in idx, f"index title drift #{n}")
        require(f"/#topic-{n}) | {title} |" in directory, f"directory drift #{n}")
    subprocess.run([sys.executable, "-B", str(ROOT / "scripts/build-research-map.py")], check=True)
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
    require(len(all_keys) == 142 and pending == 4, "review registration and pending counts")
    print(f"{len(titles)} topic articles; {len(all_keys)} registered entries "
          f"({pending} pending); all ranking and catalog links agree")


if __name__ == "__main__":
    main()
