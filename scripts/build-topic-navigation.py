"""Update all public ranking card links from their theme articles."""

import argparse
from html import escape
from pathlib import Path
import re
from urllib.parse import urljoin, urlsplit


ROOT = Path(__file__).resolve().parents[1]
SITE = "https://op15066212.github.io/josephus-collatz-bridge/"
CARD = re.compile(r'<article id="topic-(\d+)"[^>]*>.*?</article>', re.S)
FOOTER = re.compile(r'<div class="refs(?: topic-nav)?">[^\n]*?</div>')
TOPIC_ID = re.compile(r'<(?:span|a)\b[^>]* class="topic-id"[^>]*>([^<]+)</(?:span|a)>')
EVIDENCE = re.compile(r"^\*\*原文及证明入口：\*\*\s*\n((?:- .+\n?)+)", re.M)
LINK = re.compile(r"^- \[([^\]]+)\]\(([^)\s]+)\)$")
GROUPS = (
    ("proof", "证明与证据"),
    ("register", "评分与文献"),
    ("extra", "补充材料"),
    ("related", "相关主题"),
)


def evidence_links(topic: int) -> list[tuple[str, str]]:
    article = ROOT / "docs" / "topics" / f"topic-{topic:02d}.md"
    body = article.read_text(encoding="utf-8")
    block = EVIDENCE.search(body)
    if block is None:
        if "**原文及证明入口：**" in body:
            raise ValueError(f"#{topic}: no proof links after the heading")
        return []
    result = []
    for line in block[1].splitlines():
        link = LINK.fullmatch(line)
        if link is None:
            raise ValueError(f"#{topic}: invalid link row: {line}")
        title, href = link.groups()
        checked = urljoin(SITE + "docs/topics/", href)
        if urlsplit(checked).scheme not in ("http", "https"):
            raise ValueError(f"#{topic}: unsupported link scheme: {href}")
        result.append((title.strip().removesuffix("↗").strip(), checked))
    return result


def canonical(url: str) -> tuple[str, int | None]:
    if url in (SITE, SITE + "index.html"):
        return SITE + "index.html", None
    if url.startswith(SITE):
        if url.startswith(SITE + "#"):
            url = SITE + "index.html" + url[len(SITE):]
        hit = re.fullmatch(re.escape(SITE) + r"index\.html#(?:topic-)?0*(\d+)", url)
        if hit:
            topic = int(hit[1])
            return f"{SITE}index.html#topic-{topic}", topic
    return url, None


def link_group(title: str, href: str, related: int | None) -> str:
    if related is not None:
        return "related"
    if "ResearchRegister.md" in href or re.search(r"评分|文献边界|参考资料", title):
        return "register"
    if ".lean" in urlsplit(href).path or re.search(r"证明|定理|反例|证书|排环|审计|核验|推导|复算", title):
        return "proof"
    return "extra"


def footer(topic: int) -> str:
    offset = 777 if topic >= 55 else 773 if topic >= 52 else 86
    doc = f"#D{offset + topic:05d}"
    parts = [f'<a class="topic-article" href="{doc}">读主题文章与成果</a>']
    used = {SITE + "index.html" + doc}
    groups: dict[str, list[str]] = {key: [] for key, _ in GROUPS}
    for title, href in evidence_links(topic):
        href, related = canonical(href)
        if related == topic or href in used:
            continue
        used.add(href)
        key = link_group(title, href, related)
        if href.startswith(SITE):
            href = href[len(SITE):]
            if href.startswith("index.html#"):
                href = href.removeprefix("index.html")
        groups[key].append(f'<a href="{escape(href, quote=True)}">{escape(title)}</a>')
    for key, label in GROUPS:
        if groups[key]:
            parts.append(f'<span class="topic-link-group" data-link-group="{key}">'
                         f'<b>{label}</b>{"".join(groups[key])}</span>')
    return '<div class="refs topic-nav">' + "".join(parts) + '</div>'


def render(html: str) -> str:
    seen: set[int] = set()

    def card(m: re.Match[str]) -> str:
        topic = int(m[1])
        if topic in seen:
            raise ValueError(f"duplicate topic #{topic}")
        seen.add(topic)
        body, badge_count = TOPIC_ID.subn(
            lambda label: f'<span class="topic-id">{label[1]}</span>', m[0])
        body, footer_count = FOOTER.subn(lambda _: footer(topic), body)
        if (badge_count, footer_count) != (1, 1):
            raise ValueError(f"#{topic}: expected one topic label and one navigation footer")
        return body

    output = CARD.sub(card, html)
    if not seen:
        raise ValueError("no topic cards")
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true", help="verify the checked-in HTML")
    modes.add_argument("--write", action="store_true", help="regenerate the card navigation")
    modes.add_argument("--footers", action="store_true", help="print each generated footer for review")
    args = parser.parse_args()
    file = ROOT / "index.html"
    old = file.read_text(encoding="utf-8")
    new = render(old)
    if args.footers:
        for n, rows in re.findall(r'<article id="topic-(\d+)"[^>]*>(.*?)</article>', new, re.S):
            print(f"{n}\t{FOOTER.search(rows)[0]}")
        return
    if args.write:
        if new != old:
            file.write_text(new, encoding="utf-8", newline="\n")
    elif new != old:
        raise SystemExit("主题卡链接已过期：运行 python scripts/build-topic-navigation.py --write")
    print(f"{len(CARD.findall(new))} topic cards: one article link and ordered evidence groups")


if __name__ == "__main__":
    main()
