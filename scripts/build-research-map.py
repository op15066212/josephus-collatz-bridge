"""Render the same research network for GitHub and the interactive page."""
from pathlib import Path
from html import escape, unescape
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def render():
    board = (ROOT / "combinations.html").read_text("utf8")
    register = (ROOT / "docs/ResearchRegister.md").read_text("utf8")
    names = dict(re.findall(r"^\| \d+ \| \[#(\d+) (.*?)\]\(topics/", register, re.M))
    rows = re.findall(r'<tr id="route-(\d+)"><td>\d+</td><th scope="row">(.*?)</th>'
                      r'<td class="members">(.*?)</td><td>(.*?)</td>', board)
    routes = {}
    for key, title, members, detail in rows:
        question, _, support = detail.partition('<div class="support">')
        routes[key] = dict(title=unescape(title), question=unescape(question),
                           core=re.findall(r'#topic-(\d+)"', members),
                           support=re.findall(r'#topic-(\d+)"', support))
    if len(names) != 57 or len(routes) != 8:
        raise ValueError("Check the topic inventory and route table")

    colors = ['#264bb5', '#087369', '#9b4522', '#7441a1', '#ad335c', '#256a86', '#76541b', '#365e42']
    # Shared topics keep the same column across routes. Other stops occupy free space.
    cols = [[0, 1, 2, 5, 6], [1, 2, 4, 6, 7], [0, 2, 3, 4, 5, 7],
            [0, 2, 5], [1, 4, 5, 6], [2, 3, 4], [0, 1, 2], [3, 4, 5]]
    positions = [[4, 49, 28, 55, 56], [49, 28, 39, 56, 57], [4, 28, 27, 50, 55, 57],
                 [4, 40, 45], [49, 50, 37, 35], [25, 27, 46], [4, 53, 54], [41, 48, 51]]
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1100 592" role="group" aria-label="八条路线的研究主题与交集">',
           '<style>text{font-family:"Microsoft YaHei","PingFang SC",sans-serif} .stop{font:700 17px Arial,sans-serif;text-anchor:middle}</style>',
           '<rect width="1100" height="592" rx="24" fill="#f7f9ff"/>',
           '<text x="30" y="44" font-size="23" font-weight="700" fill="#172a48">研究地图</text>',
           '<text x="1064" y="43" text-anchor="end" font-size="17" fill="#425575">● 核心主题　○ 支撑研究　┊ 同一主题跨路线出现</text>']
    tracks, stops, compact = [], {}, []
    for i, (key, route) in enumerate(routes.items()):
        color, y = colors[i], 92 + i*65
        if set(map(str, positions[i])) != set(route["core"] + route["support"]):
            raise ValueError(f"Update the map layout for route {key}")
        compact.append(f'<section data-route="{key}"><h3><a href="#route-{key}">'
                       f'{key}　{escape(route["title"])}</a></h3>')
        for role, label in (("core", "核心"), ("support", "支撑")):
            if route[role]:
                links = "".join(f'<a href="#topic-{n}" aria-label="#{n} {escape(names[n])}">#{n}</a>'
                                for n in route[role])
                compact.append(f'<div><span>{label}</span>{links}</div>')
        compact.append('</section>')
        xs = [380 + 94*c for c in cols[i]]
        tracks.append(f'<g data-route="{key}"><a href="#route-{key}" aria-label="路线 {key} {route["title"]}">'
                      f'<rect x="16" y="{y-26}" width="330" height="52" rx="12" fill="white"/>'
                      f'<circle cx="43" cy="{y}" r="17" fill="{color}"/>'
                      f'<text class="stop" x="43" y="{y+6}" fill="white">{key}</text>'
                      f'<text x="72" y="{y+6}" font-size="18" font-weight="600" fill="#18243c">{escape(route["title"])}</text></a>'
                      f'<path d="M346 {y}H{xs[-1]}" fill="none" stroke="{color}" stroke-width="6"/>')
        for x, n in zip(xs, positions[i], strict=True):
            stops.setdefault(n, []).append((x, y))
            core = str(n) in route['core']
            fill, ink = (color, 'white') if core else ('white', color)
            label = escape(f'#{n} {names[str(n)]} · {"核心主题" if core else "支撑研究"}')
            tracks.append(f'<a href="#topic-{n}" aria-label="{label}"><title>{label}</title>'
                          f'<circle cx="{x}" cy="{y}" r="22" fill="{fill}" stroke="{color}" stroke-width="3"/>'
                          f'<text class="stop" x="{x}" y="{y+6}" fill="{ink}">#{n}</text></a>')
        tracks.append('</g>')
    for n, points in stops.items():
        if len(points) > 1:
            x, y = points[0]
            if any(xx != x for xx, _ in points):
                raise ValueError(f"Shared topic #{n} has distinct columns")
            svg.append(f'<path d="M{x} {y}V{points[-1][1]}" stroke="#8698bd" stroke-width="3" stroke-dasharray="5 5"/>')
    svg.extend(tracks + ['</svg>'])
    drawing = '\n'.join(svg) + '\n'
    data = json.dumps(dict(names=names, routes=routes), ensure_ascii=False).replace('<', r'\u003c')
    page = (ROOT / 'scripts/map-template.html').read_text('utf8').replace('<!--network-->', drawing).replace('<!--data-->', data)
    page = page.replace('<!--compact-->', '\n'.join(compact))
    return {'assets/research-map.svg': drawing, 'map.html': page}


if __name__ == "__main__":
    for filename, content in render().items():
        path = ROOT / filename
        if sys.argv[1:] == ['--write']:
            path.write_text(content, 'utf8', newline='\n')
        elif path.read_text('utf8') != content:
            raise SystemExit(f"{filename} needs python scripts/build-research-map.py --write")
