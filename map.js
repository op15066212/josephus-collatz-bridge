'use strict';
const {names, routes} = JSON.parse(document.getElementById('map-data').textContent);
const panel = document.getElementById('selection');
const initial = panel.cloneNode(true);
const chooser = document.getElementById('topics');
const titleOf = n => '#' + n + ' ' + names[n];
for (const n of Object.keys(names)) chooser.add(new Option(titleOf(n), n));
chooser.addEventListener('change', () => {
  location.hash = chooser.value ? 'topic-' + chooser.value : 'all';
});
function node(tag, text) {
  const el = document.createElement(tag);
  el.textContent = text;
  return el;
}
function link(href, text) {
  const a = node('a', text);
  a.href = href;
  return a;
}
function addLinks(label, links) {
  if (!links.length) return;
  const row = node('div', '');
  row.className = 'links';
  row.append(node('strong', label), ...links);
  panel.append(row);
}
function show() {
  const match = /^#(topic|route)-(\d+)$/.exec(location.hash);
  const id = match?.[2];
  const topic = match?.[1] === 'topic' && names[id] ? id : '';
  const route = match?.[1] === 'route' && routes[id];
  chooser.value = topic;
  const related = Object.entries(routes).filter(([, r]) => r.core.includes(topic) || r.support.includes(topic));
  for (const group of document.querySelectorAll('[data-route]')) {
    const key = group.dataset.route;
    const dim = route ? key !== id : related.length > 0 && !related.some(([n]) => n === key);
    group.classList.toggle('dim', dim);
    for (const anchor of group.querySelectorAll('a')) {
      anchor.classList.toggle('current', anchor.getAttribute('href') === location.hash);
    }
  }
  panel.replaceChildren();
  if (topic) {
    panel.append(node('h2', titleOf(id)));
    for (const [field, label] of [['core','核心主题'],['support','支撑研究']]) {
      addLinks(label, related.filter(([, r]) => r[field].includes(topic))
        .map(([key, r]) => link('#route-' + key, key + '　' + r.title)));
    }
    if (!related.length) panel.append(node('p', '这个主题尚未列入八条组合路线。'));
    addLinks('单题', [link('index.html#topic-' + id, '查看成果、证据和限制 →')]);
  } else if (route) {
    panel.append(node('h2', '第' + id + '名　' + route.title), node('p', route.question));
    const toTopic = n => link('#topic-' + n, titleOf(n));
    addLinks('主题组合', route.core.map(toTopic));
    addLinks('支撑研究', route.support.map(toTopic));
  } else {
    panel.append(...initial.cloneNode(true).children);
  }
  const selected = document.querySelector('.network .current');
  const box = document.querySelector('.network');
  if (selected) {
    box.scrollLeft += selected.getBoundingClientRect().left - box.getBoundingClientRect().left - box.clientWidth / 2 + 24;
  } else box.scrollLeft = 0;
  if (panel.getBoundingClientRect().top < 0) panel.scrollIntoView({block:'start'});
}
window.addEventListener('hashchange', show);
show();
