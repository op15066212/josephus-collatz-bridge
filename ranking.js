'use strict';
const byId = id => document.getElementById(id);
const items = [...document.querySelectorAll('article[data-tier]')];
const levels = [...document.querySelectorAll('[data-level]')];
const query = byId('query');
const kind = byId('kind');
const direction = byId('direction');
const recent = byId('recent');
const empty = byId('empty');
const contents = items.map(item => (item.dataset.direction + ' ' + item.textContent).toLowerCase());
let level = '0';
let onlyNew = false;

function filter() {
  const term = query.value.trim().toLowerCase();
  const id = /^#0*(\d+)$/.exec(term)?.[1];
  let count = 0;
  items.forEach((item, i) => {
    item.hidden = (level !== '0' && item.dataset.tier !== level) ||
      (kind.value !== '' && item.dataset.kind !== kind.value) ||
      (direction.value !== '' && item.dataset.direction !== direction.value) ||
      (onlyNew && !item.hasAttribute('data-new')) ||
      (id ? item.id !== 'topic-' + id : !contents[i].includes(term));
    if (!item.hidden) count++;
  });
  for (const button of levels) button.setAttribute('aria-pressed', String(level === button.dataset.level));
  recent.setAttribute('aria-pressed', String(onlyNew));
  byId('count').textContent = count + ' / ' + items.length + ' 项';
  empty.hidden = count > 0;
  empty.textContent = level === '5' ? '第五层暂无成果。两个猜想都还没有完整证明。' : '没有符合条件的主题。请更换关键词或重置筛选。';
}
function reset() {
  query.value = kind.value = direction.value = '';
  level = '0';
  onlyNew = false;
  filter();
}
function reveal() {
  const target = byId(location.hash.slice(1));
  if (!target?.matches('article[data-tier]')) return;
  if (target.hidden) reset();
  target.querySelector('details').open = true;
  target.scrollIntoView({block:'start'});
}
for (const button of levels) {
  button.addEventListener('click', () => {
    level = button.dataset.level === level ? '0' : button.dataset.level;
    filter();
  });
}
recent.addEventListener('click', () => { onlyNew = !onlyNew; filter(); });
byId('reset').addEventListener('click', reset);
kind.addEventListener('change', filter);
direction.addEventListener('change', filter);
query.addEventListener('input', filter);
window.addEventListener('hashchange', reveal);
for (const link of document.querySelectorAll('a[href^="#topic-"]')) {
  link.addEventListener('click', () => { if (link.hash === location.hash) reveal(); });
}
document.querySelector('.filters').hidden = false;
filter();
reveal();
