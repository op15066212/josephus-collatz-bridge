// 浏览器回归：node scripts/test-ranking.mjs [页面路径或网址 ...]
// 在 scripts/ 执行 npm ci --ignore-scripts，测试使用本机 Chrome。
import assert from 'node:assert/strict';
import {
  constructTable, tableFeatures, columnFacetingFeature, columnFilteringFeature,
  createCoreRowModel, createFilteredRowModel, createFacetedRowModel,
  createFacetedUniqueValues, filterFns,
} from '@tanstack/table-core';
import {storeReactivityBindings} from '@tanstack/table-core/store-reactivity-bindings';
import { chromium } from 'playwright';
import { createRequire } from 'node:module';
import { pathToFileURL } from 'node:url';
const require = createRequire(import.meta.url);

function check() {
  const get = id => document.getElementById(id);
  const direction = get('direction'), kind = get('kind'), query = get('query');
  const recent = get('recent');
  const cards = [...document.querySelectorAll('article[id^="topic-"]')];
  const levels = [...document.querySelectorAll('button[data-level],button[data-tier]')];
  const assert = (ok, reason) => { if (!ok) throw Error(reason); };
  assert(cards.length && new Set(cards.map(c => c.id)).size === cards.length, '主题号重复或为空');
  const data = cards.map(c => ({id:c.id, level:c.dataset.tier || c.dataset.level,
    area:c.dataset.direction, type:c.dataset.kind || c.dataset.category, fresh:c.hasAttribute('data-new')}));
  const levelOf = b => b.dataset.level || b.dataset.tier;
  const values = select => [...select.options].map(o => o.value);
  const number = node => Number(node.textContent.split(' · ').at(-1));
  const set = (el, value, event = 'change') => {
    el.value = value;
    el.dispatchEvent(new Event(event, {bubbles:true}));
    assert(el.value === value, '选项值意外改变：' + value);
  };
  const areas = values(direction), types = values(kind);
  let cases = 0;
  for (const [word, allowed] of [['',data],['时间',data.filter(c=>['topic-31','topic-45','topic-51','topic-52'].includes(c.id))],['#999999',[]]]) {
    get('reset').click();
    set(query,word,'input');
    const freshModes = recent ? [false,true] : [false];
    for (const fresh of freshModes) {
      if (fresh) recent.click();
      for (const level of ['0', ...levels.map(levelOf).filter(x => x !== '0')]) {
        const button = levels.find(b => levelOf(b) === level);
        if (level !== '0') button.click();
        for (const area of areas) {
          set(direction,area);
          for (const type of types) {
            set(kind,type);
            const expected = (a,t,l,f) => allowed.filter(c=>(!a || c.area===a) && (!t || c.type===t)
              && (l==='0'||l===c.level) && (!f||c.fresh));
            const visible = expected(area,type,level,fresh);
            const ids = cards.filter(c=>!c.hidden).map(c=>c.id);
            const context = [word,area,type,level,fresh].join('/');
            assert(ids.join() === visible.map(c=>c.id).join(), '结果不符 '+context);
            assert(get('count').textContent === ids.length+' / '+cards.length+' 项','总数 '+context);
            for (const select of [direction,kind]) {
              let total = 0;
              for (const option of select.options) {
                const want = select === direction ? expected(option.value,type,level,fresh)
                  : expected(area,option.value,level,fresh);
                assert(number(option) === want.length,'选项 '+option.textContent+' '+context);
                if (option.value) total += number(option);
              }
              assert(total === number(select.options[0]),'分组之和 '+context);
            }
            for (const b of levels) assert(Number(b.querySelector('b').textContent) ===
              expected(area,type,levelOf(b),fresh).length, '层级 '+context);
            if (recent) assert(number(recent) === expected(area,type,level,true).length,'近期 '+context);
            cases++;
          }
        }
        if (level !== '0') button.click();
      }
    }
  }
  get('reset').click();
  assert(cards.every(c=>!c.hidden) && !direction.value && !kind.value && !query.value,'重置失败');
  assert(document.documentElement.scrollWidth<=innerWidth,'横向越界');
  return {count:cards.length,cases};
}

// 用 TanStack 的分面模型单独复算，在 Node 端运行，不向页面发送依赖。
async function compareFacets(frame) {
  const data = await frame.locator('article[id^="topic-"]').evaluateAll(cards => cards.map(c => ({
    id: c.id, direction: c.dataset.direction, kind: c.dataset.kind || c.dataset.category,
    level: c.dataset.tier || c.dataset.level, recent: c.hasAttribute('data-new'),
  })));
  const isPublic = await frame.locator('#recent').count() > 0;
  const samples = [{}, {time:true}, {time:true,kind:'新方法'}, {direction:'下降与停时'},
    {level:'4',direction:'下降与停时'}, {level:'5'}, {kind:'应用'}, {time:true,level:'3'}];
  if (isPublic) samples.push({recent:true}, {recent:true, time:true});
  for (const {time,...chosen} of samples) {
    const table = constructTable({
      data: time ? data.filter(c=>['topic-31','topic-45','topic-51','topic-52'].includes(c.id)) : data,
      columns: ['direction','kind','recent','level'].map(accessorKey=>({accessorKey,filterFn:'equals'})),
      state: {columnFilters:Object.entries(chosen).map(([id,value])=>({id,value}))},
      features: tableFeatures({
        coreReactivityFeature:storeReactivityBindings(), columnFilteringFeature, columnFacetingFeature,
        filterFns: {equals:filterFns.equals},
        coreRowModel:createCoreRowModel(), filteredRowModel:createFilteredRowModel(),
        facetedRowModel:createFacetedRowModel(), facetedUniqueValues:createFacetedUniqueValues(),
      }),
    });
    const actual = await frame.evaluate(({time,chosen}) => {
      document.querySelector('#reset').click();
      if(time){const q=document.querySelector('#query'); q.value='时间';q.dispatchEvent(new Event('input'));}
      if(chosen.recent) document.querySelector('#recent').click();
      if(chosen.level) document.querySelector('button[data-level="'+chosen.level+'"],button[data-tier="'+chosen.level+'"]').click();
      for (const id of ['kind','direction']) if(chosen[id]) {
        const el=document.getElementById(id);el.value=chosen[id];el.dispatchEvent(new Event('change'));
      }
      const counts = id => Object.fromEntries([...document.getElementById(id).options].map(o=>[o.value,Number(o.textContent.split(' · ').at(-1))]));
      return { direction:counts('direction'),kind:counts('kind'),
        ids:[...document.querySelectorAll('article:not([hidden])')].map(x=>x.id) };
    },{time,chosen});
    assert.deepEqual(actual.ids,table.getFilteredRowModel().rows.map(r=>r.original.id));
    for(const id of ['direction','kind']) {
      const col=table.getColumn(id), counts=col.getFacetedUniqueValues();
      assert.equal(actual[id][''],col.getFacetedRowModel().rows.length);
      for (const [value,n] of Object.entries(actual[id])) if(value)
        assert.equal(n,counts.get(value)||0, JSON.stringify({time, chosen, id, value, expected:[...counts]}));
    }
  }
  await frame.locator('#reset').click();
  return samples.length;
}

async function accessibility(frame) {
  await frame.addScriptTag({path:require.resolve('axe-core/axe.min.js')});
  const failures = await frame.evaluate(async () => {
    const report = await window.axe.run(document.querySelector('.filters') || document.querySelector('.controls'),
      {runOnly:{type:'tag',values:['wcag2a','wcag2aa','wcag21aa','wcag22aa']}});
    return report.violations.map(v=>[v.id,v.nodes.map(n=>n.target)]);
  });
  assert.deepEqual(failures,[]);
}

const urls = process.argv.slice(2);
if (!urls.length) urls.push(new URL('../index.html',import.meta.url).href);
const browser = await chromium.launch({channel:'chrome'});
try {
  for (const url of urls) {
    const page = await browser.newPage({viewport:{width:390,height:844}});
    const errors = [];
    page.on('pageerror', error => errors.push(error.message));
    await page.goto(/^(https?|file):/.test(url) ? url : pathToFileURL(url).href);
    const frame = page.frames().find(f => f.parentFrame()) || page;
    await frame.locator('#query').waitFor({timeout:8000});
    const result = await frame.evaluate(check);
    const crossChecks = await compareFacets(frame);
    await accessibility(frame);
    if (await frame.locator('#document-result').count()) {
      const vision = '我现在认为，最值得我们创造的数学，是一套能够解释不同世界为什么能够逃离、为什么不能逃离，以及逃离必须牺牲什么的理论。';
      const question = '一个由极其简单的规则产生的世界，如果想永远逃离已经认识的结构，它究竟需要付出什么代价？';
      assert.ok(await frame.locator('#vision').isHidden());
      assert.ok(await frame.locator('#rank').isVisible());
      await frame.locator('.site-links [data-page="vision"]').click();
      await frame.locator('#vision').waitFor();
      assert.ok(await frame.locator('#rank').isHidden());
      const hero = await frame.locator('#vision').innerText();
      assert.ok(hero.includes(question) && hero.includes('研究愿景') && hero.includes(vision));
      const conjecture = frame.locator('#vision #conjecture');
      assert.equal(await conjecture.locator('h2').innerText(), '我最看好的方向');
      assert.equal(await conjecture.locator('li').count(), 4);
      assert.ok((await conjecture.innerText()).includes('研究猜想 · 未证明'));
      assert.equal(await conjecture.locator('strong').innerText(), '在适当条件下，永久逃离所需的代价可以转移，却不能同时消除。');
      for (const id of ['D00001', 'D00006', 'D00008', 'D00138', 'D00718']) {
        await frame.evaluate(key => { location.hash = key; }, id);
        await frame.locator('#reading .original').filter({hasText:id}).waitFor();
        await frame.locator('.prose').getByText(vision, {exact:false}).first().waitFor({timeout:5000});
        const body = await frame.locator('.prose').innerText();
        assert.ok(body.includes(question) && body.includes(vision), 'vision drift '+id);
      }
      await frame.locator('#reading .bar a').first().click();
      const list = frame.locator('article[data-score]:not([hidden])');
      const field = frame.locator('#query');
      for (const width of [320, 390, 768, 1280]) {
        await page.setViewportSize({width, height:844});
        const clipped = await list.evaluateAll(nodes => nodes.filter(node => {
          const score = node.querySelector('.score');
          const rect = score.getBoundingClientRect();
          return rect.left < 0 || rect.right > innerWidth || score.scrollWidth > score.clientWidth + 1;
        }).map(node => node.id));
        assert.deepEqual(clipped, [], 'score overflow at '+width);
      }
      await page.setViewportSize({width:390, height:844});
      const cards = await list.evaluateAll(nodes => nodes.map(node => ({
        id: node.id,
        rank: node.querySelector('.position').innerText,
        score: node.querySelector('.score').innerText,
        core: node.dataset.core.split('/').map(Number),
        axes: node.dataset.axes.split('/').map(Number),
      })));
      assert.equal(cards.length, 57);
      for (const [i, card] of cards.entries()) {
        const [a,b,c,d,e,f,g] = card.axes;
        const [survival, knowledge, existence] = card.core;
        const cents = 525*survival + 475*knowledge + 500*existence + 125*a + 230*b + 145*c + 95*d + 155*e + 150*f + 100*g;
        assert.equal(card.score, (cents/100).toFixed(2));
        assert.equal(card.rank, '第'+(i+1)+'名');
        if (i > 10) assert(Number(cards[i-1].score) > Number(card.score));
      }
      assert.deepEqual(cards.slice(0,10).map(c => c.id), [28,49,56,50,4,55,57,39,27,8].map(n => 'topic-'+n));
      const combo = await browser.newPage();
      await combo.goto(await frame.locator('nav a[href="combinations.html"]').first().evaluate(a => a.href));
      const routes = combo.locator('#combinations tbody tr');
      const nav = '.site-nav a';
      const expected = await frame.locator(nav).allTextContents();
      assert.deepEqual(expected.slice(1, 7), ['单题榜','研究地图','组合排行榜','文档索引','五站演算','研究愿景']);
      const probe = await browser.newPage();
      for (const [key, path] of Object.entries({
        rank:'index.html#rank', map:'map.html', routes:'combinations.html',
        docs:'documents.html', experiment:'experiment.html', vision:'index.html?view=vision#vision',
      })) {
        await probe.goto(new URL(path, combo.url()).href);
        assert.deepEqual(await probe.locator(nav).allTextContents(), expected);
        assert.equal(await probe.locator('.site-nav [aria-current="page"]').getAttribute('data-page'), key);
        for (const width of [320, 390, 768, 1280]) {
          await probe.setViewportSize({width, height:844});
          assert.ok(await probe.evaluate(() => document.documentElement.scrollWidth <= innerWidth), key+' overflow '+width);
        }
      }
      await probe.close();
      for (const width of [320, 390, 768, 1280]) {
        await combo.setViewportSize({width, height:844});
        assert.ok(await combo.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
        if (width <= 768) {
          assert.ok(await routes.evaluateAll(rows => rows.every(row => {
            const members = row.querySelector('.members').getBoundingClientRect();
            const question = row.lastElementChild.getBoundingClientRect();
            return Math.abs(members.width-question.width) < 1;
          })), 'mobile topic links must fill the question column');
        }
      }
      assert.deepEqual(await routes.evaluateAll(rows => rows.map(row =>
        [...row.querySelectorAll('.members a')].map(link => Number(link.hash.slice(7))))),
        [[49,4,28],[49,39,28],[4,27,28],[4,40,45],[49,50,37,35],[25,27,46],[4,53,54],[41,48,51]]);
      await field.fill('第3名');
      assert.equal(await list.count(), 1);
      assert.equal(await list.first().getAttribute('id'), cards[2].id);
      await routes.first().locator('a[href="index.html#topic-49"]').click();
      await combo.locator('#topic-49 details[open]').waitFor({timeout:5000});
      await combo.goto(new URL('map.html#topic-28', combo.url()).href);
      await combo.locator('#selection a[href="#route-1"]').waitFor();
      assert.equal(await combo.locator('#selection a[href^="#route-"]').count(), 3);
      assert.equal(await combo.locator('.network .current').count(), 3);
      await combo.locator('#selection a[href="#route-1"]').click();
      await combo.locator('#selection a[href="#topic-55"]').waitFor();
      assert.equal(await combo.locator('#selection a').count(), 5);
      await combo.setViewportSize({width:320, height:844});
      assert.ok(await combo.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
      await combo.locator('.compact-map [data-route="1"] a[href="#topic-55"]').click();
      await combo.locator('#selection a[href="#route-1"]').waitFor();
      assert.equal(await combo.locator('.compact-map a.current').count(), 2);
      await combo.selectOption('#topics', '1');
      await combo.getByText('这个主题尚未列入八条组合路线。').waitFor();
      await combo.selectOption('#topics', '4');
      await combo.locator('#selection a[href="#route-7"]').waitFor();
      assert.equal(await combo.locator('#selection a[href^="#route-"]').count(), 4);
      await combo.close();
      await field.fill('#4');
      assert.equal(await list.count(), 1);
      assert.equal(await list.first().getAttribute('id'), 'topic-4');
      const detail = list.first().locator('details');
      const wasOpen = await detail.evaluate(n => n.open);
      await detail.locator('summary').click();
      assert.equal(await detail.evaluate(n => n.open), !wasOpen);
      await detail.locator('summary').click();
      await frame.locator('#reset').click();
      const search = frame.locator('#query');
      const direct = frame.locator('#document-result a');
      const name = '固定一个起点，所有时刻的同步来路合起来有多大？';
      for (const term of ['D00078','Ｄ０００７８','SyncClass.md',name]) {
        await search.fill(term);
        assert.equal(await direct.getAttribute('href'),'#D00078');
        assert.ok(await direct.isVisible());
      }
      await search.fill('D99999');
      assert.ok(!await direct.isVisible());
      await search.fill('D00078');
      await search.press('Enter');
      const heading = frame.locator('#reading h1');
      await heading.waitFor({timeout:7000});
      assert.equal(await heading.innerText(),name);
      assert.match(await frame.locator('.prose').innerText(),/定理三（最大奇轮数）/);
      assert.ok((await frame.locator('.original').getAttribute('href')).endsWith('/blob/main/docs/SyncClass.md'));
      assert.ok(await frame.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
      await frame.locator('#reading .bar a').first().click();
      await search.waitFor();
      assert.equal(await search.inputValue(),'D00078');
      await frame.locator('#topic-28 details').evaluate(d => { d.open = true; });
      await frame.locator('#topic-28 a[href="#D00078"]').click({timeout:4000});
      await heading.waitFor({timeout:5000});
      assert.equal(await heading.innerText(),name);
      await frame.locator('#reading .bar a').first().click();
      await frame.locator('#reset').click();
      assert.ok(!await direct.isVisible());
      await frame.evaluate(() => { location.hash = 'D00825'; });
      await frame.locator('#reading .original').filter({hasText:'D00825'}).waitFor();
      await frame.locator('.prose').getByText('M52-SWAP', {exact:true}).first().waitFor();
      assert.match(await frame.locator('.prose').innerText(), /M52-BUDGET/);
      for (const [key, entry] of [['D00832', 'M55-CUT'], ['D00833', 'M56-CHAOS'], ['D00834', 'M57-HIT'], ['D00125', 'M39-CELLS'], ['D00114', 'M28-CROSS'], ['D00090', 'M04-PREFIX'], ['D00826', 'M53-MIN'], ['D00827', 'M54-LOWER'], ['D00827', 'M54-ORDER'], ['D00135', 'M49-SEAT-57'], ['D00126', 'M40-FIVE'], ['D00090', 'M04-FOREST'], ['D00090', 'M04-PEAK'], ['D00114', 'M28-JOINT'], ['D00114', 'M28-A6'], ['D00135', 'M49-SEAT-58']]) {
        await frame.evaluate(id => { location.hash = id; }, key);
        await frame.locator('.prose').getByText(entry, {exact:true}).first().waitFor();
      }
      // Check the wide numerical and prose tables in the bundled reader.
      for (const id of ['D00717', 'D00718', 'D00066']) {
        await frame.evaluate(key => { location.hash = key; }, id);
        await frame.locator('#reading .original').filter({hasText:id}).waitFor();
        await frame.locator('.prose table.long-text:has(th:nth-child(5))').first().waitFor();
        for (const width of [320, 390, 700, 768, 1280]) {
          await page.setViewportSize({width, height:844});
          const failures = await frame.evaluate(() => {
            const bad = [];
            for (const table of document.querySelectorAll('.prose table:has(th:nth-child(5))')) {
              if (table.scrollWidth > table.clientWidth + 1) bad.push('wide table');
              const headers = table.tHead.rows[0].cells;
              for (const cell of table.querySelectorAll('td')) {
                const label = cell.querySelector('.column-label');
                if (!label || label.textContent !== headers[cell.cellIndex].textContent ||
                    label.getAttribute('aria-hidden') !== 'true') bad.push('column label');
                if (cell.scrollWidth > cell.clientWidth + 1) bad.push('clipped text');
              }
            }
            return bad;
          });
          assert.deepEqual(failures, [], id+' at '+width);
        }
      }
    }
    console.log(url, result, {crossChecks, axe:'PASS'});
    if (errors.length) throw Error(errors.join('; '));
    await page.close();
  }
} finally { await browser.close(); }
