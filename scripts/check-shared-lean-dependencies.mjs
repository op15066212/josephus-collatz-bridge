#!/usr/bin/env node
// 只读检查：仅当两个 Lean 工作树共用整个 packages 目录时核对锁和实际检出。
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync, realpathSync } from 'node:fs';
import path from 'node:path';
import { isDeepStrictEqual } from 'node:util';

const read = (dir, file) => readFileSync(path.join(dir, file), 'utf8');
const real = p => realpathSync.native(p);

function packageMap(manifest) {
  const packages = new Map();
  assert.ok(Array.isArray(manifest.packages) && manifest.packages.length, '共享清单没有包');
  for (const pkg of manifest.packages) {
    assert.ok(pkg && typeof pkg.name === 'string' && /^[\w-]+$/.test(pkg.name) &&
      pkg.type === 'git' && typeof pkg.rev === 'string' && /^[a-f0-9]{40}$/.test(pkg.rev) &&
      !packages.has(pkg.name), '共享清单须列出名称唯一、固定 Git 提交的包');
    packages.set(pkg.name, pkg);
  }
  return packages;
}

function verify(a, b, installed) {
  if (a.dir !== b.dir) return null;
  assert.ok(a.toolchain && a.toolchain === b.toolchain, '共享目录的 Lean 工具链不同或为空');
  const left = packageMap(a.manifest);
  const right = packageMap(b.manifest);
  for (const name of new Set([...left.keys(), ...right.keys()])) {
    assert.ok(isDeepStrictEqual(left.get(name), right.get(name)), '共享包锁定条目不同：' + name);
  }
  for (const [name, pkg] of left) {
    assert.equal(installed(a.dir, name), pkg.rev, '共享包的实际 HEAD 与锁定提交不符：' + name);
  }
  return left.size;
}

function checkoutHead(base, name) {
  const dir = path.join(base, name);
  const git = (...args) => execFileSync('git', args, {
    cwd: dir, encoding: 'utf8', timeout: 5000, stdio: ['ignore', 'pipe', 'pipe'],
  }).trim();
  assert.equal(real(git('rev-parse', '--show-toplevel')), real(dir), '不是独立包检出：' + name);
  return git('rev-parse', 'HEAD');
}

function selftest() {
  const rev = 'a'.repeat(40);
  const pkg = { name: 'mathlib', type: 'git', rev, url: 'https://example.invalid/mathlib' };
  const spec = (packages, toolchain = 'lean') => ({ dir: '/shared', toolchain, manifest: { packages } });
  const a = spec([pkg]);
  const head = () => rev;
  assert.equal(verify(a, spec([{ ...pkg }]), head), 1);
  assert.equal(verify(a, { ...a, dir: '/separate' }, () => assert.fail('不应读取独立目录')), null);
  assert.throws(() => verify(a, spec([pkg], 'other'), head), /工具链/);
  assert.throws(() => verify(a, spec([{ ...pkg, rev: 'b'.repeat(40) }]), head), /锁定条目/);
  assert.throws(() => verify(a, spec([{ ...pkg, url: 'other' }]), head), /锁定条目/);
  assert.throws(() => verify(a, spec([pkg, pkg]), head), /名称唯一/);
  assert.throws(() => verify(a, a, () => 'b'.repeat(40)), /实际 HEAD/);
  console.log('shared-lean-dependencies selftest: PASS');
}

function main() {
  const args = process.argv.slice(2);
  if (args.length === 1 && args[0] === '--selftest') return selftest();
  if (args.length !== 2 || args.some(arg => arg.startsWith('--'))) {
    console.error('用法：node scripts/check-shared-lean-dependencies.mjs <工作树一> <工作树二>，或加 --selftest');
    process.exitCode = 2;
    return;
  }
  const [a, b] = args.map(name => {
    const dir = real(path.resolve(name));
    const manifest = JSON.parse(read(dir, 'lake-manifest.json'));
    assert.ok(typeof manifest.packagesDir === 'string' && manifest.packagesDir, '缺少 Lake packagesDir：' + name);
    return { manifest, toolchain: read(dir, 'lean-toolchain').trim(),
      dir: real(path.resolve(dir, manifest.packagesDir)) };
  });
  const count = verify(a, b, checkoutHead);
  console.log(count === null ? 'shared-lean-dependencies: 不适用（两个包目录独立）' :
    'shared-lean-dependencies: PASS（同一工具链，' + count + ' 个共享包锁定条目及实际 HEAD 一致）');
}

try { main(); } catch (error) {
  console.error(error.message);
  process.exitCode = error.code === 'ERR_ASSERTION' || error instanceof SyntaxError ? 1 : 2;
}
