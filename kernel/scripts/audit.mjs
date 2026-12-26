// Run with Node 22+ in a checkout with Lean, Lake, Git and the pinned packages.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdirSync, readFileSync, writeFileSync, existsSync, renameSync } from 'node:fs'
import { resolve } from 'node:path'
import { root, read, syncEntries } from './modules.mjs'
import { hash, entryNames } from './records.mjs'
import { sourceHashes, sources, verifyReport, collect, counts } from './report.mjs'

const flags = process.argv.slice(2)
const atlasIndex = flags.indexOf('--atlas')
const atlas = atlasIndex < 0 ? null : JSON.parse(readFileSync(flags[atlasIndex + 1], 'utf8'))
const write = flags.includes('--write')
const targets = JSON.parse(read('targets.json'))
const receipt = resolve(root, 'audit.json')
const scratch = resolve(root, '.scratch')
mkdirSync(scratch, { recursive: true })
if (!flags.includes('--entries-only')) syncEntries()

function run(tool, args, environment = {}) {
  const result = spawnSync(tool, args, {
    cwd: root, encoding: 'utf8', windowsHide: true, maxBuffer: 32 * 1024 * 1024,
    env: { ...process.env, ...environment, LEAN_NUM_THREADS: process.env.LEAN_NUM_THREADS || '2' },
  })
  if (result.error) throw result.error
  const output = result.stdout + result.stderr
  if (result.status !== 0 || /^(?:.*\bwarning:|error:)/m.test(output)) {
    const diagnostics = output.split(/\r?\n/).filter(l => /^(?:.*\bwarning:|error:)/.test(l))
    throw Error(tool + ' ' + args.join(' ') + '\n' + diagnostics.slice(0, 25).join('\n') +
      '\n' + output.slice(-14000))
  }
  return result.stdout.trim()
}

function checkPackages() {
  for (const pkg of JSON.parse(read('lake-manifest.json')).packages) {
    const p = '.lake/packages/' + pkg.name
    const git = (...a) => run('git', ['-C', p, ...a])
    assert.equal(git('rev-parse', 'HEAD'), pkg.rev, 'Package revision: ' + pkg.name)
    assert.equal(git('status', '--porcelain', '--untracked-files=no'), '', 'Modified dependency: ' + pkg.name)
  }
}

function audit() {
  const files = sourceHashes()
  const src = sources()
  console.log('Running the joint Lean build.')
  run('lake', ['build', 'NonLocalLib', '+NonLocalLib.Application'])
  checkPackages()
  // Load every proof term explicitly. Public imports provide the names and
  // notation used to print public types without scanning thousands of private
  // namespaces for each identifier. Inspect.lean uses this view for printing only.
  const inspector = ['module', 'public import Lean',
    ...entryNames().map(n => 'public import ' + n), ...entryNames().map(n => 'import all ' + n),
    read('scripts/Inspect.lean')].join('\n')
  const script = resolve(scratch, 'Inspect.lean')
  writeFileSync(script, inspector)
  const rawFile = resolve(scratch, 'constants.json')
  // A previous successful run cannot stand in for a failed or empty inspection.
  writeFileSync(rawFile, '')
  // All slices load the identical private environment. Only the set of modules
  // inspected for emission differs. No records are read from a previous audit.
  const sizeFlag = flags.find(f => f.startsWith('--batch-size='))
  const groupSize = sizeFlag ? Number(sizeFlag.slice('--batch-size='.length)) : (process.platform === 'win32' ? 250 : entryNames().length)
  assert(Number.isSafeInteger(groupSize) && groupSize >= 1, 'Invalid batch size')
  const total = entryNames().length
  assert(total > 0 && Number.isSafeInteger(total))
  const archive = resolve(scratch, 'batches')
  mkdirSync(archive, {recursive: true})
  const LEAN_PATH = run('lake', ['env', 'node', '-p', 'process.env.LEAN_PATH'])
  assert(LEAN_PATH && LEAN_PATH !== 'undefined', 'Lake did not return a search path')
  const batches = []
  const names = new Set()
  let rows = 0
  let repeats = 0
  for(let lo=0; lo<total; lo+=groupSize) {
    const hi = Math.min(total,lo+groupSize)
    console.log('Inspecting modules ' + (lo+1) + ' through ' + hi + ' of ' + total)
    writeFileSync(rawFile,'')
    console.log(run('lean', ['.scratch/Inspect.lean'], {
      LEAN_PATH, NL_AUDIT_FIRST: String(lo), NL_AUDIT_PAST: String(hi),
    }))
    const batch = JSON.parse(readFileSync(rawFile,'utf8'))
    assert.equal(batch.first, lo)
    assert.equal(batch.past, hi)
    assert.equal(batch.modules.length, total)
    if (lo === 0) {
      assert.deepEqual(batch.modules.map(m=>m.name).sort(), entryNames().sort())
    } else {
      assert.equal(batch.lean, batches[0].lean)
      assert.equal(batch.leanCommit, batches[0].leanCommit)
      assert.deepEqual(batch.modules, batches[0].modules)
    }
    const active = new Set(batch.modules.slice(lo,hi).map(m=>m.name))
    assert.equal(active.size,hi-lo)
    for(const d of batch.declarations) {
      assert(active.has(d.module), 'Declaration outside its partition')
      assert(!names.has(d.name), 'Duplicate declaration between partitions: '+d.name)
      names.add(d.name)
    }
    assert.deepEqual(sourceHashes(), files, 'Source changed during inspection')
    batches.push(batch)
    rows += batch.declarations.length
    repeats += batch.repeats
    writeFileSync(resolve(archive,'batch-'+lo+'-'+hi+'.json'),JSON.stringify(batch))
    console.log(hi,'modules complete,',rows,'declarations,',repeats,'generated duplicates checked')
  }
  const raw={
    lean:batches[0].lean,leanCommit:batches[0].leanCommit,modules:batches[0].modules,
    declarations:batches.flatMap(b=>b.declarations),
    mathlib:[...new Set(batches.flatMap(b=>b.mathlib))].sort(),
  }
  writeFileSync(rawFile,JSON.stringify(raw))
  console.log('Lean inspected',rows,'declaration records,',repeats,'identical generated repeats in',total,'project modules.')
  checkPackages()
  const checked = collect(raw, src, targets)
  assert.deepEqual(sourceHashes(), files, 'Source changed during inspection. Run the audit again.')
  const data = { schema: 1, ...checked, counts: counts(checked, targets), files }
  const report = { ...data, digest: hash(JSON.stringify(data)) }
  verifyReport(report, targets, atlas)
  if (write) {
    const next = resolve(scratch, 'next.json')
    writeFileSync(next, JSON.stringify(report, null, 2) + '\n')
    renameSync(next, receipt)
  } else {
    assert(existsSync(receipt), 'Missing audit.json')
    assert.equal(read('audit.json'), JSON.stringify(report, null, 2) + '\n',
      'Audit changed. Review the differences before using --write.')
  }
  return report
}

assert(!flags.includes('--verify-only') || !write, '--verify-only cannot write')
const result = flags.includes('--verify-only') ? JSON.parse(read('audit.json')) : audit()
verifyReport(result, targets, atlas)
console.log(flags.includes('--verify-only') ? 'Checked receipt and hashes only.' : 'Checked compiled declarations.')
console.log(result.digest, result.counts)
