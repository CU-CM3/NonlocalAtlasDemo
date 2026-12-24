import { readdirSync, readFileSync, writeFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { resolve } from 'node:path'

export const root = fileURLToPath(new URL('../', import.meta.url))
export const read = (path) => readFileSync(resolve(root, path), 'utf8').replace(/\r\n/g, '\n')
export const groups = ['NonLocalLib.Kernel', 'NonLocalLib.Application']

export function modules(group) {
  if (!groups.includes(group)) throw Error('Unexpected module group ' + group)
  return readdirSync(resolve(root, ...group.split('.')), { withFileTypes: true })
    .filter(entry => entry.isFile() && entry.name.endsWith('.lean'))
    .map(({ name }) => {
      if (!/^[A-Z][A-Za-z0-9_]*\.lean$/.test(name)) throw Error('Unexpected module ' + name)
      return group + '.' + name.slice(0, -5)
    })
    .sort()
}

export function entry(group, names) {
  const title = group === 'NonLocalLib.Kernel'
    ? 'Reusable nonlocal analysis. Import a single submodule for a smaller dependency closure.'
    : 'Paper-specific applications. Importing NonLocalLib alone never imports this layer.'
  return 'module\n\n' + names.map(n => 'public import ' + n).join('\n') +
    '\n\n/-! ' + title + ' -/\n'
}

export function syncEntries(write = false) {
  function check(file, body) {
    if (write) writeFileSync(resolve(root, file), body)
    if (read(file) !== body) throw Error('Update ' + file + ' with node scripts/modules.mjs --write')
  }
  check('NonLocalLib.lean', 'module\n\npublic import NonLocalLib.Kernel\n')
  for (const group of groups) {
    const names = modules(group)
    if (!names.length) throw Error('Empty group ' + group)
    check(group.replaceAll('.', '/') + '.lean', entry(group, names))
    console.log(group + ' imports ' + names.length + ' modules.')
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  syncEntries(process.argv.includes('--write'))
}
