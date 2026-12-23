import { readdirSync, readFileSync, writeFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { resolve } from 'node:path'

export const root = fileURLToPath(new URL('../', import.meta.url))
export const read = (path) => readFileSync(resolve(root, path), 'utf8').replace(/\r\n/g, '\n')

export function modules(group) {
  return readdirSync(resolve(root, group), { withFileTypes: true })
    .filter(entry => entry.isFile() && entry.name.endsWith('.lean'))
    .map(({ name }) => {
      if (!/^[A-Z][A-Za-z0-9_]*\.lean$/.test(name)) throw Error('Unexpected module ' + name)
      return group + '.' + name.slice(0, -5)
    })
    .sort()
}

export function entry(group, names) {
  const title = group === 'NonlocalKernel'
    ? 'Reusable nonlocal analysis. Import a single submodule for a smaller dependency closure.'
    : 'Paper-specific applications. Importing NonlocalKernel alone never imports this layer.'
  return 'module\n\n' + names.map(n => 'public import ' + n).join('\n') +
    '\n\n/-! ' + title + ' -/\n'
}

export function syncEntries(write = false) {
  for (const group of ['NonlocalKernel', 'Applications']) {
    const names = modules(group)
    const file = group + '.lean'
    const body = entry(group, names)
    if (write) writeFileSync(resolve(root, file), body)
    if (!names.length || read(file) !== body) throw Error('Update ' + file + ' with node scripts/modules.mjs --write')
    console.log(file + ' imports ' + names.length + ' modules.')
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  syncEntries(process.argv.includes('--write'))
}
