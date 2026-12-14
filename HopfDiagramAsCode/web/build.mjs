import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import backendApi from './elk_backend.js';

const webDir = path.dirname(fileURLToPath(import.meta.url));
const outputDir = path.resolve(process.argv[2] || path.join(webDir, 'generated'));
const fixturePath = path.join(webDir, 'fixtures.json');
if (!fs.existsSync(fixturePath)) throw new Error(`missing ${fixturePath}; run scripts/export_elk.jl first`);
const fixtures = JSON.parse(fs.readFileSync(fixturePath, 'utf8'));
const page = fs.readFileSync(path.join(webDir, 'index.html'), 'utf8');
const backend = fs.readFileSync(path.join(webDir, 'elk_backend.js'), 'utf8');
const app = fs.readFileSync(path.join(webDir, 'app.js'), 'utf8');
const elk = fs.readFileSync(path.join(webDir, 'node_modules/elkjs/lib/elk.bundled.js'), 'utf8');
const withoutScripts = page.replace(/\s*<script src="\.\/node_modules\/elkjs\/lib\/elk\.bundled\.js"><\/script>\s*<script src="\.\/elk_backend\.js"><\/script>\s*<script src="\.\/app\.js"><\/script>/, '');
const inline = withoutScripts.replace('</body>', () => `<script>\n${elk}\n</script><script>\n${backend}\n</script><script>\nglobalThis.__HOPF_FIXTURES__ = ${JSON.stringify(fixtures)};\n${app}\n</script></body>`);
fs.mkdirSync(outputDir, { recursive: true });
fs.writeFileSync(path.join(outputDir, 'index.html'), inline);
const results=[];
for(const fixture of fixtures){
  const record=await backendApi.layoutDiagram(fixture.diagram);
  fs.writeFileSync(path.join(outputDir,`${fixture.id}.svg`),backendApi.svgString(record,fixture.diagram));
  results.push({id:fixture.id,ok:record.verification.ok,diagnostics:record.verification.diagnostics,edges:fixture.diagram.edges.length,vertices:fixture.diagram.vertices.length,boundary_ends:fixture.diagram.boundaries.reduce((n,b)=>n+b.cyclic_incidence.length,0)});
}
const report = { fixture_count: fixtures.length, passed:results.filter(x=>x.ok).length, results, output: path.join(outputDir, 'index.html'), elk: 'elkjs@0.12.0', generated_by: 'web/build.mjs' };
fs.writeFileSync(path.join(outputDir, 'verification.json'), JSON.stringify(report, null, 2) + '\n');
console.log(JSON.stringify(report));
if(results.some(x=>!x.ok))process.exitCode=1;
