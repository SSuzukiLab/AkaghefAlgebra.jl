'use strict';

(async function () {
  const host = document.getElementById('fixture');
  const content = document.getElementById('content');
  let fixtures = globalThis.__HOPF_FIXTURES__;
  if (!fixtures) {
    try { fixtures = await fetch('./fixtures.json').then(r => r.json()); } catch (_) { fixtures = []; }
  }
  if (!Array.isArray(fixtures) || fixtures.length === 0) {
    content.innerHTML = '<div class="card"><p>No fixtures found. Run <code>julia --project=. scripts/export_elk.jl</code> and then <code>node web/build.mjs</code>.</p></div>';
    return;
  }
  const render = async (index) => {
    [...host.querySelectorAll('button')].forEach((b, i) => b.classList.toggle('active', i === index));
    const fixture = fixtures[index];
    content.innerHTML = '<div class="card">Computing ELK layout…</div>';
    try {
      const result = await globalThis.ElkDiagramBackend.layoutDiagram(fixture.diagram);
      const checks = result.verification;
      const status = checks.ok ? '<span class="ok">PASS</span>' : '<span class="bad">FAIL</span>';
      const lines = globalThis.ElkDiagramBackend.componentLines(fixture.components || {}, fixture.diagram);
      content.innerHTML = `<div class="card"><h2>${escapeHtml(fixture.title || fixture.id)}</h2><div class="meta">${escapeHtml(fixture.side || '')} · ${escapeHtml(fixture.id)} · geometry: ${status}</div><div class="formula">${escapeHtml(fixture.formula || '')}</div><div class="canvas">${globalThis.ElkDiagramBackend.svgString(result, fixture.diagram, fixture.components || {})}</div></div><div class="card"><h3>Alg IR / contractions</h3><pre>${escapeHtml(lines.join('\n'))}</pre><p class="meta">basis: ${escapeHtml(fixture.components?.basis_id || 'unknown')} · Tensor-IR hash: ${escapeHtml(fixture.semantic_hash || fixture.diagram.id)}</p></div><div class="card"><h3>ELK verification</h3><pre class="${checks.ok ? 'ok' : 'bad'}">${escapeHtml(JSON.stringify(checks.diagnostics, null, 2) || '[]')}</pre></div>`;
    } catch (error) {
      content.innerHTML = `<div class="card"><h2>${escapeHtml(fixture.title || fixture.id)}</h2><p class="bad">Unsupported fixture: ${escapeHtml(error.message)}</p></div>`;
    }
  };
  fixtures.forEach((fixture, i) => { const b = document.createElement('button'); b.textContent = `${fixture.title || fixture.id} (${fixture.side || ''})`; b.onclick = () => render(i); host.appendChild(b); });
  await render(0);
  function escapeHtml(value) { return String(value).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&apos;' }[c])); }
})();
