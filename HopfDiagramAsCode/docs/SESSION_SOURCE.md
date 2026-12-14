# Claude session source provenance

## Supplied archive

The failure analysis and corrective doctrine in this bundle were derived from the user-supplied archive:

```text
260903_claude-code-session-export.zip
```

The archive itself is not duplicated inside this implementation bundle. Its provenance is fixed by SHA-256:

```text
eae26754cce1a09efcd85ba1864238bc2c77eed5b137c3941b94a374860acb2a
```

The extracted session contained two JSONL transcripts:

| Extracted file | SHA-256 |
|---|---|
| `73db7a7a-2d1a-41a4-bdc4-c4cf04dcf070.jsonl` | `15dc2a328860982a68881046ce67a7c17ec652f0bb6573bad9863ea0c038611e` |
| `fcd7b4aa-c8e4-478e-8fa2-2e742fb45e0b.jsonl` | `ad9dba45903979a6d8baf6d70929e5a86360caf6766afec9723dac8d66190481` |

The archive and transcript hashes are the authoritative identifiers for the supplied source.

## What was taken from the session

The implementation uses the session only as evidence for engineering corrections:

- the initial full o-graph task mixed topology decoding, Tensor IR, layout, publication, and algebra evaluation;
- named ports such as `in1/out1` became accidental semantic debt;
- a virtual boundary node leaked into geometry and closed open strands;
- image similarity, genus, planarity, and Tutte embedding were promoted beyond their legitimate roles;
- unverified runtime state and stale output viewing led to premature completion claims;
- the migration toward actual edge ends, directed connectivity, and cyclic incidence was substantially correct but needed an isolated benchmark and a complete regression gate.

No mathematical assertion is imported solely because the session stated it. Mathematical laws are encoded independently in `src/axioms.jl` and checked against the supplied Hopf-algebra reference figure and exact finite-dimensional structure constants.

## Corrective authority

When the transcript and this specification differ, the following order applies:

1. explicit decisions in `docs/SPECIFICATION_JA.md`;
2. the exact user-supplied reference `golden/axiom_of_M.reference.pdf`;
3. executable Tensor-IR fixtures and tests;
4. this provenance note and the historical session transcript.
