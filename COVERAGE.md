# Coverage, Earth science, to Mathlib Standard
Date: 2 Dec 2026.
Repo proposed: richardsondx/lean-earth-science.
Rule: a claim needs a definition before Lean can check it.
Rule: phases run in order: floor, core, then advanced.

## Boundary owner decisions for this field
- Owns: geology, tectonics, seismology, hydrology, oceanography, glaciology. Watches: climate for long term change claims.
- Climate science owns long term climate change and attribution. Astronomy owns planetary formation. Physics owns wave and fluid laws.
- PROGRAM.md holds the full map. This file follows that map.

## What exists today, honest note
- Mathlib holds geometry, analysis, and differential equations that this field needs. Physics in Lean holds fluid dynamics and mechanics starters, per its audit. No checked broad earth science library was verified in this run. Climate models in other languages exist, but they are not Lean libraries.
- Items marked unverified need a live check before any claim.
- This run did no web check and no Lean build.

## Floor: definitions that must exist first
- Earth layer and material types.
- Mineral and rock classification rules.
- Plate boundary types and motion vectors.
- Seismic wave types and travel time rules.
- Water cycle as a closed flow graph.
- Ocean current and tide state variables.
- Radiometric decay law for dating.
- Map projection definitions from Mathlib geometry.

## Coverage tree, in dependency order
- Part 1: Minerals, rocks, and the rock cycle.
- Part 2: Plate tectonics and continental motion.
- Part 3: Earth interior, layers, and composition.
- Part 4: Volcanoes and igneous processes.
- Part 5: Earthquakes and seismic waves.
- Part 6: Weathering, erosion, and soils.
- Part 7: Rivers, groundwater, and the water cycle.
- Part 8: Oceans: currents, tides, and chemistry.
- Part 9: Glaciers and ice sheets.
- Part 10: Geologic time and dating methods.
- Part 11: Earth magnetic field and paleomagnetism.
- Part 12: Remote sensing and map projections.
- Part 13: Natural hazards: floods and landslides.
- Part 14: Planetary geology interfaces, owned with astronomy.

## Phases
- Floor phase: the floor list above, plus units and basic lemmas.
- Floor phase ends when sample claims state and check in Lean.
- Core phase: parts 1 to 8 of the tree, with textbook level theorems.
- Core phase ends when each part holds definitions and main results.
- Advanced phase: parts 9 to 14, plus research level results.
- Advanced phase ends at no fixed date. Health bounds govern it.
- Each phase needs CI green, sorry 0, and the axiom check green.

## Dependency note
- This library depends on: Physics in Lean fluids and mechanics, lean-chemistry.
- A floor file may not import a later phase file.
- A shared topic imports from its owning repo only, after that repo exists.
