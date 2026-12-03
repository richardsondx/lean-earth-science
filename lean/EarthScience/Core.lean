import Init

/-!
# Earth science, core

Textbook results for the first gap problems of the coverage bench.
Lean core only. Every proof is complete.
22. Core heat flow share
23. Weathering reaction of limestone
24. Soil horizon order
25. River discharge from area and speed
26. Flood recurrence interval
27. Delta formation order
28. Groundwater flow direction, Darcy law
29. Erosion rate from slope
30. Ocean layer temperature order
31. Tide cycle timing
32. Coriolis turn direction
33. Ocean current gyre direction
34. Salinity from evaporation balance
35. Wave height from fetch
36. Air pressure drop with height
37. Glacier mass balance sign
38. Ice core layer counting
39. Radiometric decay dating
40. Half-life age equation
41. Fossil succession order
42. Unconformity time gap
43. Sea level from ice volume
44. Landslide slope threshold
45. Volcano explosivity index order
46. Remote sensing band ratio
47. Map projection distortion
48. Contour line elevation rule
49. Planetary crust types
50. Impact crater scaling
-/

namespace EarthScience.Core

/-! ## Problem 1: Mineral hardness order, Mohs scale

The Mohs scale ranks ten reference minerals from 1 (talc, softest)
to 10 (diamond, hardest). A mineral scratches any mineral with a
strictly lower Mohs number, and no mineral with an equal or higher one.
-/

inductive MohsMineral where
  | talc | gypsum | calcite | fluorite | apatite
  | orthoclase | quartz | topaz | corundum | diamond
  deriving DecidableEq, Repr

/-- Mohs hardness number, from 1 for talc to 10 for diamond. -/
def mohsHardness : MohsMineral -> Nat
  | .talc => 1
  | .gypsum => 2
  | .calcite => 3
  | .fluorite => 4
  | .apatite => 5
  | .orthoclase => 6
  | .quartz => 7
  | .topaz => 8
  | .corundum => 9
  | .diamond => 10

/-- The ten reference minerals, in Mohs order. -/
def mohsScale : List MohsMineral :=
  [.talc, .gypsum, .calcite, .fluorite, .apatite,
   .orthoclase, .quartz, .topaz, .corundum, .diamond]

/-- True when the first mineral scratches the second: its Mohs
number is strictly higher. -/
def scratches (a b : MohsMineral) : Bool :=
  mohsHardness b < mohsHardness a

theorem mohs_scale_count : mohsScale.length = 10 := rfl

theorem hardness_talc : mohsHardness .talc = 1 := rfl

theorem hardness_diamond : mohsHardness .diamond = 10 := rfl

theorem hardness_quartz : mohsHardness .quartz = 7 := rfl

/-- The full Mohs order as one strict chain. -/
theorem mohs_order_chain :
    mohsHardness .talc < mohsHardness .gypsum ∧
    mohsHardness .gypsum < mohsHardness .calcite ∧
    mohsHardness .calcite < mohsHardness .fluorite ∧
    mohsHardness .fluorite < mohsHardness .apatite ∧
    mohsHardness .apatite < mohsHardness .orthoclase ∧
    mohsHardness .orthoclase < mohsHardness .quartz ∧
    mohsHardness .quartz < mohsHardness .topaz ∧
    mohsHardness .topaz < mohsHardness .corundum ∧
    mohsHardness .corundum < mohsHardness .diamond := by
  decide

/-- Every Mohs number lies between 1 and 10. -/
theorem mohs_hardness_bounds (m : MohsMineral) :
    1 ≤ mohsHardness m ∧ mohsHardness m ≤ 10 := by
  cases m <;> decide

/-- Quartz (7) scratches calcite (3). -/
theorem quartz_scratches_calcite : scratches .quartz .calcite = true := rfl

/-- Calcite does not scratch quartz. -/
theorem calcite_not_scratches_quartz : scratches .calcite .quartz = false := rfl

/-- Diamond scratches every other reference mineral named here:
talc and corundum, the two ends next to it. -/
theorem diamond_scratches_talc : scratches .diamond .talc = true := rfl

theorem diamond_scratches_corundum : scratches .diamond .corundum = true := rfl

/-- No mineral scratches itself. -/
theorem no_self_scratch (m : MohsMineral) : scratches m m = false := by
  cases m <;> rfl

/-! ## Problem 2: Rock cycle transitions

The rock cycle: magma cools and solidifies to igneous rock.
Igneous, sedimentary and metamorphic rock all weather and erode
to sediment, and all melt back to magma. Sediment compacts and
cements to sedimentary rock. Igneous and sedimentary rock change
under heat and pressure to metamorphic rock. There is no direct
step from magma to sediment or sedimentary rock, and no rock
turns into itself in one step. -/

inductive RockStage where
  | magma | igneous | sediment | sedimentary | metamorphic
  deriving DecidableEq, Repr

/-- True when the first stage can become the second in one
textbook rock cycle step. -/
def canBecome : RockStage -> RockStage -> Bool
  | .magma, .igneous => true
  | .igneous, .sediment => true
  | .igneous, .metamorphic => true
  | .igneous, .magma => true
  | .sediment, .sedimentary => true
  | .sedimentary, .metamorphic => true
  | .sedimentary, .sediment => true
  | .sedimentary, .magma => true
  | .metamorphic, .magma => true
  | .metamorphic, .sediment => true
  | _, _ => false

theorem magma_cools_to_igneous : canBecome .magma .igneous = true := rfl

theorem igneous_weathers_to_sediment : canBecome .igneous .sediment = true := rfl

theorem sediment_compacts_to_sedimentary :
    canBecome .sediment .sedimentary = true := rfl

theorem sedimentary_becomes_metamorphic :
    canBecome .sedimentary .metamorphic = true := rfl

theorem metamorphic_melts_to_magma : canBecome .metamorphic .magma = true := rfl

/-- The main loop of the rock cycle, step by step:
magma to igneous to sediment to sedimentary to metamorphic
and back to magma. -/
theorem rock_cycle_loop :
    canBecome .magma .igneous = true ∧
    canBecome .igneous .sediment = true ∧
    canBecome .sediment .sedimentary = true ∧
    canBecome .sedimentary .metamorphic = true ∧
    canBecome .metamorphic .magma = true := by
  decide

/-- Magma does not become sedimentary rock in one step: it must
cool to igneous rock first. -/
theorem magma_not_direct_sedimentary : canBecome .magma .sedimentary = false := rfl

theorem magma_not_direct_sediment : canBecome .magma .sediment = false := rfl

/-- No stage turns into itself in one step. -/
theorem no_self_transition (s : RockStage) : canBecome s s = false := by
  cases s <;> rfl

/-! ## Problem 3: Igneous texture from cooling rate

Molten rock that cools slowly underground forms coarse crystals
(phaneritic texture, intrusive rock). Molten rock that cools fast
at the surface forms fine crystals (aphanitic texture, extrusive
rock). Cooling that is very fast leaves no time for crystals and
forms a glassy texture. -/

inductive CoolingRate where
  | slow | fast | veryFast
  deriving DecidableEq, Repr

inductive IgneousTexture where
  | coarse | fine | glassy
  deriving DecidableEq, Repr

/-- The texture fixed by the cooling rate. -/
def textureOf : CoolingRate -> IgneousTexture
  | .slow => .coarse
  | .fast => .fine
  | .veryFast => .glassy

/-- True for slow cooling, which happens underground and makes
intrusive rock. Fast and very fast cooling happen at the surface. -/
def isIntrusive : CoolingRate -> Bool
  | .slow => true
  | .fast => false
  | .veryFast => false

theorem slow_cooling_coarse : textureOf .slow = .coarse := rfl

theorem fast_cooling_fine : textureOf .fast = .fine := rfl

theorem very_fast_cooling_glassy : textureOf .veryFast = .glassy := rfl

theorem slow_cooling_intrusive : isIntrusive .slow = true := rfl

theorem fast_cooling_not_intrusive : isIntrusive .fast = false := rfl

/-- Coarse texture comes from slow cooling only. -/
theorem coarse_iff_slow (r : CoolingRate) :
    textureOf r = .coarse ↔ r = .slow := by
  cases r <;> decide

/-- The three cooling rates give three different textures. -/
theorem textures_all_distinct :
    textureOf .slow ≠ textureOf .fast ∧
    textureOf .fast ≠ textureOf .veryFast ∧
    textureOf .slow ≠ textureOf .veryFast := by
  decide

/-! ## Problem 4: Sediment grain size classes

The Wentworth scale sorts sediment grains by diameter: clay below
about 0.004 mm, silt up to about 0.0625 mm, sand up to 2 mm, and
gravel at 2 mm and above. Stated in micrometres (one micrometre is
1/1000 mm) the class bounds are: clay below 4, silt below 63,
sand below 2000, gravel at 2000 and above.
So the class order by size is clay, silt, sand, gravel. -/

inductive GrainClass where
  | clay | silt | sand | gravel
  deriving DecidableEq, Repr

/-- Rank of a grain class in the size order: clay 0, gravel 3. -/
def grainRank : GrainClass -> Nat
  | .clay => 0
  | .silt => 1
  | .sand => 2
  | .gravel => 3

/-- The Wentworth class of a grain whose diameter is `d`
micrometres. -/
def classifyGrain (d : Nat) : GrainClass :=
  if d < 4 then .clay
  else if d < 63 then .silt
  else if d < 2000 then .sand
  else .gravel

theorem grain_order_chain :
    grainRank .clay < grainRank .silt ∧
    grainRank .silt < grainRank .sand ∧
    grainRank .sand < grainRank .gravel := by
  decide

/-- A grain of 1 micrometre (1/1000 mm) is clay. -/
theorem classify_clay : classifyGrain 1 = .clay := rfl

/-- A grain of 31 micrometres (about 1/32 mm) is silt. -/
theorem classify_silt : classifyGrain 31 = .silt := rfl

/-- A grain of 1000 micrometres (1 mm) is sand. -/
theorem classify_sand : classifyGrain 1000 = .sand := rfl

/-- A grain of 5000 micrometres (5 mm) is gravel. -/
theorem classify_gravel : classifyGrain 5000 = .gravel := rfl

/-- The boundary grain of exactly 2000 micrometres (2 mm) is
gravel, not sand: the sand class stops below 2 mm. -/
theorem classify_boundary_two : classifyGrain 2000 = .gravel := rfl

/-- Class ranks rise along the concrete sizes 1, 31, 1000 and
5000 micrometres. -/
theorem classify_ranks_rise :
    grainRank (classifyGrain 1) < grainRank (classifyGrain 31) ∧
    grainRank (classifyGrain 31) < grainRank (classifyGrain 1000) ∧
    grainRank (classifyGrain 1000) < grainRank (classifyGrain 5000) := by
  decide

/-! ## Problem 5: Metamorphic grade order

As a mudstone is buried and heated, it passes through a fixed
sequence of metamorphic rocks of rising grade: slate (lowest
grade), then phyllite, then schist, then gneiss, and finally
migmatite (highest grade, close to melting). Grade rises with
temperature and pressure, and each step in the sequence has a
strictly higher grade rank than the one before. -/

inductive MetaRock where
  | slate | phyllite | schist | gneiss | migmatite
  deriving DecidableEq, Repr

/-- Metamorphic grade rank: slate 1 (lowest) to migmatite 5
(highest). -/
def metaGrade : MetaRock -> Nat
  | .slate => 1
  | .phyllite => 2
  | .schist => 3
  | .gneiss => 4
  | .migmatite => 5

/-- The metamorphic sequence, in rising grade order. -/
def metaSequence : List MetaRock :=
  [.slate, .phyllite, .schist, .gneiss, .migmatite]

/-- True when the first rock is of strictly higher metamorphic
grade than the second. -/
def higherGrade (a b : MetaRock) : Bool :=
  metaGrade b < metaGrade a

theorem meta_sequence_count : metaSequence.length = 5 := rfl

theorem grade_slate : metaGrade .slate = 1 := rfl

theorem grade_migmatite : metaGrade .migmatite = 5 := rfl

/-- The full metamorphic grade order as one strict chain. -/
theorem meta_grade_chain :
    metaGrade .slate < metaGrade .phyllite ∧
    metaGrade .phyllite < metaGrade .schist ∧
    metaGrade .schist < metaGrade .gneiss ∧
    metaGrade .gneiss < metaGrade .migmatite := by
  decide

/-- Every grade rank lies between 1 and 5. -/
theorem meta_grade_bounds (r : MetaRock) :
    1 ≤ metaGrade r ∧ metaGrade r ≤ 5 := by
  cases r <;> decide

/-- Gneiss is higher grade than slate, and slate is not higher
grade than gneiss. -/
theorem gneiss_higher_than_slate : higherGrade .gneiss .slate = true := rfl

theorem slate_not_higher_than_gneiss : higherGrade .slate .gneiss = false := rfl

/-- No rock is of higher grade than itself. -/
theorem no_self_higher_grade (r : MetaRock) : higherGrade r r = false := by
  cases r <;> rfl

/-- Schist is higher grade than phyllite but lower grade than
migmatite. -/
theorem schist_between :
    higherGrade .schist .phyllite = true ∧
    higherGrade .migmatite .schist = true := by
  decide

/-! ## Problem 6: Crystal system count

Every crystal belongs to exactly one of seven crystal systems,
sorted here by falling symmetry: cubic (most symmetric),
tetragonal, orthorhombic, hexagonal, trigonal, monoclinic, and
triclinic (least symmetric). There are seven systems in total,
no more and no fewer. -/

inductive CrystalSystem where
  | cubic | tetragonal | orthorhombic | hexagonal
  | trigonal | monoclinic | triclinic
  deriving DecidableEq, Repr

/-- Symmetry rank: cubic 7 (highest symmetry) down to
triclinic 1 (lowest symmetry). -/
def symmetryRank : CrystalSystem -> Nat
  | .cubic => 7
  | .tetragonal => 6
  | .orthorhombic => 5
  | .hexagonal => 4
  | .trigonal => 3
  | .monoclinic => 2
  | .triclinic => 1

/-- All seven crystal systems. -/
def crystalSystems : List CrystalSystem :=
  [.cubic, .tetragonal, .orthorhombic, .hexagonal,
   .trigonal, .monoclinic, .triclinic]

/-- There are exactly seven crystal systems. -/
theorem crystal_system_count : crystalSystems.length = 7 := rfl

theorem symmetry_cubic : symmetryRank .cubic = 7 := rfl

theorem symmetry_triclinic : symmetryRank .triclinic = 1 := rfl

/-- The symmetry order as one strict chain, from cubic down to
triclinic. -/
theorem symmetry_chain :
    symmetryRank .triclinic < symmetryRank .monoclinic ∧
    symmetryRank .monoclinic < symmetryRank .trigonal ∧
    symmetryRank .trigonal < symmetryRank .hexagonal ∧
    symmetryRank .hexagonal < symmetryRank .orthorhombic ∧
    symmetryRank .orthorhombic < symmetryRank .tetragonal ∧
    symmetryRank .tetragonal < symmetryRank .cubic := by
  decide

/-- Every symmetry rank lies between 1 and 7. -/
theorem symmetry_bounds (s : CrystalSystem) :
    1 ≤ symmetryRank s ∧ symmetryRank s ≤ 7 := by
  cases s <;> decide

/-- The seven systems in the list are pairwise different:
checked here for the two ends and a middle pair. -/
theorem crystal_systems_distinct :
    CrystalSystem.cubic ≠ CrystalSystem.triclinic ∧
    CrystalSystem.hexagonal ≠ CrystalSystem.trigonal ∧
    CrystalSystem.monoclinic ≠ CrystalSystem.orthorhombic := by
  decide

/-- Cubic has strictly higher symmetry than every other system
named here: tetragonal, the next one down, and triclinic. -/
theorem cubic_highest :
    symmetryRank .trigonal < symmetryRank .cubic ∧
    symmetryRank .triclinic < symmetryRank .cubic ∧
    symmetryRank .tetragonal < symmetryRank .cubic := by
  decide

/-! ## Problem 7: Silicate structure classes

Silicate minerals are classified by how their silica tetrahedra
link up. Isolated tetrahedra (nesosilicates) share no corner
oxygen. Paired tetrahedra (sorosilicates) share one. Ring and
single chain silicates share two per tetrahedron, double chains
share on average two and a half, sheets (phyllosilicates) share
three, and frameworks (tectosilicates) share all four. Sharing
is recorded doubled, so the double chain average is a whole
number: 5 stands for two and a half shared oxygens. -/

inductive SilicateClass where
  | nesosilicate | sorosilicate | cyclosilicate | singleChain
  | doubleChain | sheet | framework
  deriving DecidableEq, Repr

/-- Twice the number of corner oxygens shared per tetrahedron. -/
def sharedOxygensTimesTwo : SilicateClass -> Nat
  | .nesosilicate => 0
  | .sorosilicate => 2
  | .cyclosilicate => 4
  | .singleChain => 4
  | .doubleChain => 5
  | .sheet => 6
  | .framework => 8

/-- Polymerisation rank: isolated tetrahedra 0 (least linked)
to framework 6 (most linked). -/
def polymerRank : SilicateClass -> Nat
  | .nesosilicate => 0
  | .sorosilicate => 1
  | .cyclosilicate => 2
  | .singleChain => 3
  | .doubleChain => 4
  | .sheet => 5
  | .framework => 6

/-- All seven silicate structure classes. -/
def silicateClasses : List SilicateClass :=
  [.nesosilicate, .sorosilicate, .cyclosilicate, .singleChain,
   .doubleChain, .sheet, .framework]

theorem silicate_class_count : silicateClasses.length = 7 := rfl

theorem shared_nesosilicate : sharedOxygensTimesTwo .nesosilicate = 0 := rfl

theorem shared_framework : sharedOxygensTimesTwo .framework = 8 := rfl

theorem shared_sheet : sharedOxygensTimesTwo .sheet = 6 := rfl

/-- Polymerisation rises strictly through the class order. -/
theorem polymer_chain :
    polymerRank .nesosilicate < polymerRank .sorosilicate ∧
    polymerRank .sorosilicate < polymerRank .cyclosilicate ∧
    polymerRank .cyclosilicate < polymerRank .singleChain ∧
    polymerRank .singleChain < polymerRank .doubleChain ∧
    polymerRank .doubleChain < polymerRank .sheet ∧
    polymerRank .sheet < polymerRank .framework := by
  decide

/-- Sharing never falls as polymerisation rises, for the
concrete steps checked here, and frameworks share strictly
more than sheets, which share strictly more than isolated
tetrahedra. -/
theorem shared_order :
    sharedOxygensTimesTwo .nesosilicate < sharedOxygensTimesTwo .sheet ∧
    sharedOxygensTimesTwo .sheet < sharedOxygensTimesTwo .framework ∧
    sharedOxygensTimesTwo .sorosilicate < sharedOxygensTimesTwo .doubleChain ∧
    sharedOxygensTimesTwo .doubleChain < sharedOxygensTimesTwo .sheet := by
  decide

/-- Ring and single chain silicates share the same number of
corner oxygens per tetrahedron: two. -/
theorem ring_and_chain_share_two :
    sharedOxygensTimesTwo .cyclosilicate = 4 ∧
    sharedOxygensTimesTwo .singleChain = 4 := by
  decide

/-- Every class shares between 0 and 4 corner oxygens per
tetrahedron (recorded doubled: between 0 and 8). -/
theorem shared_bounds (c : SilicateClass) :
    sharedOxygensTimesTwo c ≤ 8 := by
  cases c <;> decide

/-! ## Problem 9: Seafloor spreading age from distance

New ocean floor forms at a mid ocean ridge and moves away from
it at a steady half spreading rate. The age of a piece of
seafloor is its distance from the ridge divided by that rate:
age in millions of years is distance in kilometres divided by
the rate in kilometres per million years. Floor at the ridge
itself has age zero, and floor twice as far away at the same
rate is twice as old. -/

/-- Age of seafloor in millions of years: distance from the
ridge in kilometres divided by the half spreading rate in
kilometres per million years. -/
def seafloorAge (distanceKm rateKmPerMyr : Nat) : Nat :=
  distanceKm / rateKmPerMyr

/-- Floor at the ridge (distance zero) has age zero, at any
rate. -/
theorem seafloor_age_at_ridge (r : Nat) : seafloorAge 0 r = 0 := by
  unfold seafloorAge
  exact Nat.zero_div r

/-- At a half spreading rate of 25 kilometres per million years,
floor 100 kilometres from the ridge is 4 million years old. -/
theorem seafloor_age_example : seafloorAge 100 25 = 4 := rfl

/-- At the same rate, floor 250 kilometres from the ridge is
10 million years old. -/
theorem seafloor_age_far : seafloorAge 250 25 = 10 := rfl

/-- In general, floor whose distance is `k` times the rate is
exactly `k` million years old, whenever the rate is positive. -/
theorem seafloor_age_of_multiple (k r : Nat) (hr : 0 < r) :
    seafloorAge (k * r) r = k := by
  unfold seafloorAge
  exact Nat.mul_div_cancel k hr

/-- Doubling the distance at a fixed positive rate doubles the
age, for floor whose distance is a whole multiple of the rate. -/
theorem seafloor_age_double (k r : Nat) (hr : 0 < r) :
    seafloorAge (2 * (k * r)) r = 2 * k := by
  have h : 2 * (k * r) = (2 * k) * r := by
    calc 2 * (k * r) = 2 * k * r := by rw [Nat.mul_assoc]
    _ = (2 * k) * r := rfl
  rw [h]
  exact seafloor_age_of_multiple (2 * k) r hr

/-- Floor farther from the ridge is at least as old as floor
closer in, at the same rate: age never falls as distance
rises. -/
theorem seafloor_age_mono (d₁ d₂ r : Nat) (h : d₁ ≤ d₂) :
    seafloorAge d₁ r ≤ seafloorAge d₂ r := by
  unfold seafloorAge
  exact Nat.div_le_div_right h

/-! ## Problem 10: Subduction angle and trench position

At a subduction zone one plate sinks below another, starting
at the trench at the surface. The slab sinks at a dip angle:
a shallow slab stays near the surface for a long horizontal
distance, while a steep slab reaches the same depth close to
the trench. The slope is recorded as a rise over run ratio:
shallow slabs rise 1 kilometre of depth for 3 kilometres of
horizontal travel, moderate slabs 1 for 1 (a 45 degree dip),
and steep slabs 3 for 1. Depth at the trench itself is zero. -/

inductive DipRegime where
  | shallow | moderate | steep
  deriving DecidableEq, Repr

/-- Representative dip angle in degrees for each regime. -/
def dipAngleDeg : DipRegime -> Nat
  | .shallow => 20
  | .moderate => 45
  | .steep => 70

/-- Numerator of the depth rise per horizontal run. -/
def dipSlopeNum : DipRegime -> Nat
  | .shallow => 1
  | .moderate => 1
  | .steep => 3

/-- Denominator of the depth rise per horizontal run. -/
def dipSlopeDen : DipRegime -> Nat
  | .shallow => 3
  | .moderate => 1
  | .steep => 1

/-- Depth of the slab, in kilometres, at a horizontal distance
of `distKm` kilometres inland from the trench. -/
def slabDepth (distKm : Nat) (r : DipRegime) : Nat :=
  distKm * dipSlopeNum r / dipSlopeDen r

/-- Horizontal distance from the trench, in kilometres, at
which the slab reaches a depth of `depthKm` kilometres. -/
def trenchToDepthDist (depthKm : Nat) (r : DipRegime) : Nat :=
  depthKm * dipSlopeDen r / dipSlopeNum r

/-- The dip angle rises strictly from shallow to steep. -/
theorem dip_angle_chain :
    dipAngleDeg .shallow < dipAngleDeg .moderate ∧
    dipAngleDeg .moderate < dipAngleDeg .steep := by
  decide

/-- Every representative dip angle lies between 1 and 90
degrees. -/
theorem dip_angle_bounds (r : DipRegime) :
    1 ≤ dipAngleDeg r ∧ dipAngleDeg r ≤ 90 := by
  cases r <;> decide

/-- At the trench the slab is at the surface: depth zero in
every regime. -/
theorem slab_depth_at_trench (r : DipRegime) : slabDepth 0 r = 0 := by
  cases r <;> rfl

/-- A moderate slab 100 kilometres from the trench is 100
kilometres deep. -/
theorem slab_depth_moderate_example : slabDepth 100 .moderate = 100 := rfl

/-- A shallow slab 90 kilometres from the trench is only 30
kilometres deep. -/
theorem slab_depth_shallow_example : slabDepth 90 .shallow = 30 := rfl

/-- A steep slab 30 kilometres from the trench is already 90
kilometres deep. -/
theorem slab_depth_steep_example : slabDepth 30 .steep = 90 := rfl

/-- At the same distance from the trench, a steep slab is
strictly deeper than a shallow slab. -/
theorem steep_deeper_than_shallow :
    slabDepth 90 .shallow < slabDepth 90 .steep := by
  decide

/-- A depth of 90 kilometres is reached 270 kilometres from
the trench by a shallow slab, but only 30 kilometres from the
trench by a steep slab: steeper dip means the same depth sits
closer to the trench. -/
theorem trench_position_by_dip :
    trenchToDepthDist 90 .shallow = 270 ∧
    trenchToDepthDist 90 .moderate = 90 ∧
    trenchToDepthDist 90 .steep = 30 := by
  decide

/-! ## Problem 11: Continental drift fit

The classic evidence for continental drift is the jigsaw fit
of the continents: the east coast of South America fits the
west coast of Africa, North America fits against Eurasia
across the North Atlantic, and Australia fits against
Antarctica. The fit relation is symmetric, and no continent
fits against itself. Since breakup the continents have moved
apart at a steady rate, so their present separation is the
drift rate times the time since breakup, and it was zero at
breakup itself. -/

inductive Landmass where
  | southAmerica | africa | northAmerica | eurasia
  | australia | antarctica
  deriving DecidableEq, Repr

/-- True when the two coastlines fit together in the classic
continental drift reconstruction. -/
def fitsWith : Landmass -> Landmass -> Bool
  | .southAmerica, .africa => true
  | .africa, .southAmerica => true
  | .northAmerica, .eurasia => true
  | .eurasia, .northAmerica => true
  | .australia, .antarctica => true
  | .antarctica, .australia => true
  | _, _ => false

/-- Separation in kilometres after drifting at
`rateKmPerMyr` kilometres per million years for `timeMyr`
million years. -/
def driftSeparation (timeMyr rateKmPerMyr : Nat) : Nat :=
  timeMyr * rateKmPerMyr

theorem south_america_fits_africa :
    fitsWith .southAmerica .africa = true := rfl

theorem north_america_fits_eurasia :
    fitsWith .northAmerica .eurasia = true := rfl

theorem australia_fits_antarctica :
    fitsWith .australia .antarctica = true := rfl

/-- South America does not fit against Australia in the
classic reconstruction. -/
theorem south_america_not_fits_australia :
    fitsWith .southAmerica .australia = false := rfl

/-- The fit relation is symmetric: if one coastline fits
another, the second fits the first. -/
theorem fits_symmetric (a b : Landmass) :
    fitsWith a b = fitsWith b a := by
  cases a <;> cases b <;> rfl

/-- No continent fits against itself. -/
theorem no_self_fit (a : Landmass) : fitsWith a a = false := by
  cases a <;> rfl

/-- At breakup the fitted continents were together:
separation zero at time zero, at any drift rate. -/
theorem separation_at_breakup (r : Nat) : driftSeparation 0 r = 0 := by
  unfold driftSeparation
  exact Nat.zero_mul r

/-- At 25 kilometres per million years for 100 million years,
two continents separate by 2500 kilometres, about the width
of the South Atlantic at its narrowest classic fit. -/
theorem drift_separation_example : driftSeparation 100 25 = 2500 := rfl

/-- Doubling the time since breakup doubles the separation. -/
theorem drift_separation_double (t r : Nat) :
    driftSeparation (2 * t) r = 2 * driftSeparation t r := by
  unfold driftSeparation
  calc 2 * t * r = 2 * (t * r) := by rw [Nat.mul_assoc]

/-! ## Problem 12: Hotspot track age order

A hotspot stays fixed while the plate moves over it, leaving
a track of volcanoes that grow older with distance from the
hotspot. In the Hawaiian track the active island at the
hotspot is youngest, and age rises steadily along the chain
towards Midway, the oldest island named here. Distances are
in kilometres from the hotspot and ages in millions of years,
rounded to whole numbers. -/

inductive HotspotIsland where
  | hawaii | maui | oahu | kauai | midway
  deriving DecidableEq, Repr

/-- Distance from the hotspot, in kilometres. -/
def islandDistanceKm : HotspotIsland -> Nat
  | .hawaii => 0
  | .maui => 120
  | .oahu => 250
  | .kauai => 450
  | .midway => 2400

/-- Age of the island, in millions of years. -/
def islandAgeMyr : HotspotIsland -> Nat
  | .hawaii => 0
  | .maui => 1
  | .oahu => 3
  | .kauai => 5
  | .midway => 28

/-- The Hawaiian hotspot track, in track order from the
hotspot outwards. -/
def hotspotTrack : List HotspotIsland :=
  [.hawaii, .maui, .oahu, .kauai, .midway]

theorem hotspot_track_count : hotspotTrack.length = 5 := rfl

theorem age_at_hotspot : islandAgeMyr .hawaii = 0 := rfl

theorem distance_at_hotspot : islandDistanceKm .hawaii = 0 := rfl

/-- Distance from the hotspot rises strictly along the
track. -/
theorem island_distance_chain :
    islandDistanceKm .hawaii < islandDistanceKm .maui ∧
    islandDistanceKm .maui < islandDistanceKm .oahu ∧
    islandDistanceKm .oahu < islandDistanceKm .kauai ∧
    islandDistanceKm .kauai < islandDistanceKm .midway := by
  decide

/-- Age rises strictly along the track, in the same order
as distance: farther from the hotspot means older. -/
theorem island_age_chain :
    islandAgeMyr .hawaii < islandAgeMyr .maui ∧
    islandAgeMyr .maui < islandAgeMyr .oahu ∧
    islandAgeMyr .oahu < islandAgeMyr .kauai ∧
    islandAgeMyr .kauai < islandAgeMyr .midway := by
  decide

/-- Midway is the oldest island named here and also the
farthest from the hotspot. -/
theorem midway_oldest_and_farthest :
    islandAgeMyr .kauai < islandAgeMyr .midway ∧
    islandDistanceKm .kauai < islandDistanceKm .midway := by
  decide

/-- Every island age named here lies between 0 and 28
million years, and every distance between 0 and 2400
kilometres. -/
theorem island_bounds (i : HotspotIsland) :
    islandAgeMyr i ≤ 28 ∧ islandDistanceKm i ≤ 2400 := by
  cases i <;> decide

/-! ## Problem 13: Mountain building from collision

When two continents collide, neither plate subducts easily,
so the crust crumples, thickens to about twice its normal
thickness, and rises into the highest mountain ranges, like
the Himalaya. Ocean continent collision builds a lower range
above a subduction zone, and a passive margin, with no
collision, builds no range at all. Normal crust is about 35
kilometres thick; collisional thickening adds half the
convergence distance on top of it in this simple model. -/

inductive TectonicSetting where
  | continentCollision | oceanContinentCollision | passiveMargin
  deriving DecidableEq, Repr

/-- Crustal thickness in kilometres for each setting. -/
def crustThicknessKm : TectonicSetting -> Nat
  | .continentCollision => 70
  | .oceanContinentCollision => 45
  | .passiveMargin => 35

/-- Highest peak height in metres, rounded, for each
setting. -/
def peakHeightM : TectonicSetting -> Nat
  | .continentCollision => 8000
  | .oceanContinentCollision => 5000
  | .passiveMargin => 1000

/-- True when the setting builds a mountain range: its crust
is thicker than normal passive margin crust. -/
def buildsMountains (s : TectonicSetting) : Bool :=
  35 < crustThicknessKm s

/-- Crustal thickness after convergence: normal thickness
plus half the convergence distance, all in kilometres. -/
def thickenedCrust (normalKm convergenceKm : Nat) : Nat :=
  normalKm + convergenceKm / 2

theorem collision_thickest_crust :
    crustThicknessKm .continentCollision = 70 := rfl

/-- Crust is thickest under a continent continent collision,
thinner under an ocean continent collision, and normal at a
passive margin. -/
theorem crust_thickness_chain :
    crustThicknessKm .passiveMargin <
      crustThicknessKm .oceanContinentCollision ∧
    crustThicknessKm .oceanContinentCollision <
      crustThicknessKm .continentCollision := by
  decide

/-- Peak heights follow the same order as crustal
thickness. -/
theorem peak_height_chain :
    peakHeightM .passiveMargin <
      peakHeightM .oceanContinentCollision ∧
    peakHeightM .oceanContinentCollision <
      peakHeightM .continentCollision := by
  decide

theorem collision_builds_mountains :
    buildsMountains .continentCollision = true := rfl

theorem passive_margin_no_mountains :
    buildsMountains .passiveMargin = false := rfl

/-- With no convergence there is no thickening: the crust
keeps its normal thickness. -/
theorem thickened_no_convergence (n : Nat) :
    thickenedCrust n 0 = n := by
  unfold thickenedCrust
  exact Nat.add_zero n

/-- Normal 35 kilometre crust converged by 70 kilometres
thickens to 70 kilometres, the continent collision value. -/
theorem thickened_example : thickenedCrust 35 70 = 70 := rfl

/-- The thickened example matches the collision thickness
in the table. -/
theorem thickened_matches_collision :
    thickenedCrust 35 70 =
      crustThicknessKm .continentCollision := rfl

/-- Every thickness named here lies between 35 and 70
kilometres. -/
theorem crust_thickness_bounds (s : TectonicSetting) :
    35 ≤ crustThicknessKm s ∧ crustThicknessKm s ≤ 70 := by
  cases s <;> decide

/-! ## Problem 14: Magnetic stripe symmetry

New seafloor at a mid ocean ridge records the Earth's magnetic
polarity as it cools, then spreads away on both sides. The
result is a pattern of magnetic stripes that is mirror
symmetric about the ridge: a stripe at a given distance east
of the ridge has the same age and the same polarity as the
stripe at the same distance west of it. Polarity alternates
from stripe to stripe, normal then reversed, and stripe age
rises with stripe number, which counts stripes outward from
the ridge. In this simple model each stripe step is 50
kilometres wide and 2 million years older than the last. -/

inductive RidgeSide where
  | east | west
  deriving DecidableEq, Repr

inductive MagneticPolarity where
  | normal | reversed
  deriving DecidableEq, Repr

/-- Distance of stripe number `n` from the ridge, in
kilometres, the same on both sides of the ridge. -/
def stripeDistanceKm (_s : RidgeSide) (n : Nat) : Nat :=
  n * 50

/-- Age of stripe number `n`, in millions of years, the same
on both sides of the ridge. -/
def stripeAgeMyr (_s : RidgeSide) (n : Nat) : Nat :=
  n * 2

/-- Polarity of stripe number `n`: even stripes are normal,
odd stripes are reversed, the same on both sides. -/
def stripePolarity (_s : RidgeSide) (n : Nat) : MagneticPolarity :=
  if n % 2 = 0 then .normal else .reversed

/-- Stripe zero sits at the ridge itself: age zero on both
sides. -/
theorem stripe_age_at_ridge (s : RidgeSide) : stripeAgeMyr s 0 = 0 := by
  cases s <;> rfl

/-- Mirror symmetry of stripe ages: the stripe `n` steps east
of the ridge is exactly as old as the stripe `n` steps west. -/
theorem stripe_age_symmetric (n : Nat) :
    stripeAgeMyr .east n = stripeAgeMyr .west n := rfl

/-- Mirror symmetry of stripe distances: matching stripes sit
at the same distance from the ridge on both sides. -/
theorem stripe_distance_symmetric (n : Nat) :
    stripeDistanceKm .east n = stripeDistanceKm .west n := rfl

/-- Mirror symmetry of stripe polarity: matching stripes were
magnetised in the same polarity era. -/
theorem stripe_polarity_symmetric (n : Nat) :
    stripePolarity .east n = stripePolarity .west n := rfl

/-- Stripe ages rise with stripe number: stripes one, two and
three steps out are 2, 4 and 6 million years old. -/
theorem stripe_age_chain :
    stripeAgeMyr .east 1 < stripeAgeMyr .east 2 ∧
    stripeAgeMyr .east 2 < stripeAgeMyr .east 3 := by
  decide

/-- Polarity alternates from stripe to stripe: normal,
reversed, normal again. -/
theorem stripe_polarity_alternates :
    stripePolarity .east 0 = .normal ∧
    stripePolarity .east 1 = .reversed ∧
    stripePolarity .east 2 = .normal := by
  decide

/-- Stripe age matches stripe distance at the spreading rate
of 25 kilometres per million years: age is distance divided
by the rate, on both sides. -/
theorem stripe_age_from_distance (s : RidgeSide) (n : Nat) :
    stripeAgeMyr s n = stripeDistanceKm s n / 25 := by
  unfold stripeAgeMyr stripeDistanceKm
  omega

/-! ## Problem 15: Earth layer order and depth

From the surface down, the Earth has four main layers: the
crust, the mantle, the outer core and the inner core. The
crust runs from the surface to about 35 kilometres, the
mantle from there to 2900 kilometres, the outer core from
there to 5150 kilometres, and the inner core from there to
the centre at 6370 kilometres. The layers are contiguous:
each layer starts exactly where the one above it ends, and
their thicknesses add up to the full depth to the centre. -/

inductive EarthLayer where
  | crust | mantle | outerCore | innerCore
  deriving DecidableEq, Repr

/-- Depth order rank: crust 0 (outermost) to inner core 3
(innermost). -/
def layerRank : EarthLayer -> Nat
  | .crust => 0
  | .mantle => 1
  | .outerCore => 2
  | .innerCore => 3

/-- Depth of the top of each layer, in kilometres. -/
def layerTopKm : EarthLayer -> Nat
  | .crust => 0
  | .mantle => 35
  | .outerCore => 2900
  | .innerCore => 5150

/-- Depth of the bottom of each layer, in kilometres. -/
def layerBottomKm : EarthLayer -> Nat
  | .crust => 35
  | .mantle => 2900
  | .outerCore => 5150
  | .innerCore => 6370

/-- Thickness of a layer, in kilometres: bottom minus top. -/
def layerThicknessKm (l : EarthLayer) : Nat :=
  layerBottomKm l - layerTopKm l

/-- The four layers, in order from the surface down. -/
def earthLayers : List EarthLayer :=
  [.crust, .mantle, .outerCore, .innerCore]

theorem earth_layer_count : earthLayers.length = 4 := rfl

/-- The layer tops deepen in layer order: each layer starts
strictly deeper than the one above it. -/
theorem layer_top_chain :
    layerTopKm .crust < layerTopKm .mantle ∧
    layerTopKm .mantle < layerTopKm .outerCore ∧
    layerTopKm .outerCore < layerTopKm .innerCore := by
  decide

/-- The layers are contiguous: the bottom of each layer is
the top of the next one down. -/
theorem layers_contiguous :
    layerBottomKm .crust = layerTopKm .mantle ∧
    layerBottomKm .mantle = layerTopKm .outerCore ∧
    layerBottomKm .outerCore = layerTopKm .innerCore := by
  decide

/-- The thickness of each layer: crust 35, mantle 2865,
outer core 2250, inner core 1220 kilometres. -/
theorem layer_thickness_values :
    layerThicknessKm .crust = 35 ∧
    layerThicknessKm .mantle = 2865 ∧
    layerThicknessKm .outerCore = 2250 ∧
    layerThicknessKm .innerCore = 1220 := by
  decide

/-- The thicknesses add up to 6370 kilometres, the full depth
from the surface to the centre. -/
theorem layer_thickness_sum :
    layerThicknessKm .crust + layerThicknessKm .mantle +
    layerThicknessKm .outerCore + layerThicknessKm .innerCore
    = 6370 := by
  decide

/-- Every layer has positive thickness, and the inner core
bottom is the centre at 6370 kilometres. -/
theorem layer_thickness_pos (l : EarthLayer) :
    0 < layerThicknessKm l := by
  cases l <;> decide

theorem centre_depth : layerBottomKm .innerCore = 6370 := rfl

/-! ## Problem 16: Seismic wave shadow zones

Earthquake waves bend as they cross the Earth's layers, and
the liquid outer core blocks or redirects them, leaving
shadow zones where no direct waves arrive. Measured by the
angular distance from the earthquake, in degrees: S waves
arrive only below 103 degrees, because the liquid core stops
them completely. P waves arrive below 103 degrees and again
beyond 143 degrees, but not between 103 and 143 degrees: that
band is the P wave shadow zone. -/

/-- True when an angular distance, in degrees, lies in the
P wave shadow zone, from 103 to 143 degrees. -/
def inPShadow (angleDeg : Nat) : Bool :=
  103 ≤ angleDeg && angleDeg ≤ 143

/-- True when a direct P wave arrives at the given angular
distance: below the shadow zone, or beyond it. -/
def pWaveArrives (angleDeg : Nat) : Bool :=
  angleDeg < 103 || 143 < angleDeg

/-- True when a direct S wave arrives at the given angular
distance: only below 103 degrees, since the liquid outer
core blocks S waves entirely. -/
def sWaveArrives (angleDeg : Nat) : Bool :=
  angleDeg < 103

/-- Close to the earthquake, at 90 degrees, both P and S
waves arrive. -/
theorem waves_arrive_near :
    pWaveArrives 90 = true ∧ sWaveArrives 90 = true := by
  decide

/-- At 120 degrees both wave types are missing: it lies in
the P wave shadow zone, and S waves never get that far. -/
theorem waves_absent_in_shadow :
    inPShadow 120 = true ∧
    pWaveArrives 120 = false ∧
    sWaveArrives 120 = false := by
  decide

/-- Far round the Earth, at 160 degrees, P waves arrive
again past the shadow zone, but S waves still do not. -/
theorem p_arrives_far_s_does_not :
    pWaveArrives 160 = true ∧ sWaveArrives 160 = false := by
  decide

/-- The edges of the shadow zone: 103 degrees is the first
shadowed distance for both wave types, and 143 degrees is
the last shadowed distance for P waves. -/
theorem shadow_zone_edges :
    inPShadow 103 = true ∧
    inPShadow 143 = true ∧
    inPShadow 102 = false ∧
    inPShadow 144 = false := by
  decide

/-- Everywhere in the P wave shadow zone, S waves are absent
too: the S wave shadow covers the P wave shadow. -/
theorem s_absent_in_p_shadow (a : Nat) (h : inPShadow a = true) :
    sWaveArrives a = false := by
  unfold inPShadow at h
  rw [Bool.and_eq_true] at h
  have h1 : 103 ≤ a := of_decide_eq_true h.1
  unfold sWaveArrives
  exact decide_eq_false (Nat.not_lt.mpr h1)

/-- An S wave arrival pins the distance below 103 degrees:
S waves are only ever seen inside that range. -/
theorem s_arrives_only_near (a : Nat) (h : sWaveArrives a = true) :
    a < 103 := by
  unfold sWaveArrives at h
  exact of_decide_eq_true h

/-! ## Problem 17: Earthquake magnitude energy step

The magnitude scale is logarithmic in energy: each whole
step up in magnitude multiplies the energy released by about
32 (ten to the power three halves, roughly 31.6, recorded
here as 32). So a magnitude 6 earthquake releases about 32
times the energy of a magnitude 5, and about 1024 times the
energy of a magnitude 4. Energy is recorded in units of the
energy of a magnitude 0 earthquake. -/

/-- Energy released by an earthquake of the given whole
magnitude, in units of the magnitude 0 energy: each step
multiplies the energy by 32. -/
def quakeEnergyUnits (magnitude : Nat) : Nat :=
  32 ^ magnitude

theorem energy_mag_zero : quakeEnergyUnits 0 = 1 := by decide

theorem energy_mag_one : quakeEnergyUnits 1 = 32 := by decide

/-- A magnitude 2 earthquake releases 1024 energy units. -/
theorem energy_mag_two : quakeEnergyUnits 2 = 1024 := by decide

/-- One magnitude step multiplies the energy by 32, at every
starting magnitude. -/
theorem energy_step (m : Nat) :
    quakeEnergyUnits (m + 1) = 32 * quakeEnergyUnits m := by
  unfold quakeEnergyUnits
  rw [Nat.pow_succ', Nat.mul_comm]

/-- Two magnitude steps multiply the energy by 1024, at every
starting magnitude. -/
theorem energy_two_steps (m : Nat) :
    quakeEnergyUnits (m + 2) = 1024 * quakeEnergyUnits m := by
  have h1 : quakeEnergyUnits (m + 2) = 32 * quakeEnergyUnits (m + 1) :=
    energy_step (m + 1)
  have h2 : quakeEnergyUnits (m + 1) = 32 * quakeEnergyUnits m :=
    energy_step m
  omega

/-- Energy is always positive: every magnitude releases some
energy. -/
theorem energy_pos (m : Nat) : 0 < quakeEnergyUnits m := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [energy_step]
    omega

/-- Energy strictly rises with each magnitude step. -/
theorem energy_grows (m : Nat) :
    quakeEnergyUnits m < quakeEnergyUnits (m + 1) := by
  rw [energy_step]
  have h := energy_pos m
  omega

/-! ## Problem 18: Fault slip types

Faults are sorted by the direction the hanging wall moves
relative to the footwall. At a normal fault the hanging wall
moves down, pulled apart by tension. At a reverse fault the
hanging wall moves up, pushed together by compression. At a
strike slip fault the two sides slide past each other
horizontally, with no vertical movement. Vertical slip is
recorded in centimetres, positive when the hanging wall
moves up, and horizontal slip in centimetres. -/

inductive FaultType where
  | normal | reverse | strikeSlip
  deriving DecidableEq, Repr

/-- Vertical slip of the hanging wall, in centimetres:
down at a normal fault, up at a reverse fault, and zero at
a strike slip fault. -/
def verticalSlipCm : FaultType -> Int
  | .normal => -50
  | .reverse => 50
  | .strikeSlip => 0

/-- Horizontal slip, in centimetres: only a strike slip
fault moves horizontally in this simple model. -/
def horizontalSlipCm : FaultType -> Int
  | .normal => 0
  | .reverse => 0
  | .strikeSlip => 80

/-- True when the fault moves the hanging wall vertically:
the two dip slip fault types. -/
def movesVertically : FaultType -> Bool
  | .normal => true
  | .reverse => true
  | .strikeSlip => false

/-- True when the hanging wall rises: a reverse fault only. -/
def hangingWallRises : FaultType -> Bool
  | .normal => false
  | .reverse => true
  | .strikeSlip => false

/-- True when the hanging wall drops: a normal fault only. -/
def hangingWallDrops : FaultType -> Bool
  | .normal => true
  | .reverse => false
  | .strikeSlip => false

/-- All three fault slip types. -/
def faultTypes : List FaultType :=
  [.normal, .reverse, .strikeSlip]

/-- The fault type fixed by the vertical slip alone, for a
fault with no horizontal slip: down is normal, up is
reverse, and no vertical slip is strike slip. -/
def faultFromVerticalSlip (v : Int) : FaultType :=
  if v < 0 then .normal
  else if 0 < v then .reverse
  else .strikeSlip

theorem fault_type_count : faultTypes.length = 3 := rfl

theorem normal_slip_down : verticalSlipCm .normal = -50 := rfl

theorem reverse_slip_up : verticalSlipCm .reverse = 50 := rfl

theorem strike_slip_no_vertical : verticalSlipCm .strikeSlip = 0 := rfl

theorem strike_slip_horizontal : horizontalSlipCm .strikeSlip = 80 := rfl

/-- The vertical slips are ordered: a normal fault moves
down, a strike slip fault does not move vertically, and a
reverse fault moves up. -/
theorem vertical_slip_chain :
    verticalSlipCm .normal < verticalSlipCm .strikeSlip ∧
    verticalSlipCm .strikeSlip < verticalSlipCm .reverse := by
  decide

theorem normal_hanging_wall_drops : hangingWallDrops .normal = true := rfl

theorem reverse_hanging_wall_rises : hangingWallRises .reverse = true := rfl

theorem strike_slip_moves_horizontally_only :
    movesVertically .strikeSlip = false ∧
    horizontalSlipCm .strikeSlip = 80 := by
  decide

/-- No fault type both raises and drops the hanging wall. -/
theorem no_rise_and_drop (f : FaultType) :
    hangingWallRises f = false ∨ hangingWallDrops f = false := by
  cases f <;> decide

theorem classify_down_slip : faultFromVerticalSlip (-50) = .normal := by
  decide

theorem classify_up_slip : faultFromVerticalSlip 50 = .reverse := by
  decide

theorem classify_zero_slip : faultFromVerticalSlip 0 = .strikeSlip := by
  decide

/-- Classifying each fault type by its own vertical slip
gives that type back. -/
theorem classify_own_slip (f : FaultType) :
    faultFromVerticalSlip (verticalSlipCm f) = f := by
  cases f <;> decide

/-! ## Problem 19: Tsunami speed from water depth

A tsunami crosses the open ocean as a shallow water wave:
its speed is fixed by the water depth alone. The square of
the speed is the gravitational acceleration times the depth,
speed squared equals g times depth, with g recorded as 10
metres per second squared. So a tsunami over 4000 metres of
water moves at about 200 metres per second, and it slows as
the water shallows near the coast. Depths are in metres and
speeds in metres per second. -/

/-- The square of the tsunami speed, in metres squared per
second squared: g times the water depth, with g recorded
as 10. -/
def tsunamiSpeedSq (depthM : Nat) : Nat :=
  10 * depthM

/-- No water means no wave: the squared speed over zero
depth is zero. -/
theorem tsunami_speed_sq_at_zero : tsunamiSpeedSq 0 = 0 := rfl

/-- Over 10 metres of water the squared speed is 100, so
the speed is 10 metres per second. Over 40 metres the
squared speed is 400, a speed of 20 metres per second,
and over 90 metres it is 900, a speed of 30 metres per
second. -/
theorem tsunami_speed_examples :
    tsunamiSpeedSq 10 = 10 * 10 ∧
    tsunamiSpeedSq 40 = 20 * 20 ∧
    tsunamiSpeedSq 90 = 30 * 30 := by
  decide

/-- Over 4000 metres of open ocean the squared speed is
40000, the square of about 200 metres per second. -/
theorem tsunami_speed_sq_deep : tsunamiSpeedSq 4000 = 40000 := rfl

/-- Squared speed rises strictly with depth for the depths
checked here: 100, 1000 and 4000 metres. -/
theorem tsunami_speed_sq_chain :
    tsunamiSpeedSq 100 < tsunamiSpeedSq 1000 ∧
    tsunamiSpeedSq 1000 < tsunamiSpeedSq 4000 := by
  decide

/-- The squared speed never falls as the water deepens. -/
theorem tsunami_speed_sq_mono (d₁ d₂ : Nat) (h : d₁ ≤ d₂) :
    tsunamiSpeedSq d₁ ≤ tsunamiSpeedSq d₂ := by
  unfold tsunamiSpeedSq
  exact Nat.mul_le_mul_left 10 h

/-- Doubling the depth doubles the squared speed. -/
theorem tsunami_speed_sq_double (d : Nat) :
    tsunamiSpeedSq (2 * d) = 2 * tsunamiSpeedSq d := by
  unfold tsunamiSpeedSq
  omega

/-- The squared speed at a fixed depth is g times that
depth, by definition, checked here at 4000 metres. -/
theorem tsunami_speed_sq_formula (d : Nat) :
    tsunamiSpeedSq d = 10 * d := rfl

/-! ## Problem 20: Isostasy balance

Blocks of crust float on the denser mantle, like icebergs
in water: this balance is isostasy. A mountain range has a
deep root of light crust under it, and the root depth is
fixed by the height and the two densities. With crust
density 27 and mantle density 33, both in tenths of a gram
per cubic centimetre, the Airy root depth is the height
times 27 divided by the density contrast 6, which is the
height times 9 divided by 2. Heights and roots are in
kilometres. -/

/-- Crust density, in tenths of a gram per cubic
centimetre. -/
def crustDensityTenth : Nat := 27

/-- Mantle density, in tenths of a gram per cubic
centimetre. -/
def mantleDensityTenth : Nat := 33

/-- Airy root depth, in kilometres, under a range of the
given height: height times 9 divided by 2. -/
def rootDepthKm (heightKm : Nat) : Nat :=
  heightKm * 9 / 2

/-- Twice the root depth, in kilometres: height times 9,
with no division, for the exact balance check. -/
def rootDepthTimesTwoKm (heightKm : Nat) : Nat :=
  heightKm * 9

/-- Total crust thickness, in kilometres, under a range:
normal crust plus the height above it plus the root below
it. -/
def crustWithRootKm (normalKm heightKm : Nat) : Nat :=
  normalKm + heightKm + rootDepthKm heightKm

theorem density_contrast : mantleDensityTenth - crustDensityTenth = 6 := rfl

/-- A range with no height has no root. -/
theorem root_at_zero : rootDepthKm 0 = 0 := rfl

/-- A 2 kilometre range has a 9 kilometre root, and a 4
kilometre range has an 18 kilometre root. -/
theorem root_depth_examples :
    rootDepthKm 2 = 9 ∧ rootDepthKm 4 = 18 := by
  decide

/-- Root depth rises strictly with height for the heights
checked here: 2, 4 and 8 kilometres. -/
theorem root_depth_chain :
    rootDepthKm 2 < rootDepthKm 4 ∧
    rootDepthKm 4 < rootDepthKm 8 := by
  decide

/-- The root never gets shallower as the range gets
higher. -/
theorem root_depth_mono (h₁ h₂ : Nat) (h : h₁ ≤ h₂) :
    rootDepthKm h₁ ≤ rootDepthKm h₂ := by
  unfold rootDepthKm
  exact Nat.div_le_div_right (Nat.mul_le_mul_right 9 h)

/-- The exact Airy balance, with the root doubled to avoid
fractions: the density contrast times twice the root
equals twice the crust density times the height. Both
sides are 54 times the height. -/
theorem airy_balance (h : Nat) :
    (mantleDensityTenth - crustDensityTenth) * rootDepthTimesTwoKm h
      = 2 * crustDensityTenth * h := by
  unfold mantleDensityTenth crustDensityTenth rootDepthTimesTwoKm
  omega

/-- Under a 4 kilometre range on normal 35 kilometre crust,
the crust runs 57 kilometres from the peak to the bottom
of the root. -/
theorem crust_with_root_example : crustWithRootKm 35 4 = 57 := rfl

/-- With no range there is no root and no extra height:
the crust keeps its normal thickness. -/
theorem crust_with_root_flat (n : Nat) : crustWithRootKm n 0 = n := by
  unfold crustWithRootKm rootDepthKm
  omega

/-! ## Problem 21: Mantle convection cells

The mantle moves in slow convection cells: hot material
rises on one side of a cell, moves sideways under the
crust, cools and sinks on the other side, then moves back
along the bottom to complete the loop. A cell is about as
wide as it is deep, so its width equals its depth, and a
row of cells along a given distance holds that distance
divided by the cell depth many cells. The full mantle
depth used here is 2900 kilometres. -/

inductive FlowStage where
  | risingHot | movingTop | sinkingCold | movingBottom
  deriving DecidableEq, Repr

/-- The next stage in the convection loop: rising material
moves along the top, then sinks, then returns along the
bottom, then rises again. -/
def nextFlow : FlowStage -> FlowStage
  | .risingHot => .movingTop
  | .movingTop => .sinkingCold
  | .sinkingCold => .movingBottom
  | .movingBottom => .risingHot

/-- Vertical motion of each stage: up for rising material,
down for sinking material, and zero for the two sideways
stages. -/
def verticalMotion : FlowStage -> Int
  | .risingHot => 1
  | .movingTop => 0
  | .sinkingCold => -1
  | .movingBottom => 0

/-- Width of a convection cell, in kilometres: equal to
its depth, an aspect ratio of one. -/
def cellWidthKm (depthKm : Nat) : Nat :=
  depthKm

/-- Number of whole convection cells of the given depth
along a distance, in kilometres. -/
def cellsAlong (distanceKm depthKm : Nat) : Nat :=
  distanceKm / depthKm

/-- The four stages of the convection loop, in loop
order. -/
def flowLoop : List FlowStage :=
  [.risingHot, .movingTop, .sinkingCold, .movingBottom]

theorem flow_loop_count : flowLoop.length = 4 := rfl

/-- The convection loop, step by step: each stage is
followed by the next one, and the last stage returns to
the first. -/
theorem convection_loop :
    nextFlow .risingHot = .movingTop ∧
    nextFlow .movingTop = .sinkingCold ∧
    nextFlow .sinkingCold = .movingBottom ∧
    nextFlow .movingBottom = .risingHot := by
  decide

/-- Four steps round the loop bring every stage back to
itself. -/
theorem convection_loop_four_steps (s : FlowStage) :
    nextFlow (nextFlow (nextFlow (nextFlow s))) = s := by
  cases s <;> rfl

/-- No stage is followed by itself: the loop always moves
on. -/
theorem no_self_next_flow (s : FlowStage) : nextFlow s ≠ s := by
  cases s <;> decide

theorem rising_moves_up : verticalMotion .risingHot = 1 := rfl

theorem sinking_moves_down : verticalMotion .sinkingCold = -1 := rfl

/-- Rising material moves up and sinking material moves
down, and the two sideways stages have no vertical
motion. -/
theorem vertical_motion_order :
    verticalMotion .sinkingCold < verticalMotion .movingTop ∧
    verticalMotion .movingTop < verticalMotion .risingHot ∧
    verticalMotion .movingBottom = 0 := by
  decide

/-- A cell is exactly as wide as it is deep, at any
depth. -/
theorem cell_width_equals_depth (d : Nat) : cellWidthKm d = d := rfl

/-- A whole mantle cell, 2900 kilometres deep, is 2900
kilometres wide. -/
theorem mantle_cell_width : cellWidthKm 2900 = 2900 := rfl

/-- Four whole mantle cells fit along 11600 kilometres,
and one cell fits along its own width. -/
theorem cells_along_examples :
    cellsAlong 11600 2900 = 4 ∧ cellsAlong 2900 2900 = 1 := by
  decide

/-- More distance never holds fewer cells, at a fixed
cell depth. -/
theorem cells_along_mono (a b d : Nat) (h : a ≤ b) :
    cellsAlong a d ≤ cellsAlong b d := by
  unfold cellsAlong
  exact Nat.div_le_div_right h

/-! ## Problem 22: Core heat flow share

The Earth loses heat through its surface at about 47
terawatts in total. About 12 terawatts of that flow comes
from the core, across the core mantle boundary, and the
remaining 35 terawatts comes from the mantle and crust.
The core share is 12 out of 47, about one quarter of the
total, recorded here as a whole percentage: 25 percent.
The two parts add up to the total. -/

/-- Total surface heat flow, in terawatts. -/
def totalHeatFlowTW : Nat := 47

/-- Heat flow from the core, in terawatts. -/
def coreHeatFlowTW : Nat := 12

/-- Heat flow from the mantle and crust, in terawatts. -/
def mantleCrustHeatFlowTW : Nat := 35

/-- Core share of a total heat flow, as a whole
percentage: core flow times 100 divided by the total. -/
def coreHeatSharePercent (coreFlow totalFlow : Nat) : Nat :=
  coreFlow * 100 / totalFlow

theorem heat_flow_parts_sum :
    coreHeatFlowTW + mantleCrustHeatFlowTW = totalHeatFlowTW := rfl

theorem core_heat_share_example :
    coreHeatSharePercent coreHeatFlowTW totalHeatFlowTW = 25 := rfl

/-- The core supplies less than half of the total heat
flow: twice its flow is still below the total. -/
theorem core_less_than_half_total :
    2 * coreHeatFlowTW < totalHeatFlowTW ∧
    coreHeatFlowTW < mantleCrustHeatFlowTW := by
  decide

/-- A flow equal to the whole total has share 100
percent, and a flow of zero has share zero. -/
theorem heat_share_full_and_zero (t : Nat) (ht : 0 < t) :
    coreHeatSharePercent t t = 100 ∧
    coreHeatSharePercent 0 t = 0 := by
  unfold coreHeatSharePercent
  constructor
  · calc t * 100 / t = 100 * t / t := by rw [Nat.mul_comm]
    _ = 100 := Nat.mul_div_cancel 100 ht
  · simp

/-- The core share rises strictly for the concrete flows
checked here: 6, 12 and 24 terawatts out of 47. -/
theorem core_share_chain :
    coreHeatSharePercent 6 totalHeatFlowTW <
      coreHeatSharePercent coreHeatFlowTW totalHeatFlowTW ∧
    coreHeatSharePercent coreHeatFlowTW totalHeatFlowTW <
      coreHeatSharePercent 24 totalHeatFlowTW := by
  decide

/-! ## Problem 23: Weathering reaction of limestone

Rainwater with dissolved carbon dioxide weathers
limestone. One unit of limestone (calcium carbonate,
CaCO3) reacts with one unit of carbon dioxide and one
unit of water to give one dissolved calcium ion and two
bicarbonate ions: CaCO3 + CO2 + H2O gives Ca and
2 HCO3. The reaction balances: one calcium atom, two
carbon atoms, two hydrogen atoms and six oxygen atoms
sit on each side, and the charges also balance, zero on
the left and plus 2 plus two times minus 1 on the
right. -/

/-- Calcium atoms on the left of the weathering
reaction: one, in the limestone. -/
def weatheringCaLeft : Nat := 1

/-- Calcium atoms on the right: one, in the calcium
ion. -/
def weatheringCaRight : Nat := 1

/-- Carbon atoms on the left: one in the limestone and
one in the carbon dioxide. -/
def weatheringCLeft : Nat := 1 + 1

/-- Carbon atoms on the right: one in each of the two
bicarbonate ions. -/
def weatheringCRight : Nat := 2 * 1

/-- Hydrogen atoms on the left: two, in the water. -/
def weatheringHLeft : Nat := 2

/-- Hydrogen atoms on the right: one in each of the two
bicarbonate ions. -/
def weatheringHRight : Nat := 2 * 1

/-- Oxygen atoms on the left: three in the limestone,
two in the carbon dioxide and one in the water. -/
def weatheringOLeft : Nat := 3 + 2 + 1

/-- Oxygen atoms on the right: three in each of the two
bicarbonate ions. -/
def weatheringORight : Nat := 2 * 3

/-- Charge on the right of the reaction: plus 2 from
the calcium ion and minus 1 from each bicarbonate ion. -/
def weatheringChargeRight : Int := 2 + 2 * (-1)

theorem weathering_calcium_balanced :
    weatheringCaLeft = weatheringCaRight := rfl

theorem weathering_carbon_balanced :
    weatheringCLeft = weatheringCRight := rfl

theorem weathering_hydrogen_balanced :
    weatheringHLeft = weatheringHRight := rfl

theorem weathering_oxygen_balanced :
    weatheringOLeft = weatheringORight := rfl

/-- All four atom counts balance in one statement. -/
theorem weathering_atoms_balanced :
    weatheringCaLeft = weatheringCaRight ∧
    weatheringCLeft = weatheringCRight ∧
    weatheringHLeft = weatheringHRight ∧
    weatheringOLeft = weatheringORight := by
  decide

/-- The charges balance: the right side sums to zero,
the charge of the neutral left side. -/
theorem weathering_charge_balanced : weatheringChargeRight = 0 := rfl

/-- Two limestone units weather the same way, doubled:
two calcium, four carbon and twelve oxygen atoms on
each side. -/
theorem weathering_doubled_balanced :
    2 * weatheringCaLeft = 2 * weatheringCaRight ∧
    2 * weatheringCLeft = 2 * weatheringCRight ∧
    2 * weatheringOLeft = 2 * weatheringORight := by
  decide

/-! ## Problem 24: Soil horizon order

A soil profile is split into horizons in a fixed order
from the surface down: O (organic litter), A (topsoil),
E (leached layer), B (subsoil, where washed down material
collects), C (weathered parent material) and R (solid
bedrock). Each horizon sits strictly below the one above
it, and there are six horizons in all. -/

inductive SoilHorizon where
  | oHorizon | aHorizon | eHorizon | bHorizon | cHorizon | rHorizon
  deriving DecidableEq, Repr

/-- Depth order rank: O horizon 0 (top) to R horizon 5
(bottom). -/
def horizonRank : SoilHorizon -> Nat
  | .oHorizon => 0
  | .aHorizon => 1
  | .eHorizon => 2
  | .bHorizon => 3
  | .cHorizon => 4
  | .rHorizon => 5

/-- The six soil horizons, in order from the surface
down. -/
def soilHorizons : List SoilHorizon :=
  [.oHorizon, .aHorizon, .eHorizon, .bHorizon, .cHorizon, .rHorizon]

/-- True when the first horizon sits strictly below the
second: its rank is strictly higher. -/
def horizonBelow (a b : SoilHorizon) : Bool :=
  horizonRank b < horizonRank a

theorem soil_horizon_count : soilHorizons.length = 6 := rfl

theorem horizon_top : horizonRank .oHorizon = 0 := rfl

theorem horizon_bottom : horizonRank .rHorizon = 5 := rfl

/-- The full soil horizon order as one strict chain. -/
theorem horizon_order_chain :
    horizonRank .oHorizon < horizonRank .aHorizon ∧
    horizonRank .aHorizon < horizonRank .eHorizon ∧
    horizonRank .eHorizon < horizonRank .bHorizon ∧
    horizonRank .bHorizon < horizonRank .cHorizon ∧
    horizonRank .cHorizon < horizonRank .rHorizon := by
  decide

/-- Every horizon rank lies between 0 and 5. -/
theorem horizon_rank_bounds (h : SoilHorizon) :
    horizonRank h ≤ 5 := by
  cases h <;> decide

/-- Bedrock lies below topsoil, and topsoil does not lie
below bedrock. -/
theorem bedrock_below_topsoil : horizonBelow .rHorizon .aHorizon = true := rfl

theorem topsoil_not_below_bedrock : horizonBelow .aHorizon .rHorizon = false := rfl

/-- No horizon lies below itself. -/
theorem no_horizon_below_itself (h : SoilHorizon) : horizonBelow h h = false := by
  cases h <;> rfl

/-! ## Problem 25: River discharge from area and speed

The discharge of a river, the volume of water passing a
point each second, is the cross section area of the
channel times the mean speed of the water: Q equals A
times v. Areas are in square metres, speeds in metres
per second, and discharges in cubic metres per second.
A channel of zero area, or water of zero speed, gives
zero discharge. -/

/-- River discharge, in cubic metres per second: cross
section area in square metres times mean water speed in
metres per second. -/
def riverDischarge (areaM2 speedMPerS : Nat) : Nat :=
  areaM2 * speedMPerS

/-- A channel 10 square metres in cross section with
water moving at 3 metres per second discharges 30 cubic
metres per second. -/
theorem discharge_example : riverDischarge 10 3 = 30 := rfl

theorem discharge_wide_channel : riverDischarge 50 2 = 100 := rfl

/-- Zero area gives zero discharge, at any speed. -/
theorem discharge_zero_area (v : Nat) : riverDischarge 0 v = 0 := by
  unfold riverDischarge
  exact Nat.zero_mul v

/-- Zero speed gives zero discharge, at any area. -/
theorem discharge_zero_speed (a : Nat) : riverDischarge a 0 = 0 := by
  unfold riverDischarge
  exact Nat.mul_zero a

/-- Swapping area and speed gives the same discharge. -/
theorem discharge_comm (a v : Nat) :
    riverDischarge a v = riverDischarge v a := by
  unfold riverDischarge
  exact Nat.mul_comm a v

/-- Doubling the area at a fixed speed doubles the
discharge. -/
theorem discharge_double_area (a v : Nat) :
    riverDischarge (2 * a) v = 2 * riverDischarge a v := by
  unfold riverDischarge
  exact Nat.mul_assoc 2 a v

/-- Doubling the speed at a fixed area doubles the
discharge. -/
theorem discharge_double_speed (a v : Nat) :
    riverDischarge a (2 * v) = 2 * riverDischarge a v := by
  unfold riverDischarge
  calc a * (2 * v) = a * 2 * v := by rw [Nat.mul_assoc]
  _ = 2 * a * v := by rw [Nat.mul_comm a 2]
  _ = 2 * (a * v) := Nat.mul_assoc 2 a v

/-- A bigger channel at the same speed never discharges
less water. -/
theorem discharge_mono_area (a₁ a₂ v : Nat) (h : a₁ ≤ a₂) :
    riverDischarge a₁ v ≤ riverDischarge a₂ v := by
  unfold riverDischarge
  exact Nat.mul_le_mul_right v h

/-! ## Problem 26: Flood recurrence interval

The recurrence interval of a flood is fixed by its rank in
the record: for a record of `n` years, the flood of rank `m`
(the m-th largest) has recurrence interval T = (n + 1) / m
years. A 100 year flood is the largest expected in a 99 year
record ranked first. Its annual chance is 100 / T percent:
a 100 year flood has a 1 percent chance in any one year, and
rarer floods (longer intervals) have smaller annual chances. -/

/-- Recurrence interval in years: (record years + 1) divided
by the flood rank. -/
def floodRecurrenceInterval (recordYears rank : Nat) : Nat :=
  (recordYears + 1) / rank

/-- Annual exceedance chance, as a whole percent: 100 divided
by the recurrence interval in years. -/
def floodAnnualPercent (intervalYears : Nat) : Nat :=
  100 / intervalYears

/-- The largest flood in a 99 year record has a 100 year
recurrence interval. -/
theorem flood_recurrence_example : floodRecurrenceInterval 99 1 = 100 := rfl

/-- The second largest flood in a 99 year record has a 50
year interval, and the fifth largest a 20 year interval:
higher rank (smaller flood) means a shorter interval. -/
theorem flood_recurrence_ranks :
    floodRecurrenceInterval 99 2 = 50 ∧
    floodRecurrenceInterval 99 5 = 20 ∧
    floodRecurrenceInterval 99 10 = 10 := by
  decide

/-- A 100 year flood has a 1 percent annual chance, a 10 year
flood a 10 percent chance. -/
theorem flood_annual_percent_examples :
    floodAnnualPercent 100 = 1 ∧
    floodAnnualPercent 10 = 10 ∧
    floodAnnualPercent 50 = 2 := by
  decide

/-- Rarer floods have smaller annual chances: the annual
percent falls as the interval grows, for the intervals
checked here. -/
theorem flood_annual_percent_chain :
    floodAnnualPercent 100 < floodAnnualPercent 50 ∧
    floodAnnualPercent 50 < floodAnnualPercent 10 := by
  decide

/-- A longer record at the same rank never gives a shorter
recurrence interval. -/
theorem flood_recurrence_mono_record (n₁ n₂ m : Nat) (h : n₁ ≤ n₂) :
    floodRecurrenceInterval n₁ m ≤ floodRecurrenceInterval n₂ m := by
  unfold floodRecurrenceInterval
  exact Nat.div_le_div_right (Nat.add_le_add_right h 1)

/-- A flood whose record length plus one is exactly `t`
times its rank has recurrence interval exactly `t` years:
here the record is `t * m - 1` years for rank `m`. -/
theorem flood_recurrence_exact (t m : Nat) (ht : 0 < t) (hm : 0 < m) :
    floodRecurrenceInterval (t * m - 1) m = t := by
  unfold floodRecurrenceInterval
  have hpos : 0 < t * m := Nat.mul_pos ht hm
  rw [Nat.sub_add_cancel hpos]
  exact Nat.mul_div_cancel t hm

/-! ## Problem 27: Delta formation order

A delta builds in a fixed order. First the river carries
sediment downstream. Where the river meets standing water
its speed drops and the sediment is deposited at the mouth.
The deposited sediment splits the flow into distributary
channels. Finally the deposits build the delta plain
outwards into the basin, progradation. Each stage comes
strictly after the one before it. -/

inductive DeltaStage where
  | sedimentTransport | mouthDeposition | distributarySplit | deltaProgradation
  deriving DecidableEq, Repr

/-- Formation order rank: sediment transport 0 (first) to
delta progradation 3 (last). -/
def deltaRank : DeltaStage -> Nat
  | .sedimentTransport => 0
  | .mouthDeposition => 1
  | .distributarySplit => 2
  | .deltaProgradation => 3

/-- The four delta formation stages, in formation order. -/
def deltaSequence : List DeltaStage :=
  [.sedimentTransport, .mouthDeposition, .distributarySplit, .deltaProgradation]

/-- True when the first stage forms strictly before the
second: its rank is strictly lower. -/
def formsBefore (a b : DeltaStage) : Bool :=
  deltaRank a < deltaRank b

theorem delta_stage_count : deltaSequence.length = 4 := rfl

theorem delta_first_stage : deltaRank .sedimentTransport = 0 := rfl

theorem delta_last_stage : deltaRank .deltaProgradation = 3 := rfl

/-- The full delta formation order as one strict chain. -/
theorem delta_order_chain :
    deltaRank .sedimentTransport < deltaRank .mouthDeposition ∧
    deltaRank .mouthDeposition < deltaRank .distributarySplit ∧
    deltaRank .distributarySplit < deltaRank .deltaProgradation := by
  decide

/-- Every delta stage rank lies between 0 and 3. -/
theorem delta_rank_bounds (s : DeltaStage) :
    deltaRank s ≤ 3 := by
  cases s <;> decide

/-- Sediment is transported before it is deposited, and
deposition comes before the plain builds outwards. -/
theorem transport_before_deposition :
    formsBefore .sedimentTransport .mouthDeposition = true ∧
    formsBefore .mouthDeposition .deltaProgradation = true := by
  decide

/-- No stage forms before itself, and the last stage does
not form before the first. -/
theorem no_stage_before_itself (s : DeltaStage) : formsBefore s s = false := by
  cases s <;> rfl

theorem progradation_not_before_transport :
    formsBefore .deltaProgradation .sedimentTransport = false := rfl

/-! ## Problem 28: Groundwater flow direction, Darcy law

Groundwater flows from high hydraulic head to low hydraulic
head. Darcy's law gives the specific discharge: q = K times
the head drop divided by the flow distance, where K is the
hydraulic conductivity. The total flow through a cross
section is the specific discharge times the area. No head
drop means no flow, and higher conductivity at the same
gradient never gives less flow. -/

/-- Specific discharge by Darcy's law: conductivity times
head drop divided by flow distance. -/
def darcyFlux (conductivity headDrop distance : Nat) : Nat :=
  conductivity * headDrop / distance

/-- Total groundwater flow: specific discharge times the
cross section area. -/
def darcyFlow (conductivity headDrop distance area : Nat) : Nat :=
  darcyFlux conductivity headDrop distance * area

/-- True when groundwater flows from the first point to the
second: the head at the first is strictly higher. -/
def groundwaterFlowsTo (headFrom headTo : Nat) : Bool :=
  headTo < headFrom

/-- With conductivity 10, a head drop of 6 over a distance
of 3 gives a specific discharge of 20. -/
theorem darcy_flux_example : darcyFlux 10 6 3 = 20 := rfl

theorem darcy_flux_example_two : darcyFlux 5 4 2 = 10 := rfl

/-- No head drop means no flow, at any conductivity and
distance. -/
theorem darcy_flux_zero_drop (k d : Nat) : darcyFlux k 0 d = 0 := by
  unfold darcyFlux
  simp

/-- Total flow example: specific discharge 20 through an
area of 4 gives a total flow of 80. -/
theorem darcy_flow_example : darcyFlow 10 6 3 4 = 80 := rfl

/-- Higher conductivity at the same head drop and distance
never gives a smaller specific discharge. -/
theorem darcy_flux_mono_conductivity (k₁ k₂ h d : Nat) (hk : k₁ ≤ k₂) :
    darcyFlux k₁ h d ≤ darcyFlux k₂ h d := by
  unfold darcyFlux
  exact Nat.div_le_div_right (Nat.mul_le_mul_right h hk)

/-- Groundwater flows from a head of 50 to a head of 30, and
not the other way round. -/
theorem groundwater_direction :
    groundwaterFlowsTo 50 30 = true ∧
    groundwaterFlowsTo 30 50 = false := by
  decide

/-- Equal heads give no flow in either direction. -/
theorem groundwater_no_flow_equal_heads (h : Nat) :
    groundwaterFlowsTo h h = false := by
  unfold groundwaterFlowsTo
  exact decide_eq_false (Nat.lt_irrefl h)

/-! ## Problem 29: Erosion rate from slope

Erosion speeds up on steeper slopes: in this simple model
the erosion rate, in millimetres per year, is twice the
slope in percent. Flat ground does not erode, doubling the
slope doubles the erosion rate, and a steeper slope never
erodes more slowly than a gentler one. -/

/-- Erosion rate in millimetres per year: twice the slope
in percent. -/
def erosionRateMmPerYear (slopePercent : Nat) : Nat :=
  2 * slopePercent

/-- Flat ground has zero erosion. -/
theorem erosion_zero_slope : erosionRateMmPerYear 0 = 0 := rfl

/-- A 10 percent slope erodes at 20 millimetres per year,
and a 25 percent slope at 50 millimetres per year. -/
theorem erosion_examples :
    erosionRateMmPerYear 10 = 20 ∧
    erosionRateMmPerYear 25 = 50 := by
  decide

/-- Erosion rises strictly with slope for the slopes
checked here: 5, 10 and 20 percent. -/
theorem erosion_rate_chain :
    erosionRateMmPerYear 5 < erosionRateMmPerYear 10 ∧
    erosionRateMmPerYear 10 < erosionRateMmPerYear 20 := by
  decide

/-- Doubling the slope doubles the erosion rate. -/
theorem erosion_double_slope (s : Nat) :
    erosionRateMmPerYear (2 * s) = 2 * erosionRateMmPerYear s := by
  unfold erosionRateMmPerYear
  omega

/-- A steeper slope never erodes more slowly. -/
theorem erosion_mono (s₁ s₂ : Nat) (h : s₁ ≤ s₂) :
    erosionRateMmPerYear s₁ ≤ erosionRateMmPerYear s₂ := by
  unfold erosionRateMmPerYear
  exact Nat.mul_le_mul_left 2 h

/-! ## Problem 30: Ocean layer temperature order

The open ocean is split by temperature into three layers.
The warm surface (mixed) layer sits on top. Below it the
thermocline is where temperature falls fast with depth.
Below that the deep layer is cold and nearly uniform.
Typical temperatures are about 20 degrees at the surface,
about 10 degrees in the thermocline, and about 4 degrees
in the deep layer: temperature falls as depth rises. -/

inductive OceanLayer where
  | surfaceLayer | thermocline | deepLayer
  deriving DecidableEq, Repr

/-- Depth order rank: surface layer 0 (top) to deep layer
2 (bottom). -/
def oceanLayerRank : OceanLayer -> Nat
  | .surfaceLayer => 0
  | .thermocline => 1
  | .deepLayer => 2

/-- Typical temperature of each layer, in degrees
Celsius. -/
def oceanLayerTempC : OceanLayer -> Nat
  | .surfaceLayer => 20
  | .thermocline => 10
  | .deepLayer => 4

/-- The three ocean layers, in order from the surface
down. -/
def oceanLayers : List OceanLayer :=
  [.surfaceLayer, .thermocline, .deepLayer]

theorem ocean_layer_count : oceanLayers.length = 3 := rfl

theorem ocean_surface_warmest : oceanLayerTempC .surfaceLayer = 20 := rfl

theorem ocean_deep_coldest : oceanLayerTempC .deepLayer = 4 := rfl

/-- Temperature falls strictly with depth: the surface is
warmer than the thermocline, which is warmer than the deep
layer. -/
theorem ocean_temp_chain :
    oceanLayerTempC .deepLayer < oceanLayerTempC .thermocline ∧
    oceanLayerTempC .thermocline < oceanLayerTempC .surfaceLayer := by
  decide

/-- Depth rank rises in the same order that temperature
falls. -/
theorem ocean_rank_chain :
    oceanLayerRank .surfaceLayer < oceanLayerRank .thermocline ∧
    oceanLayerRank .thermocline < oceanLayerRank .deepLayer := by
  decide

/-- Every layer temperature named here lies between 4 and
20 degrees. -/
theorem ocean_temp_bounds (l : OceanLayer) :
    4 ≤ oceanLayerTempC l ∧ oceanLayerTempC l ≤ 20 := by
  cases l <;> decide

/-! ## Problem 31: Tide cycle timing

Most coasts have semidiurnal tides: two high tides and two
low tides each lunar day. Successive high tides are about
12 hours 25 minutes apart, which is 745 minutes. A high
tide and the next low tide are about half that apart. The
full cycle of two high tide intervals is 1490 minutes,
close to the 24 hour 50 minute lunar day. Times are in
minutes from a reference high tide. -/

/-- Minutes between successive high tides for a
semidiurnal tide: 12 hours 25 minutes. -/
def highTideIntervalMin : Nat := 745

/-- Minutes from a high tide to the next low tide: half
the high tide interval, rounded down, 372 minutes. -/
def highToLowMin : Nat := 745 / 2

/-- Time of the `n`-th high tide after a reference high
tide at time zero, in minutes. -/
def highTideTimeMin (n : Nat) : Nat :=
  n * highTideIntervalMin

/-- Number of high tides in one full semidiurnal cycle
pair: two. -/
def highsPerLunarDay : Nat := 2

theorem high_tide_interval : highTideIntervalMin = 745 := rfl

theorem high_to_low_value : highToLowMin = 372 := rfl

/-- The reference high tide is at time zero, the next high
tide at 745 minutes, and the one after at 1490 minutes. -/
theorem high_tide_times :
    highTideTimeMin 0 = 0 ∧
    highTideTimeMin 1 = 745 ∧
    highTideTimeMin 2 = 1490 := by
  decide

/-- Two high tide intervals make 1490 minutes, the length
of the lunar day in this rounded model. -/
theorem tide_cycle_two_intervals :
    2 * highTideIntervalMin = 1490 := rfl

/-- High tide times rise strictly with tide number for
the tides checked here. -/
theorem high_tide_time_chain :
    highTideTimeMin 0 < highTideTimeMin 1 ∧
    highTideTimeMin 1 < highTideTimeMin 2 := by
  decide

/-- Each high tide is exactly one interval after the
previous one. -/
theorem high_tide_step (n : Nat) :
    highTideTimeMin (n + 1) = highTideTimeMin n + 745 := by
  unfold highTideTimeMin highTideIntervalMin
  omega

/-- A high to low step is shorter than a full high to
high interval. -/
theorem high_to_low_shorter : highToLowMin < highTideIntervalMin := by
  decide

/-! ## Problem 32: Coriolis turn direction

The Coriolis effect turns moving air and water because
the Earth rotates. In the northern hemisphere the turn is
to the right of the direction of motion. In the southern
hemisphere the turn is to the left. At the equator there
is no sideways turn. -/

inductive Hemisphere where
  | northern | southern | equator
  deriving DecidableEq, Repr

inductive TurnDirection where
  | toRight | toLeft | noTurn
  deriving DecidableEq, Repr

/-- The Coriolis turn for each hemisphere: right in the
north, left in the south, and none at the equator. -/
def coriolisTurn : Hemisphere -> TurnDirection
  | .northern => .toRight
  | .southern => .toLeft
  | .equator => .noTurn

theorem coriolis_northern_right : coriolisTurn .northern = .toRight := rfl

theorem coriolis_southern_left : coriolisTurn .southern = .toLeft := rfl

theorem coriolis_equator_none : coriolisTurn .equator = .noTurn := rfl

/-- The northern and southern turns are opposite: they
are different, and neither is the no turn case. -/
theorem coriolis_turns_distinct :
    coriolisTurn .northern ≠ coriolisTurn .southern ∧
    coriolisTurn .northern ≠ coriolisTurn .equator ∧
    coriolisTurn .southern ≠ coriolisTurn .equator := by
  decide

/-- No hemisphere has both the northern and the southern
turn: the turn is a single fixed value per hemisphere,
checked here at the two hemispheres. -/
theorem coriolis_opposite :
    coriolisTurn .northern = .toRight ∧
    coriolisTurn .southern = .toLeft ∧
    TurnDirection.toRight ≠ TurnDirection.toLeft := by
  decide

/-! ## Problem 33: Ocean current gyre direction

The large subtropical ocean gyres turn one way in the
northern hemisphere and the opposite way in the southern
hemisphere, driven by the winds and the Coriolis turn.
Northern gyres, like the North Atlantic gyre, turn
clockwise. Southern gyres, like the South Atlantic gyre,
turn counterclockwise. -/

inductive GyreRotation where
  | clockwise | counterclockwise
  deriving DecidableEq, Repr

inductive GyreHemisphere where
  | northern | southern
  deriving DecidableEq, Repr

/-- The rotation of a subtropical gyre in each
hemisphere: clockwise in the north, counterclockwise in
the south. -/
def gyreRotation : GyreHemisphere -> GyreRotation
  | .northern => .clockwise
  | .southern => .counterclockwise

theorem gyre_northern_clockwise :
    gyreRotation .northern = .clockwise := rfl

theorem gyre_southern_counterclockwise :
    gyreRotation .southern = .counterclockwise := rfl

/-- The two gyre rotations are opposite: clockwise is
not counterclockwise. -/
theorem gyre_rotations_opposite :
    gyreRotation .northern ≠ gyreRotation .southern ∧
    GyreRotation.clockwise ≠ GyreRotation.counterclockwise := by
  decide

/-- The gyre rotation matches the Coriolis turn side:
northern gyres turn clockwise, the same side as the
northern Coriolis turn to the right, checked here by
pairing both facts for each hemisphere. -/
theorem gyre_matches_coriolis :
    (gyreRotation .northern = .clockwise ∧
      coriolisTurn .northern = .toRight) ∧
    (gyreRotation .southern = .counterclockwise ∧
      coriolisTurn .southern = .toLeft) := by
  decide

/-! ## Problem 34: Salinity from evaporation balance

Salinity is the mass of dissolved salt per thousand parts
of water, in parts per thousand. Evaporation removes pure
water and leaves the salt behind, so the same salt sits in
less water and the salinity rises. Rain and inflow add pure
water and lower it again. The water left after a balance
step is the starting water plus precipitation minus
evaporation, all in grams for a one kilogram sample. -/

/-- Salinity in parts per thousand: salt in grams times
1000 divided by the water mass in grams. -/
def salinityPpt (saltGrams waterGrams : Nat) : Nat :=
  saltGrams * 1000 / waterGrams

/-- Water left, in grams, after evaporation and
precipitation act on a starting mass of water. -/
def waterAfterBalance (waterGrams evaporationGrams precipitationGrams : Nat) : Nat :=
  waterGrams + precipitationGrams - evaporationGrams

/-- Salinity after an evaporation balance step: the salt
is unchanged, only the water mass changes. -/
def salinityAfterBalance (saltGrams waterGrams evaporationGrams precipitationGrams : Nat) : Nat :=
  salinityPpt saltGrams (waterAfterBalance waterGrams evaporationGrams precipitationGrams)

/-- Ordinary seawater: 35 grams of salt in 1000 grams of
water is 35 parts per thousand. -/
theorem salinity_example : salinityPpt 35 1000 = 35 := rfl

/-- The same salt in half the water is twice as salty:
35 grams in 500 grams of water is 70 parts per thousand. -/
theorem salinity_half_water : salinityPpt 35 500 = 70 := rfl

/-- With no evaporation and no precipitation the water
mass is unchanged, at any starting mass. -/
theorem water_after_no_change (w : Nat) : waterAfterBalance w 0 0 = w := by
  unfold waterAfterBalance
  omega

/-- Evaporating 500 grams from 1000 grams, with no rain,
leaves 500 grams of water. Equal evaporation and rain
leave the water mass unchanged. -/
theorem water_after_balance_examples :
    waterAfterBalance 1000 500 0 = 500 ∧
    waterAfterBalance 1000 200 200 = 1000 := by
  decide

/-- Evaporation raises the salinity of the seawater
sample from 35 to 70 parts per thousand, and rain that
replaces the lost water brings it back to 35. -/
theorem salinity_after_evaporation :
    salinityAfterBalance 35 1000 500 0 = 70 ∧
    salinityAfterBalance 35 1000 500 500 = 35 := by
  decide

/-- Salinity rises strictly along the evaporation steps
checked here: no loss, a quarter lost, and half lost. -/
theorem salinity_rises_with_evaporation :
    salinityAfterBalance 35 1000 0 0 <
      salinityAfterBalance 35 1000 250 0 ∧
    salinityAfterBalance 35 1000 250 0 <
      salinityAfterBalance 35 1000 500 0 := by
  decide

/-- More salt in the same water never gives lower
salinity. -/
theorem salinity_mono_salt (s₁ s₂ w : Nat) (h : s₁ ≤ s₂) :
    salinityPpt s₁ w ≤ salinityPpt s₂ w := by
  unfold salinityPpt
  exact Nat.div_le_div_right (Nat.mul_le_mul_right 1000 h)

/-! ## Problem 35: Wave height from fetch

The fetch is the distance the wind blows over open water
in one direction. A longer fetch lets the wind feed more
energy into the waves, so fetch limited waves grow with
the fetch: no fetch means no waves, and a longer fetch
never gives smaller waves. In this simple model the wave
height in metres is the fetch in kilometres divided by
50, so 50 kilometres of fetch builds 1 metre waves. -/

/-- Wave height in metres for a fetch in kilometres:
the fetch divided by 50. -/
def waveHeightM (fetchKm : Nat) : Nat :=
  fetchKm / 50

/-- No fetch means no waves. -/
theorem wave_height_zero_fetch : waveHeightM 0 = 0 := rfl

/-- A fetch of 100 kilometres builds 2 metre waves, and
a fetch of 200 kilometres builds 4 metre waves. -/
theorem wave_height_example :
    waveHeightM 100 = 2 ∧ waveHeightM 200 = 4 := by
  decide

/-- Wave height rises strictly with fetch for the
fetches checked here: 50, 100 and 200 kilometres. -/
theorem wave_height_chain :
    waveHeightM 50 < waveHeightM 100 ∧
    waveHeightM 100 < waveHeightM 200 := by
  decide

/-- A longer fetch never gives smaller waves. -/
theorem wave_height_mono (f₁ f₂ : Nat) (h : f₁ ≤ f₂) :
    waveHeightM f₁ ≤ waveHeightM f₂ := by
  unfold waveHeightM
  exact Nat.div_le_div_right h

/-- A fetch that is `k` times 50 kilometres builds waves
of exactly `k` metres. -/
theorem wave_height_of_multiple (k : Nat) :
    waveHeightM (k * 50) = k := by
  unfold waveHeightM
  exact Nat.mul_div_cancel k (by decide)

/-- Doubling the fetch doubles the wave height, for a
fetch that is a whole multiple of 50 kilometres. -/
theorem wave_height_double (k : Nat) :
    waveHeightM (2 * (k * 50)) = 2 * k := by
  have h : 2 * (k * 50) = (2 * k) * 50 := by omega
  rw [h]
  exact wave_height_of_multiple (2 * k)

/-! ## Problem 36: Air pressure drop with height

Air pressure falls with height, because there is less air
above pressing down. Near the ground the drop is about
1 hectopascal for every 8 metres climbed, in this simple
model the drop in hectopascals is the height in metres
divided by 8. Sea level pressure is 1013 hectopascals,
so pressure at a height is 1013 minus the drop. -/

/-- Pressure drop in hectopascals at a height in metres:
the height divided by 8. -/
def pressureDropHPa (heightM : Nat) : Nat :=
  heightM / 8

/-- Air pressure in hectopascals at a height in metres:
sea level pressure 1013 minus the drop. -/
def airPressureHPa (heightM : Nat) : Nat :=
  1013 - pressureDropHPa heightM

/-- At sea level the pressure is the full 1013
hectopascals, and the drop is zero. -/
theorem pressure_at_sea_level :
    airPressureHPa 0 = 1013 ∧ pressureDropHPa 0 = 0 := by
  decide

/-- At 800 metres the drop is 100 hectopascals and the
pressure is 913 hectopascals. -/
theorem pressure_example :
    pressureDropHPa 800 = 100 ∧ airPressureHPa 800 = 913 := by
  decide

/-- Pressure falls strictly with height for the heights
checked here: sea level, 800 and 1600 metres. -/
theorem pressure_chain :
    airPressureHPa 1600 < airPressureHPa 800 ∧
    airPressureHPa 800 < airPressureHPa 0 := by
  decide

/-- The drop never falls as height rises. -/
theorem pressure_drop_mono (h₁ h₂ : Nat) (h : h₁ ≤ h₂) :
    pressureDropHPa h₁ ≤ pressureDropHPa h₂ := by
  unfold pressureDropHPa
  exact Nat.div_le_div_right h

/-- Higher ground never has higher pressure: pressure is
nonincreasing with height. -/
theorem pressure_mono (h₁ h₂ : Nat) (h : h₁ ≤ h₂) :
    airPressureHPa h₂ ≤ airPressureHPa h₁ := by
  unfold airPressureHPa
  exact Nat.sub_le_sub_left (pressure_drop_mono h₁ h₂ h) 1013

/-- A height that is `k` times 8 metres gives a drop of
exactly `k` hectopascals. -/
theorem pressure_drop_of_multiple (k : Nat) :
    pressureDropHPa (k * 8) = k := by
  unfold pressureDropHPa
  exact Nat.mul_div_cancel k (by decide)

/-! ## Problem 37: Glacier mass balance sign

A glacier gains ice by snowfall and accumulation, and
loses ice by melting and calving, called ablation. The
mass balance is accumulation minus ablation, here in
centimetres of water equivalent per year. A positive
balance means the glacier gains mass, a negative balance
means it loses mass, and a zero balance means it is
steady. The sign of the balance is the sign of the
difference, nothing else. -/

/-- Mass balance in centimetres of water equivalent:
accumulation minus ablation, as an integer so the sign
is kept. -/
def glacierBalanceCm (accumulationCm ablationCm : Nat) : Int :=
  (accumulationCm : Int) - ablationCm

inductive GlacierTrend where
  | gaining | losing | steady
  deriving DecidableEq, Repr

/-- The trend fixed by the two rates: gaining when
accumulation is strictly higher, losing when ablation
is strictly higher, and steady when they are equal. -/
def glacierTrend (accumulationCm ablationCm : Nat) : GlacierTrend :=
  if ablationCm < accumulationCm then .gaining
  else if accumulationCm < ablationCm then .losing
  else .steady

/-- Accumulation 80 against ablation 50 gives a balance
of plus 30 centimetres: the glacier gains mass. -/
theorem glacier_balance_positive : glacierBalanceCm 80 50 = 30 := by
  decide

/-- Accumulation 40 against ablation 70 gives a balance
of minus 30 centimetres: the glacier loses mass. -/
theorem glacier_balance_negative : glacierBalanceCm 40 70 = -30 := by
  decide

/-- Equal accumulation and ablation give a zero balance,
at any rate. -/
theorem glacier_balance_zero (n : Nat) : glacierBalanceCm n n = 0 := by
  unfold glacierBalanceCm
  simp

/-- The sign of the balance follows the two rates:
more accumulation than ablation means a positive
balance, and more ablation means a negative one. -/
theorem glacier_balance_sign (a b : Nat) :
    (b < a → 0 < glacierBalanceCm a b) ∧
    (a < b → glacierBalanceCm a b < 0) := by
  constructor
  · intro h
    unfold glacierBalanceCm
    omega
  · intro h
    unfold glacierBalanceCm
    omega

theorem glacier_gaining : glacierTrend 80 50 = .gaining := by
  decide

theorem glacier_losing : glacierTrend 40 70 = .losing := by
  decide

theorem glacier_steady : glacierTrend 60 60 = .steady := by
  decide

/-- The three trends are different from each other. -/
theorem glacier_trends_distinct :
    GlacierTrend.gaining ≠ GlacierTrend.losing ∧
    GlacierTrend.losing ≠ GlacierTrend.steady ∧
    GlacierTrend.gaining ≠ GlacierTrend.steady := by
  decide

/-- Classifying by the trend agrees with the sign of
the balance for the three cases checked here: gaining
has a positive balance, losing a negative one, and
steady a zero balance. -/
theorem glacier_trend_matches_balance_sign :
    (glacierTrend 80 50 = .gaining ∧ 0 < glacierBalanceCm 80 50) ∧
    (glacierTrend 40 70 = .losing ∧ glacierBalanceCm 40 70 < 0) ∧
    (glacierTrend 60 60 = .steady ∧ glacierBalanceCm 60 60 = 0) := by
  decide

/-! ## Problem 38: Ice core layer counting

Ice cores are dated by counting annual layers. Each year adds
one layer of snow that later turns to ice, so the layers in a
core can be counted from the surface down, one layer for each
year. A layer counted `n` layers below the surface was laid
down `n` years ago: the surface layer has age zero, and each
extra layer counted adds one year of age. Deeper layers are
therefore older layers. -/

/-- Age in years of the layer that is `layerCount` annual
layers below the surface: one year per counted layer. -/
def iceAgeYears (layerCount : Nat) : Nat :=
  layerCount

/-- Age in years of a layer `extraLayers` layers below a
layer whose age is `surfaceAgeYears`: the starting age plus
one year for each extra layer. -/
def deeperIceAgeYears (surfaceAgeYears extraLayers : Nat) : Nat :=
  surfaceAgeYears + extraLayers

/-- The surface layer has age zero: no layers have been
counted yet. -/
theorem ice_age_at_surface : iceAgeYears 0 = 0 := rfl

/-- Counting 800 annual layers dates the ice at the bottom
of the count to 800 years old. -/
theorem ice_age_example : iceAgeYears 800 = 800 := rfl

/-- Counting 1200 annual layers dates the ice to 1200
years old. -/
theorem ice_age_example_deep : iceAgeYears 1200 = 1200 := rfl

/-- Counting more layers never gives a younger age: the age
from a layer count never falls as the count rises. -/
theorem ice_age_mono (c₁ c₂ : Nat) (h : c₁ ≤ c₂) :
    iceAgeYears c₁ ≤ iceAgeYears c₂ := by
  unfold iceAgeYears
  exact h

/-- Counting more layers gives a strictly older age when
the count is strictly higher. -/
theorem ice_age_strict_mono (c₁ c₂ : Nat) (h : c₁ < c₂) :
    iceAgeYears c₁ < iceAgeYears c₂ := by
  unfold iceAgeYears
  exact h

/-- The age from two counts added together is the sum of
the two ages: counting is additive. -/
theorem ice_age_add (a b : Nat) :
    iceAgeYears (a + b) = iceAgeYears a + iceAgeYears b := rfl

/-- A counted layer has age zero exactly when no layers
were counted: the surface only. -/
theorem ice_age_zero_iff (c : Nat) :
    iceAgeYears c = 0 ↔ c = 0 := by
  unfold iceAgeYears
  exact Iff.rfl

/-- Going 300 layers below a layer that is 500 years old
reaches ice that is 800 years old. -/
theorem deeper_ice_age_example : deeperIceAgeYears 500 300 = 800 := rfl

/-- A deeper layer is at least as old as the layer above
it, at any extra depth. -/
theorem deeper_ice_age_ge (a e : Nat) :
    a ≤ deeperIceAgeYears a e := by
  unfold deeperIceAgeYears
  omega

/-- A layer strictly below another layer is strictly
older than it. -/
theorem deeper_ice_age_strict (a e : Nat) (he : 0 < e) :
    a < deeperIceAgeYears a e := by
  unfold deeperIceAgeYears
  omega

/-! ## Problem 39: Radiometric decay dating

A radioactive parent isotope decays at a fixed rate: in
each half-life period, half of the parent atoms that remain
turn into daughter atoms. So after `n` half-lives the parent
atoms left are the starting number divided by 2 to the power
`n`, and the rest of the starting atoms have become daughter
atoms. After no half-lives nothing has decayed, and each
further half-life leaves at most as many parent atoms as the
step before. -/

/-- Parent atoms left after `halfLives` half-lives, from a
starting number of parent atoms: the start divided by
2 to the power `halfLives`. -/
def parentRemaining (initial halfLives : Nat) : Nat :=
  initial / 2 ^ halfLives

/-- Daughter atoms formed after `halfLives` half-lives:
the starting atoms minus the parent atoms left. -/
def daughterFormed (initial halfLives : Nat) : Nat :=
  initial - parentRemaining initial halfLives

/-- After no half-lives all parent atoms remain, at any
starting number. -/
theorem parent_remaining_no_decay (n : Nat) :
    parentRemaining n 0 = n := by
  unfold parentRemaining
  simp

/-- From 800 parent atoms, one half-life leaves 400, two
leave 200, and three leave 100. -/
theorem parent_remaining_examples :
    parentRemaining 800 1 = 400 ∧
    parentRemaining 800 2 = 200 ∧
    parentRemaining 800 3 = 100 := by
  decide

/-- Parent atoms fall strictly along the first decay steps
from 800 atoms: 800, then 400, then 200, then 100. -/
theorem parent_remaining_chain :
    parentRemaining 800 3 < parentRemaining 800 2 ∧
    parentRemaining 800 2 < parentRemaining 800 1 ∧
    parentRemaining 800 1 < parentRemaining 800 0 := by
  decide

/-- In general, a starting number that is `k` times
2 to the power `n` leaves exactly `k` parent atoms after
`n` half-lives. -/
theorem parent_remaining_of_multiple (k n : Nat) :
    parentRemaining (k * 2 ^ n) n = k := by
  unfold parentRemaining
  exact Nat.mul_div_cancel k (Nat.pow_pos (by decide : 0 < 2))

/-- The parent atoms left never exceed the starting
number, however many half-lives have passed. -/
theorem parent_remaining_le_initial (initial halfLives : Nat) :
    parentRemaining initial halfLives ≤ initial := by
  unfold parentRemaining
  exact Nat.div_le_self initial (2 ^ halfLives)

/-- More starting parent atoms never leave fewer parent
atoms after the same number of half-lives. -/
theorem parent_remaining_mono_initial (a b n : Nat) (h : a ≤ b) :
    parentRemaining a n ≤ parentRemaining b n := by
  unfold parentRemaining
  exact Nat.div_le_div_right h

/-- From 800 parent atoms, three half-lives form 700
daughter atoms, and the parent and daughter atoms add
back up to the starting 800. -/
theorem daughter_formed_example :
    daughterFormed 800 3 = 700 ∧
    parentRemaining 800 3 + daughterFormed 800 3 = 800 := by
  decide

/-- After no half-lives no daughter atoms have formed, at
any starting number. -/
theorem daughter_formed_no_decay (n : Nat) :
    daughterFormed n 0 = 0 := by
  unfold daughterFormed
  rw [parent_remaining_no_decay]
  exact Nat.sub_self n

/-! ## Problem 40: Half-life age equation

The age equation turns a counted number of half-lives into
an age: the age is the number of half-lives that have passed
times the length of one half-life. Carbon 14 has a half-life
of 5730 years, so a sample in which three half-lives have
passed is 3 times 5730, which is 17190, years old. The share
of parent atoms left after `n` half-lives is one part in
2 to the power `n`, so the denominator of that share doubles
with each half-life. -/

/-- Age in years from the number of half-lives passed and
the length of one half-life in years: the two multiplied. -/
def halfLifeAgeYears (halfLives halfLifeYears : Nat) : Nat :=
  halfLives * halfLifeYears

/-- Denominator of the share of parent atoms left after
`halfLives` half-lives: the share left is one part in
this number. -/
def remainingDenominator (halfLives : Nat) : Nat :=
  2 ^ halfLives

/-- The number of half-lives in a sample whose age and
half-life length are known: the age divided by the
half-life length. -/
def halfLivesElapsed (ageYears halfLifeYears : Nat) : Nat :=
  ageYears / halfLifeYears

/-- No half-lives passed means age zero, at any half-life
length. -/
theorem half_life_age_zero (t : Nat) : halfLifeAgeYears 0 t = 0 := by
  unfold halfLifeAgeYears
  exact Nat.zero_mul t

/-- Three carbon 14 half-lives of 5730 years give an age
of 17190 years. -/
theorem half_life_age_carbon_example :
    halfLifeAgeYears 3 5730 = 17190 := rfl

/-- Two half-lives of 4500 years give an age of 9000
years. -/
theorem half_life_age_example_two :
    halfLifeAgeYears 2 4500 = 9000 := rfl

/-- More half-lives never give a younger age, at a fixed
half-life length. -/
theorem half_life_age_mono (a b t : Nat) (h : a ≤ b) :
    halfLifeAgeYears a t ≤ halfLifeAgeYears b t := by
  unfold halfLifeAgeYears
  exact Nat.mul_le_mul_right t h

/-- Ages add over half-lives: the age for two counts added
together is the sum of the two ages. -/
theorem half_life_age_add (a b t : Nat) :
    halfLifeAgeYears (a + b) t =
      halfLifeAgeYears a t + halfLifeAgeYears b t := by
  unfold halfLifeAgeYears
  exact Nat.add_mul a b t

/-- Doubling the number of half-lives doubles the age. -/
theorem half_life_age_double (n t : Nat) :
    halfLifeAgeYears (2 * n) t = 2 * halfLifeAgeYears n t := by
  unfold halfLifeAgeYears
  rw [Nat.mul_assoc]

/-- The age is zero exactly when no half-lives passed or
the half-life length is zero. -/
theorem half_life_age_zero_iff (n t : Nat) :
    halfLifeAgeYears n t = 0 ↔ n = 0 ∨ t = 0 := by
  unfold halfLifeAgeYears
  exact Nat.mul_eq_zero

/-- The share left falls by halves: after no half-lives
the denominator is 1, then 2, then 4, then 8. -/
theorem remaining_denominator_chain :
    remainingDenominator 0 = 1 ∧
    remainingDenominator 1 = 2 ∧
    remainingDenominator 2 = 4 ∧
    remainingDenominator 3 = 8 := by
  decide

/-- Each extra half-life doubles the denominator of the
share left. -/
theorem remaining_denominator_step (n : Nat) :
    remainingDenominator (n + 1) = 2 * remainingDenominator n := by
  unfold remainingDenominator
  rw [Nat.pow_succ']

/-- The denominator of the share left is always positive:
some share is left after any number of half-lives in this
counting. -/
theorem remaining_denominator_pos (n : Nat) :
    0 < remainingDenominator n := by
  unfold remainingDenominator
  exact Nat.pow_pos (by decide : 0 < 2)

/-- A sample 17190 years old with a half-life of 5730
years has passed exactly 3 half-lives, which is the
carbon 14 example read backwards. -/
theorem half_lives_elapsed_carbon_example :
    halfLivesElapsed 17190 5730 = 3 := rfl

/-- In general, an age that is `k` times the half-life
length counts exactly `k` half-lives, whenever the
half-life length is positive. -/
theorem half_lives_elapsed_of_multiple (k t : Nat) (ht : 0 < t) :
    halfLivesElapsed (k * t) t = k := by
  unfold halfLivesElapsed
  exact Nat.mul_div_cancel k ht

/-! ## Problem 41: Fossil succession order

Rock layers can be ordered by the fossils they hold: this
is the principle of fossil succession. Each fossil fauna
appears in a fixed order through the record, oldest first:
trilobite faunas first, then graptolite faunas, then
ammonite faunas, then belemnite faunas, and mammal faunas
last, youngest. A layer with an older fauna lies below a
layer with a younger fauna, and no fauna is older than
itself. -/

inductive FossilFauna where
  | trilobite | graptolite | ammonite | belemnite | mammal
  deriving DecidableEq, Repr

/-- Succession rank: trilobite faunas 1 (oldest) to mammal
faunas 5 (youngest). -/
def fossilRank : FossilFauna -> Nat
  | .trilobite => 1
  | .graptolite => 2
  | .ammonite => 3
  | .belemnite => 4
  | .mammal => 5

/-- The fossil succession, in order from oldest to
youngest. -/
def fossilSuccession : List FossilFauna :=
  [.trilobite, .graptolite, .ammonite, .belemnite, .mammal]

/-- True when the first fauna is strictly older than the
second: its succession rank is strictly lower. -/
def faunaOlderThan (a b : FossilFauna) : Bool :=
  fossilRank a < fossilRank b

theorem fossil_succession_count : fossilSuccession.length = 5 := rfl

theorem fossil_rank_trilobite : fossilRank .trilobite = 1 := rfl

theorem fossil_rank_mammal : fossilRank .mammal = 5 := rfl

/-- The full fossil succession order as one strict chain,
from trilobite faunas up to mammal faunas. -/
theorem fossil_order_chain :
    fossilRank .trilobite < fossilRank .graptolite ∧
    fossilRank .graptolite < fossilRank .ammonite ∧
    fossilRank .ammonite < fossilRank .belemnite ∧
    fossilRank .belemnite < fossilRank .mammal := by
  decide

/-- Every succession rank lies between 1 and 5. -/
theorem fossil_rank_bounds (f : FossilFauna) :
    1 ≤ fossilRank f ∧ fossilRank f ≤ 5 := by
  cases f <;> decide

/-- Trilobite faunas are older than ammonite faunas, and
ammonite faunas are not older than trilobite faunas. -/
theorem trilobite_older_than_ammonite :
    faunaOlderThan .trilobite .ammonite = true := rfl

theorem ammonite_not_older_than_trilobite :
    faunaOlderThan .ammonite .trilobite = false := rfl

/-- No fauna is older than itself. -/
theorem no_fauna_older_than_self (f : FossilFauna) :
    faunaOlderThan f f = false := by
  cases f <;> rfl

/-- One fauna is older than another exactly when its
succession rank is strictly lower. -/
theorem fauna_older_iff_rank (a b : FossilFauna) :
    faunaOlderThan a b = true ↔ fossilRank a < fossilRank b := by
  cases a <;> cases b <;> decide

/-- Ammonite faunas sit in the middle of the succession:
older than mammal faunas and younger than trilobite
faunas. -/
theorem ammonite_between :
    faunaOlderThan .ammonite .mammal = true ∧
    faunaOlderThan .trilobite .ammonite = true := by
  decide

/-! ## Problem 42: Unconformity time gap

An unconformity is a buried erosion surface where rock is
missing from the record. The time gap is the age of the rock
below the surface minus the age of the rock above it, both in
millions of years: the missing time is the difference between
the two ages. Where the ages match there is no gap, and a
bigger age difference below means a bigger gap. -/

/-- Time gap at an unconformity, in millions of years: the
age of the rock below minus the age of the rock above. -/
def unconformityGapMyr (belowMyr aboveMyr : Nat) : Nat :=
  belowMyr - aboveMyr

/-- True when there is an unconformity: the rock below is
strictly older than the rock above. -/
def hasUnconformity (belowMyr aboveMyr : Nat) : Bool :=
  aboveMyr < belowMyr

/-- Rock 500 million years old below rock 300 million years
old leaves a gap of 200 million years. -/
theorem unconformity_gap_example : unconformityGapMyr 500 300 = 200 := rfl

/-- Where the ages match there is no gap. -/
theorem unconformity_gap_zero (a : Nat) : unconformityGapMyr a a = 0 := by
  unfold unconformityGapMyr
  exact Nat.sub_self a

/-- With no rock above yet counted, the gap is the full age
of the rock below. -/
theorem unconformity_gap_no_above (a : Nat) : unconformityGapMyr a 0 = a := by
  unfold unconformityGapMyr
  exact Nat.sub_zero a

/-- The example pair does have an unconformity, and a pair
with equal ages does not. -/
theorem unconformity_present_and_absent :
    hasUnconformity 500 300 = true ∧ hasUnconformity 300 300 = false := by
  decide

/-- The gap plus the age above gives back the age below,
whenever the rock above is no older than the rock below. -/
theorem unconformity_gap_add_back (b a : Nat) (h : a ≤ b) :
    unconformityGapMyr b a + a = b := by
  unfold unconformityGapMyr
  exact Nat.sub_add_cancel h

/-- An older layer below means a gap at least as large, at
a fixed age above. -/
theorem unconformity_gap_mono (b₁ b₂ a : Nat) (h : b₁ ≤ b₂) :
    unconformityGapMyr b₁ a ≤ unconformityGapMyr b₂ a := by
  unfold unconformityGapMyr
  exact Nat.sub_le_sub_right h a

/-! ## Problem 43: Sea level from ice volume

When land ice melts, its water spreads over the oceans and
sea level rises. The rise is the melted ice volume divided
by the ocean area: rise in metres is volume in cubic
kilometres divided by area in thousands of square
kilometres, in the scaled units used here. No melted ice
means no rise, and twice the ice means twice the rise. -/

/-- Sea level rise, in the scaled units used here: melted
ice volume divided by ocean area. -/
def seaLevelRise (iceVolume oceanArea : Nat) : Nat :=
  iceVolume / oceanArea

/-- No melted ice means no sea level rise, at any ocean
area. -/
theorem sea_level_rise_no_ice (a : Nat) : seaLevelRise 0 a = 0 := by
  unfold seaLevelRise
  exact Nat.zero_div a

/-- Ice volume 1000 over ocean area 10 gives a rise of
100. -/
theorem sea_level_rise_example : seaLevelRise 1000 10 = 100 := rfl

/-- Ice volume 360 over ocean area 12 gives a rise of
30. -/
theorem sea_level_rise_example_two : seaLevelRise 360 12 = 30 := rfl

/-- In general, an ice volume that is `k` times the ocean
area gives a rise of exactly `k`, whenever the area is
positive. -/
theorem sea_level_rise_of_multiple (k a : Nat) (ha : 0 < a) :
    seaLevelRise (k * a) a = k := by
  unfold seaLevelRise
  exact Nat.mul_div_cancel k ha

/-- Doubling the melted ice doubles the rise, for ice
volumes that are whole multiples of the ocean area. -/
theorem sea_level_rise_double (k a : Nat) (ha : 0 < a) :
    seaLevelRise (2 * (k * a)) a = 2 * k := by
  have h : 2 * (k * a) = (2 * k) * a := by
    calc 2 * (k * a) = 2 * k * a := by rw [Nat.mul_assoc]
    _ = (2 * k) * a := rfl
  rw [h]
  exact sea_level_rise_of_multiple (2 * k) a ha

/-- More melted ice never gives a smaller rise, at a fixed
ocean area. -/
theorem sea_level_rise_mono (v₁ v₂ a : Nat) (h : v₁ ≤ v₂) :
    seaLevelRise v₁ a ≤ seaLevelRise v₂ a := by
  unfold seaLevelRise
  exact Nat.div_le_div_right h

/-! ## Problem 44: Landslide slope threshold

Loose material on a slope holds up to a threshold angle,
the angle of repose, recorded here as 30 degrees. A slope
below the threshold is stable, and a slope at or above the
threshold can slide: that is where landslides start. A
steeper slope past the threshold stays at risk, and the
amount by which a slope passes the threshold grows with
the slope angle. -/

/-- The landslide threshold angle, in degrees: the angle
of repose used here. -/
def landslideThresholdDeg : Nat := 30

/-- True when a slope of the given angle, in degrees, is
at or above the threshold and can slide. -/
def landslideLikely (angleDeg : Nat) : Bool :=
  landslideThresholdDeg ≤ angleDeg

/-- True when a slope of the given angle, in degrees, is
below the threshold and stable. -/
def slopeStable (angleDeg : Nat) : Bool :=
  angleDeg < landslideThresholdDeg

/-- How far a slope angle passes the threshold, in
degrees: zero for a stable slope. -/
def slopeExcessDeg (angleDeg : Nat) : Nat :=
  angleDeg - landslideThresholdDeg

/-- A gentle slope of 20 degrees is stable and not likely
to slide. -/
theorem slope_stable_example :
    slopeStable 20 = true ∧ landslideLikely 20 = false := by
  decide

/-- A steep slope of 45 degrees can slide and is not
stable. -/
theorem slope_slide_example :
    landslideLikely 45 = true ∧ slopeStable 45 = false := by
  decide

/-- The threshold itself is the boundary: 30 degrees can
slide, and 29 degrees is still stable. -/
theorem slope_threshold_boundary :
    landslideLikely 30 = true ∧ slopeStable 29 = true ∧
    landslideLikely 29 = false := by
  decide

/-- A slope of 45 degrees passes the threshold by 15
degrees, and a stable slope passes it by zero. -/
theorem slope_excess_examples :
    slopeExcessDeg 45 = 15 ∧ slopeExcessDeg 20 = 0 := by
  decide

/-- Any slope at or beyond a slope that can slide can
slide too: risk never falls as a slope steepens past the
threshold. -/
theorem landslide_likely_mono (a b : Nat) (h : a ≤ b)
    (ha : landslideLikely a = true) : landslideLikely b = true := by
  unfold landslideLikely at *
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true ha) h)

/-- A slope is stable exactly when it is not likely to
slide, checked here at the boundary angles 29 and 30. -/
theorem slope_stable_iff_not_likely :
    (slopeStable 29 = true ∧ landslideLikely 29 = false) ∧
    (slopeStable 30 = false ∧ landslideLikely 30 = true) := by
  decide

/-! ## Problem 45: Volcano explosivity index order

The volcano explosivity index, VEI, runs from 0 to 8 and
ranks eruptions by the volume of material they throw out.
The scale is logarithmic: each whole step up multiplies
the volume scale by 10, so a VEI 5 eruption is on a volume
scale ten times a VEI 4 eruption and a hundred times a
VEI 3 eruption. Higher index always means a bigger
eruption, and no eruption ranks above VEI 8 here. -/

inductive VeiClass where
  | vei0 | vei1 | vei2 | vei3 | vei4 | vei5 | vei6 | vei7 | vei8
  deriving DecidableEq, Repr

/-- The VEI number of a class: 0 for the smallest eruptions
to 8 for the largest. -/
def veiIndex : VeiClass -> Nat
  | .vei0 => 0
  | .vei1 => 1
  | .vei2 => 2
  | .vei3 => 3
  | .vei4 => 4
  | .vei5 => 5
  | .vei6 => 6
  | .vei7 => 7
  | .vei8 => 8

/-- Volume scale of a class: 10 to the power of its VEI
number, so each step up multiplies the scale by 10. -/
def veiVolumeScale (c : VeiClass) : Nat :=
  10 ^ veiIndex c

/-- All nine VEI classes, in rising order. -/
def veiScale : List VeiClass :=
  [.vei0, .vei1, .vei2, .vei3, .vei4, .vei5, .vei6, .vei7, .vei8]

/-- True when the first class is a strictly bigger eruption
than the second: its VEI number is strictly higher. -/
def veiBigger (a b : VeiClass) : Bool :=
  veiIndex b < veiIndex a

theorem vei_scale_count : veiScale.length = 9 := rfl

theorem vei_index_top : veiIndex .vei8 = 8 := rfl

theorem vei_index_bottom : veiIndex .vei0 = 0 := rfl

/-- The full VEI order as one strict chain, from VEI 0 up
to VEI 8. -/
theorem vei_order_chain :
    veiIndex .vei0 < veiIndex .vei1 ∧
    veiIndex .vei1 < veiIndex .vei2 ∧
    veiIndex .vei2 < veiIndex .vei3 ∧
    veiIndex .vei3 < veiIndex .vei4 ∧
    veiIndex .vei4 < veiIndex .vei5 ∧
    veiIndex .vei5 < veiIndex .vei6 ∧
    veiIndex .vei6 < veiIndex .vei7 ∧
    veiIndex .vei7 < veiIndex .vei8 := by
  decide

/-- Every VEI number lies between 0 and 8. -/
theorem vei_index_bounds (c : VeiClass) : veiIndex c ≤ 8 := by
  cases c <;> decide

/-- The volume scale steps: VEI 0 has scale 1, VEI 1 has
scale 10, and VEI 2 has scale 100. -/
theorem vei_volume_scale_examples :
    veiVolumeScale .vei0 = 1 ∧ veiVolumeScale .vei1 = 10 ∧
    veiVolumeScale .vei2 = 100 := by
  decide

/-- A VEI 5 eruption is bigger than a VEI 3 eruption, and
a VEI 3 eruption is not bigger than a VEI 5 eruption. -/
theorem vei_five_bigger_than_three :
    veiBigger .vei5 .vei3 = true ∧ veiBigger .vei3 .vei5 = false := by
  decide

/-- No eruption class is bigger than itself. -/
theorem vei_no_self_bigger (c : VeiClass) : veiBigger c c = false := by
  cases c <;> rfl

/-! ## Problem 46: Remote sensing band ratio

Satellites measure reflected light in separate wavelength
bands. Healthy vegetation reflects strongly in the near
infrared and absorbs red light for photosynthesis, so the
ratio of the near infrared reflectance to the red
reflectance is a simple vegetation signal: bare soil and
water give a ratio near 1, while dense green vegetation
gives a ratio of 2 or more. Reflectances are recorded in
whole percent, and the band ratio is the near infrared
value divided by the red value. -/

/-- The band ratio: near infrared reflectance divided by
red reflectance, both in whole percent. -/
def bandRatio (nearInfrared red : Nat) : Nat :=
  nearInfrared / red

/-- The band difference: near infrared minus red, the
numerator signal behind ratio vegetation indices. -/
def bandDifference (nearInfrared red : Nat) : Nat :=
  nearInfrared - red

/-- True when the band ratio marks dense vegetation: the
ratio is at least 2, so the surface reflects at least
twice as much near infrared as red. -/
def denseVegetation (nearInfrared red : Nat) : Bool :=
  2 ≤ bandRatio nearInfrared red

/-- Dense vegetation: reflectances 80 and 20 give ratio 4. -/
theorem band_ratio_example : bandRatio 80 20 = 4 := rfl

/-- Bare ground: reflectances 30 and 25 give ratio 1. -/
theorem band_ratio_bare_example : bandRatio 30 25 = 1 := rfl

/-- In general, a near infrared value that is `k` times the
red value gives band ratio exactly `k`, whenever the red
value is positive. -/
theorem band_ratio_of_multiple (k r : Nat) (hr : 0 < r) :
    bandRatio (k * r) r = k := by
  unfold bandRatio
  exact Nat.mul_div_cancel k hr

/-- Doubling the near infrared reflectance at a fixed
positive red value doubles the band ratio, for reflectances
that are whole multiples of the red value. -/
theorem band_ratio_double (k r : Nat) (hr : 0 < r) :
    bandRatio (2 * (k * r)) r = 2 * k := by
  have h : 2 * (k * r) = (2 * k) * r := by
    calc 2 * (k * r) = 2 * k * r := by rw [Nat.mul_assoc]
    _ = (2 * k) * r := rfl
  rw [h]
  exact band_ratio_of_multiple (2 * k) r hr

/-- The band ratio never falls as the near infrared
reflectance rises, at a fixed red value. -/
theorem band_ratio_mono (n₁ n₂ r : Nat) (h : n₁ ≤ n₂) :
    bandRatio n₁ r ≤ bandRatio n₂ r := by
  unfold bandRatio
  exact Nat.div_le_div_right h

/-- The example surface with reflectances 80 and 20 is
dense vegetation, and the bare ground example is not. -/
theorem dense_vegetation_examples :
    denseVegetation 80 20 = true ∧
    denseVegetation 30 25 = false := by
  decide

/-- The band difference of the dense vegetation example is
60: near infrared exceeds red by 60 points. -/
theorem band_difference_example : bandDifference 80 20 = 60 := rfl

/-! ## Problem 47: Map projection distortion

No flat map of the round Earth can preserve both angles and
areas: every projection distorts something. The Mercator
projection preserves angles, so shapes and compass bearings
are right, but it inflates areas, worse towards the poles:
its scale factor is 1 at the equator, about 1.15 at 30
degrees, 2 at 60 degrees, and about 5.76 at 80 degrees,
recorded here in percent. An equal area projection keeps
areas right and distorts angles instead. -/

inductive MapProjection where
  | mercator | equirectangular | equalArea
  deriving DecidableEq, Repr

/-- True when the projection preserves angles (conformal):
Mercator only, among the projections named here. -/
def preservesAngles : MapProjection -> Bool
  | .mercator => true
  | .equirectangular => false
  | .equalArea => false

/-- True when the projection preserves areas: the equal
area projection only, among the projections named here. -/
def preservesAreas : MapProjection -> Bool
  | .mercator => false
  | .equirectangular => false
  | .equalArea => true

/-- The Mercator scale factor at a latitude, in percent:
100 at the equator, 115 up to 30 degrees, 200 up to 60
degrees, and 576 beyond that towards the poles. -/
def mercatorScalePercent (latitudeDeg : Nat) : Nat :=
  if latitudeDeg = 0 then 100
  else if latitudeDeg ≤ 30 then 115
  else if latitudeDeg ≤ 60 then 200
  else 576

/-- All three projections named here. -/
def mapProjections : List MapProjection :=
  [.mercator, .equirectangular, .equalArea]

theorem map_projection_count : mapProjections.length = 3 := rfl

theorem mercator_preserves_angles :
    preservesAngles .mercator = true ∧
    preservesAreas .mercator = false := by
  decide

theorem equal_area_preserves_areas :
    preservesAreas .equalArea = true ∧
    preservesAngles .equalArea = false := by
  decide

/-- The general rule behind projection distortion: no
projection named here preserves both angles and areas. -/
theorem no_projection_preserves_both (p : MapProjection) :
    (preservesAngles p && preservesAreas p) = false := by
  cases p <;> rfl

/-- The Mercator scale at the named latitudes: 100 at the
equator, 115 at 30 degrees, 200 at 60 degrees, and 576 at
80 degrees. -/
theorem mercator_scale_examples :
    mercatorScalePercent 0 = 100 ∧
    mercatorScalePercent 30 = 115 ∧
    mercatorScalePercent 60 = 200 ∧
    mercatorScalePercent 80 = 576 := by
  decide

/-- The Mercator scale grows strictly with latitude across
the named latitudes: polar areas are inflated the most. -/
theorem mercator_scale_chain :
    mercatorScalePercent 0 < mercatorScalePercent 30 ∧
    mercatorScalePercent 30 < mercatorScalePercent 60 ∧
    mercatorScalePercent 60 < mercatorScalePercent 80 := by
  decide

/-- At 60 degrees the Mercator scale is exactly twice its
equator value. -/
theorem mercator_scale_sixty_double :
    mercatorScalePercent 60 = 2 * mercatorScalePercent 0 := by
  decide

/-! ## Problem 48: Contour line elevation rule

On a topographic map, a contour line joins points of equal
elevation. Successive lines differ by one fixed contour
interval, so the elevation of the `n`-th line from a base
line is the base elevation plus `n` times the interval.
A point that lies between two successive lines has an
elevation strictly between the elevations of those two
lines, and the number of lines crossed by a climb is the
rise divided by the interval. Elevations are in metres. -/

/-- Elevation of contour line number `index`, in metres:
the base line elevation plus `index` times the contour
interval. -/
def contourElevationM (baseM intervalM index : Nat) : Nat :=
  baseM + index * intervalM

/-- The number of contour lines crossed by a climb of
`riseM` metres at the given contour interval. -/
def contourLinesCrossed (riseM intervalM : Nat) : Nat :=
  riseM / intervalM

/-- Line zero is the base line itself: its elevation is
the base elevation, at any interval. -/
theorem contour_elevation_at_base (b i : Nat) :
    contourElevationM b i 0 = b := by
  unfold contourElevationM
  omega

/-- With base 100 metres and interval 20 metres, line 3
sits at 160 metres and line 5 at 200 metres. -/
theorem contour_elevation_examples :
    contourElevationM 100 20 3 = 160 ∧
    contourElevationM 100 20 5 = 200 := by
  decide

/-- Each successive contour line is exactly one interval
higher than the line before it. -/
theorem contour_elevation_step (b i n : Nat) :
    contourElevationM b i (n + 1) = contourElevationM b i n + i := by
  unfold contourElevationM
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Successive lines bracket any point between them: line
`n + 1` is strictly higher than line `n` whenever the
interval is positive, so a point between the lines has an
elevation strictly between the two line elevations. -/
theorem contour_lines_rise (b i n : Nat) (hi : 0 < i) :
    contourElevationM b i n < contourElevationM b i (n + 1) := by
  rw [contour_elevation_step]
  omega

/-- Contour elevations never fall as the line number
rises. -/
theorem contour_elevation_mono (b i n₁ n₂ : Nat) (h : n₁ ≤ n₂) :
    contourElevationM b i n₁ ≤ contourElevationM b i n₂ := by
  unfold contourElevationM
  exact Nat.add_le_add_left (Nat.mul_le_mul_right i h) b

/-- A climb of 100 metres at a 20 metre interval crosses
exactly 5 contour lines. -/
theorem contour_lines_crossed_example :
    contourLinesCrossed 100 20 = 5 := rfl

/-- In general, a climb that is `k` times the interval
crosses exactly `k` lines, whenever the interval is
positive. -/
theorem contour_lines_crossed_of_multiple (k i : Nat) (hi : 0 < i) :
    contourLinesCrossed (k * i) i = k := by
  unfold contourLinesCrossed
  exact Nat.mul_div_cancel k hi

/-! ## Problem 49: Planetary crust types

Planets carry different kinds of crust. Oceanic crust is
thin, dense basalt, about 7 kilometres thick with density
3.0 grams per cubic centimetre. Continental crust is thick
granite rich rock, about 35 kilometres thick and less
dense, about 2.7. The Moon's primary crust, formed as its
magma ocean froze, is anorthosite, about 43 kilometres
thick on average with density about 2.9. Densities are
recorded in tenths of a gram per cubic centimetre. -/

inductive CrustType where
  | oceanic | continental | primary
  deriving DecidableEq, Repr

inductive CrustRock where
  | basalt | granite | anorthosite
  deriving DecidableEq, Repr

/-- Typical thickness of each crust type, in kilometres. -/
def crustTypeThicknessKm : CrustType -> Nat
  | .oceanic => 7
  | .continental => 35
  | .primary => 43

/-- Density of each crust type, in tenths of a gram per
cubic centimetre. -/
def crustTypeDensityTenth : CrustType -> Nat
  | .oceanic => 30
  | .continental => 27
  | .primary => 29

/-- The rock each crust type is made of. -/
def crustTypeRock : CrustType -> CrustRock
  | .oceanic => .basalt
  | .continental => .granite
  | .primary => .anorthosite

/-- All three crust types named here. -/
def crustTypes : List CrustType :=
  [.oceanic, .continental, .primary]

theorem crust_type_count : crustTypes.length = 3 := rfl

theorem oceanic_crust_rock : crustTypeRock .oceanic = .basalt := rfl

theorem continental_crust_rock : crustTypeRock .continental = .granite := rfl

theorem primary_crust_rock : crustTypeRock .primary = .anorthosite := rfl

/-- The three crust types are made of three different
rocks. -/
theorem crust_rocks_distinct :
    crustTypeRock .oceanic ≠ crustTypeRock .continental ∧
    crustTypeRock .continental ≠ crustTypeRock .primary ∧
    crustTypeRock .oceanic ≠ crustTypeRock .primary := by
  decide

/-- Thickness order: oceanic crust is thinnest, then
continental crust, then the Moon's primary crust. -/
theorem crust_thickness_type_chain :
    crustTypeThicknessKm .oceanic < crustTypeThicknessKm .continental ∧
    crustTypeThicknessKm .continental < crustTypeThicknessKm .primary := by
  decide

/-- Oceanic crust is both thinner and denser than
continental crust: that is why ocean floors sit below
continents in isostatic balance. -/
theorem oceanic_thinner_and_denser :
    crustTypeThicknessKm .oceanic < crustTypeThicknessKm .continental ∧
    crustTypeDensityTenth .continental < crustTypeDensityTenth .oceanic := by
  decide

/-- Continental crust is the least dense of the three
types, and oceanic crust the most dense. -/
theorem crust_density_chain :
    crustTypeDensityTenth .continental < crustTypeDensityTenth .primary ∧
    crustTypeDensityTenth .primary < crustTypeDensityTenth .oceanic := by
  decide

/-- Every crust type named here is between 7 and 43
kilometres thick and between 2.7 and 3.0 grams per cubic
centimetre in density. -/
theorem crust_type_bounds (c : CrustType) :
    7 ≤ crustTypeThicknessKm c ∧ crustTypeThicknessKm c ≤ 43 ∧
    27 ≤ crustTypeDensityTenth c ∧ crustTypeDensityTenth c ≤ 30 := by
  cases c <;> decide

/-! ## Problem 50: Impact crater scaling

When an asteroid strikes a planet, the crater it digs is
far wider than the impactor: in this simple scaling rule
the final crater diameter is about 20 times the impactor
diameter, and the crater depth is about a fifth of its
diameter. So a 1 kilometre impactor makes a crater about
20 kilometres wide and 4 kilometres deep, and the roughly
10 kilometre impactor at Chicxulub made a crater about 200
kilometres wide. Sizes are in kilometres. -/

/-- Final crater diameter, in kilometres: about 20 times
the impactor diameter. -/
def craterDiameterKm (impactorKm : Nat) : Nat :=
  20 * impactorKm

/-- Crater depth, in kilometres: about a fifth of the
crater diameter. -/
def craterDepthKm (impactorKm : Nat) : Nat :=
  craterDiameterKm impactorKm / 5

/-- No impactor means no crater. -/
theorem crater_at_zero : craterDiameterKm 0 = 0 := rfl

/-- A 1 kilometre impactor makes a crater 20 kilometres
wide. -/
theorem crater_diameter_example : craterDiameterKm 1 = 20 := rfl

/-- A 10 kilometre impactor, the Chicxulub scale, makes a
crater 200 kilometres wide. -/
theorem crater_diameter_chicxulub : craterDiameterKm 10 = 200 := rfl

/-- The depth is always exactly 4 times the impactor
diameter: a fifth of the diameter of 20 times the
impactor. -/
theorem crater_depth_formula (d : Nat) :
    craterDepthKm d = 4 * d := by
  unfold craterDepthKm craterDiameterKm
  omega

/-- The Chicxulub scale crater is 40 kilometres deep in
this scaling rule. -/
theorem crater_depth_chicxulub : craterDepthKm 10 = 40 := by
  rw [crater_depth_formula]

/-- A bigger impactor never makes a smaller crater: crater
diameter never falls as impactor size rises. -/
theorem crater_diameter_mono (d₁ d₂ : Nat) (h : d₁ ≤ d₂) :
    craterDiameterKm d₁ ≤ craterDiameterKm d₂ := by
  unfold craterDiameterKm
  exact Nat.mul_le_mul_left 20 h

/-- Doubling the impactor doubles the crater diameter. -/
theorem crater_diameter_double (d : Nat) :
    craterDiameterKm (2 * d) = 2 * craterDiameterKm d := by
  unfold craterDiameterKm
  omega

/-- The crater is always far wider than deep: its diameter
is exactly 5 times its depth. -/
theorem crater_diameter_five_times_depth (d : Nat) :
    craterDiameterKm d = 5 * craterDepthKm d := by
  rw [crater_depth_formula]
  unfold craterDiameterKm
  omega

end EarthScience.Core
