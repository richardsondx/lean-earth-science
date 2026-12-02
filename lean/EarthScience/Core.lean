import Init

/-!
# Earth science, core

Textbook results for the first gap problems of the coverage bench.
Lean core only. Every proof is complete.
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

end EarthScience.Core
