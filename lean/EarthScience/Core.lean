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

end EarthScience.Core
