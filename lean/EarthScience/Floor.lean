import Init

/-!
# Earth science, floor

This file states the first definitions for this field.
A claim in this field can be stated in Lean only after these definitions exist.
This file uses Lean core only. Every proof in this file is complete.
-/

namespace EarthScience.Floor

inductive PlateBoundary where
  | divergent | convergent | transform
  deriving DecidableEq, Repr

/-- True when two plates move apart at the boundary. -/
def PlateBoundary.movesApart : PlateBoundary -> Bool
  | .divergent => true
  | .convergent => false
  | .transform => false

inductive EarthLayer where
  | crust | mantle | outerCore | innerCore
  deriving DecidableEq, Repr

theorem divergent_movesApart : PlateBoundary.movesApart .divergent = true := rfl

theorem convergent_not_movesApart : PlateBoundary.movesApart .convergent = false := rfl

end EarthScience.Floor
