import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Zipper unfoldings of convex polyhedra

Source: https://topp.openproblem.net/p77
Credit: @huynd2210

The cut is a simple polygonal arc on the surface. Its segments can
cross a face. An unfolding is a development into the plane, with
non-overlap in the interior. Distinct boundary copies can touch.
-/

namespace OMA.S_e_topp77_zipper

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A finite union of straight segments, with no restriction on their
directions or on the locations of their endpoints. -/
def polygonal {E : Type} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ pieces : Finset (E × E), S = ⋃ p ∈ pieces, segment ℝ p.1 p.2

/-- A solid convex polyhedron. The generating set can contain redundant
points, so the vertices to be visited are the extreme points of the hull. -/
def polyhedron (P : Set Space) : Prop :=
  (∃ V : Finset Space, P = convexHull ℝ (V : Set Space)) ∧ (interior P).Nonempty

def zipper (P C : Set Space) : Prop :=
  C ⊆ frontier P ∧ P.extremePoints ℝ ⊆ C ∧ polygonal C ∧
  ∃ γ : ℝ → Space, ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
    γ '' Set.Icc 0 1 = C

/-- Triangles can subdivide faces along the cut. In a flat triangle
Euclidean distance is the intrinsic distance. The distance condition
on its uncut points determines a rigid placement of the triangle,
without identifying the two banks of the cut. -/
def piecewiseRigid (P C : Set Space) (f : Space → Plane) : Prop :=
  ∃ tiles : Finset (Set Space), frontier P = (⋃ T ∈ tiles, T) ∧
    ∀ T ∈ tiles, (∃ a b c : Space, T = convexHull ℝ ({a, b, c} : Set Space)) ∧
      ∀ x ∈ T \ C, ∀ y ∈ T \ C, dist (f x) (f y) = dist x y

/-- Use the interior of the cut-open surface. One continuous map there
keeps all uncut seams glued. Global injectivity forbids overlaps.
A finite polygonal cut admits a finite refinement into flat triangles,
so conversely an ordinary unfolding gives such a map on that refinement. -/
def unfolds (P C : Set Space) : Prop :=
  let U := frontier P \ C
  ∃ f : Space → Plane, ContinuousOn f U ∧ Set.InjOn f U ∧ piecewiseRigid P C f ∧
    IsOpen (f '' U) ∧ IsConnected (f '' U) ∧ polygonal (frontier (f '' U))

theorem main : ∀ P : Set Space, polyhedron P →
    ∃ C : Set Space, zipper P C ∧ unfolds P C := by
  sorry

end OMA.S_e_topp77_zipper
