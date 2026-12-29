module
public import NonLocalLib.Application.I6LoadChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Transport of the strong-load space on any bounded base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

/-- The Laplacian image of the second-order Dirichlet domain. -/
def lapStrongData (T : Board d h C N ι σ) : Set (Lp ℝ 2 (baseVol T)) :=
  {g | ∃ u, lapGraph T u g ∧ ∃ q, (u,q) ∈ secondGraph T}

namespace Form
variable {D : Form T B A} [CompleteSpace F]

/-- A bounded invertible change of L² data preserving the full weak solution. -/
structure Transport (D : Form T B A) where
  e : Lp ℝ 2 (baseVol T) ≃L[ℝ] Lp ℝ 2 (baseVol T)
  solves : ∀ x, D.poisson (e x) (B.inc.adjoint x)

theorem transport [NeZero d] (D : Form T B A) (ha : 1 ≤ A) (hs : D.scalarDiffusion) :
    Nonempty D.Transport := by
  obtain ⟨e,he⟩ := D.load_change ha hs
  exact ⟨e,he⟩

namespace Transport
variable (R : D.Transport)
theorem lifts (x : Lp ℝ 2 (baseVol T)) :
    lapGraph T (D.pair (B.inc.adjoint x)) (R.e x) :=
  (D.graph_pair _ _).mpr (R.solves x)

theorem identifies [NeZero d] (ha : 1 ≤ A)
    {u : PairSpace T} {g : Lp ℝ 2 (baseVol T)} (hg : lapGraph T u g) :
    D.pair (B.inc.adjoint (R.e.symm g)) = u := by
  have hu := hg.1
  rw [← D.domain] at hu
  obtain ⟨v,rfl⟩ := hu
  have ht := R.solves (R.e.symm g)
  rw [R.e.apply_symm_apply] at ht
  exact congrArg D.pair ((D.weak_poisson ha g).unique ht ((D.graph_pair v g).mp hg))

theorem strong_data [NeZero d] (ha : 1 ≤ A) (x : Lp ℝ 2 (baseVol T)) :
    R.e x ∈ lapStrongData T ↔ x ∈ D.loads := by
  constructor
  · rintro ⟨u,hu,q,hq⟩
    have he := R.identifies ha hu
    rw [R.e.symm_apply_apply] at he
    rw [← he] at hq
    exact ⟨q,hq⟩
  exact fun hx => ⟨_,R.lifts x,hx⟩

theorem image_eq [NeZero d] (ha : 1 ≤ A) :
    R.e '' (D.loads : Set (Lp ℝ 2 (baseVol T))) = lapStrongData T := by
  ext y
  obtain ⟨x,rfl⟩ := R.e.surjective y
  rw [R.strong_data ha]
  constructor
  · rintro ⟨z,hz,he⟩
    exact R.e.injective he ▸ hz
  exact fun hx => ⟨x,hx,rfl⟩

include R in
theorem tests_iff [NeZero d] (ha : 1 ≤ A) :
    D.completeTests ↔ Dense (lapStrongData T) := by
  rw [D.dual,← R.image_eq ha]
  change Dense (D.loads : Set (Lp ℝ 2 (baseVol T))) ↔ Dense (R.e.toHomeomorph '' _)
  rw [dense_iff_closure_eq,dense_iff_closure_eq,← R.e.toHomeomorph.image_closure]
  constructor
  · intro h
    rw [h,Set.image_univ,Set.range_eq_univ.mpr R.e.toHomeomorph.surjective]
  intro h
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y,hy,he⟩ := (show R.e.toHomeomorph x ∈ R.e.toHomeomorph ''
    closure (D.loads : Set (Lp ℝ 2 (baseVol T))) by rw [h]; trivial)
  exact R.e.injective he ▸ hy

#print axioms transport
#print axioms lifts
#print axioms identifies
#print axioms strong_data
#print axioms image_eq
#print axioms tests_iff

end Transport

end Form

end NonLocalLib.Application.I6.Graded.Fifth
