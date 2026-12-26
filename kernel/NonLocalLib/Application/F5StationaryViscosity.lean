module

public import NonLocalLib.Application.F5StationaryJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, Theorem 6.5, the full viscosity inequalities
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem trace_perturb (b : OrthonormalBasis (Fin n) ℝ X)
    (T : X →L[ℝ] X) (a : ℝ) : tr b (perturb T a) = tr b T + (n:ℝ)*a := by
  have h (z : X) : perturb T a z = T z + a • z := rfl
  simp only [tr,h,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    b.orthonormal.1,one_pow,mul_one,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

-- claim: F5-t6-5@2
/-- At a contact point, every upper C² test for the signed distance
has nonnegative Laplacian and every lower C² test has nonpositive
Laplacian. Second derivatives are traced in any orthonormal basis. -/
theorem signed_viscosity [NeZero n] (he : MeasurableSet E) (hm : Minimal b Ω E)
    (hrep : Representative Ω E) (hx : x ∈ frontier E) (ho : Ω ∈ 𝓝 x)
    (hf : ContDiffAt ℝ 2 f x) (hcontact : f x = signedDistance E x) :
    ((∀ᶠ y in 𝓝 x, signedDistance E y ≤ f y) →
      0 ≤ ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i)) ∧
    ((∀ᶠ y in 𝓝 x, f y ≤ signedDistance E y) →
      (∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i)) ≤ 0) := by
  rw [distanceZero E hx] at hcontact
  rw [← second_trace]
  let T := secondJet f x
  let p := firstJet f x
  have hs : Sym T := second_sym hf
  have hL (s : ℝ) : Tendsto (fun t => tr b (perturb T (s*t))) (𝓝[>] 0) (𝓝 (tr b T)) := by
    simp only [trace_perturb]
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((h.const_mul s).const_mul (n:ℝ)).const_add (tr b T)
  constructor
  · intro h
    apply ge_of_tendsto (hL 2)
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (signed_distance_tests (p := p) he hm hrep hx ho (change_sym hs (2*t))).2.1 ?_
    filter_upwards [h,jet_error hf hcontact ht] with y hy hy'
    rw [change_test]
    change |f y - test x p T y| ≤ t * dist y x ^ 2 at hy'
    linarith [(abs_le.mp hy').2]
  intro h
  apply le_of_tendsto (hL (-2))
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (signed_distance_tests (p := p) he hm hrep hx ho (change_sym hs (-2*t))).2.2 ?_
  filter_upwards [h,jet_error hf hcontact ht] with y hy hy'
  rw [change_test]
  change |f y - test x p T y| ≤ t * dist y x ^ 2 at hy'
  linarith [(abs_le.mp hy').1]

#print axioms signed_viscosity

end NonLocalLib.Application.F5.ClassicalArea
