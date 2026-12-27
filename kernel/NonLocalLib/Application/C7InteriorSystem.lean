module

public import NonLocalLib.Application.C7InteriorPoincare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Double-cone kernels and the original weak equation in bond variables
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open C7Fubini

variable {s r a b : ℝ} {k : E → ℝ} {u v : Fields E E} {Ω Λ : Set E}


/-- Equation (3.1). As in C7Korn, r=0 encodes the untruncated kernel. -/
def coneKernel (s r : ℝ) (Λ : Set E) (m : E → ℝ) (z : E) :=
  if z ∈ Λ ∧ (r = 0 ∨ ‖z‖ < r) then m z * radial s z else 0

omit [FiniteDimensional ℝ E] in
theorem cone_law (hs : 0 < s) (hl : s < 1) (hr : 0 ≤ r)
    (hΛ : Cone Λ) (he : ∀ z, -z ∈ Λ ↔ z ∈ Λ) (m : E → ℝ)
    (hm : Measurable m) (hev : ∀ z, m (-z) = m z)
    (ha : 0 < a) (hb : 0 < b) (H : ∀ z, a ≤ m z ∧ m z ≤ b) :
    Law s b (coneKernel s r Λ m) := by
  refine ⟨hs,hl,hb,?_,?_,?_,?_,Λ,a,r,hΛ,ha,hr,?_⟩
  · have hn : MeasurableSet {z : E | r = 0 ∨ ‖z‖ < r} := by
      by_cases h : r = 0
      · simp [h]
      simpa [h] using measurableSet_lt (measurable_id (α := E)).norm (measurable_const (a := r))
    exact Measurable.ite (hΛ.opened.measurableSet.inter hn)
      (hm.mul (by unfold radial; fun_prop)) measurable_const
  · intro z
    unfold coneKernel
    split
    · exact mul_nonneg (ha.le.trans (H z).1) (radial_nonneg _ _)
    exact le_rfl
  · intro z
    simp only [coneKernel,he,norm_neg,hev,radial]
  · intro z
    unfold coneKernel
    split
    · exact mul_le_mul_of_nonneg_right (H z).2 (radial_nonneg _ _)
    exact mul_nonneg hb.le (radial_nonneg _ _)
  intro z hz ht
  rw [coneKernel,ite_eq_left (And.intro hz ht)]
  exact mul_le_mul_of_nonneg_right (H z).1 (radial_nonneg _ _)

def Test (Ω : Set E) (k : E → ℝ) (u : Fields E E) :=
  Supported Ω u ∧ energy (coneCost k u) ≠ ∞

/-- Definition 2.1 after y=x+z. The symmetric kernel has no skew term. -/
def weak (k : E → ℝ) (u w : Fields E E) :=
  (1/2:ℝ) * ∫ z, ∫ x, k z * (projected u z x * projected w z x)

def Dirichlet (Ω : Set E) (k : E → ℝ) (f u : Fields E E) :=
  Supported Ω f ∧ Test Ω k u ∧ ∀ w : Fields E E, Test Ω k w →
    weak k u w = ∫ x, ⟪f x,w x⟫

theorem Law.test (K : Law s b k) :
    Test Ω k u ↔ Supported Ω u ∧ Admits k u := by
  rw [Test,energy_cost K.nn]
  apply and_congr_right
  intro _
  have h := hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (f := ae volume) (cost_nn K.nn u))
  exact ⟨fun he => ⟨(cost_meas K.meas _).aestronglyMeasurable,h.mpr (lt_top_iff_ne_top.mpr he)⟩,
    fun hu => (h.mp (Integrable.hasFiniteIntegral hu)).ne⟩

theorem Law.solves (K : Law s b k) {f : Fields E E} (hu : Dirichlet Ω k f u) :
    Solves Ω k f u := by
  obtain ⟨h₁,h₂⟩ := K.test.mp hu.2.1
  refine ⟨h₁,h₂,fun v hv hi => ?_⟩
  have he := hu.2.2 v (K.test.mpr ⟨hv,hi⟩)
  rw [← L2.inner_def] at he
  have hw : weak k u v = (1/2:ℝ) * form k u v := by
    simp_rw [weak,form,bond_inner,integral_const_mul]
  rw [hw] at he
  linarith

end NonLocalLib.Application.C7.Interior
