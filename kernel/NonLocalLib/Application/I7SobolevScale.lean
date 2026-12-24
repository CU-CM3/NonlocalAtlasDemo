module

public import NonLocalLib.Application.I7Source
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import NonLocalLib.Application.I7Regularity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.I7.Approximation

open NonLocalLib.Kernel.Optimality

/-!
# I7 · Sobolev exponents up to the Lipschitz endpoint

The fractional seminorm uses distance truncated above by one. This
changes only the L²-controlled far part. At order one we use the
two-point L² upper-gradient characterization on a smooth bounded domain.
Lower orders are included to make the capping at order one explicit.
-/

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} {n : ℕ} {r t : ℝ}

def weight (n : ℕ) (r : ℝ) (q : X × X) :=
  (max 1 (dist q.1 q.2)⁻¹) ^ ((n : ℝ) + 2*r)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem weight_nonneg (n : ℕ) (r : ℝ) (q : X × X) : 0 ≤ weight n r q :=
  Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem weight_mono (h : r ≤ t) (n : ℕ) (q : X × X) :
    weight n r q ≤ weight n t q :=
  Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith only [h])

theorem weight_meas (n : ℕ) (r : ℝ) : Measurable (weight n r : X × X → ℝ) :=
  (measurable_const.max measurable_dist.inv).pow_const _

def Endpoint (μ : Measure X) (z : X → ℝ) :=
  ∃ g : X → ℝ, MemLp g 2 μ ∧
    ∀ᵐ q ∂μ.prod μ, |z q.1 - z q.2| ≤ dist q.1 q.2 * (g q.1 + g q.2)

def Orders (μ : Measure X) (n : ℕ) (z : X → ℝ) (t : ℝ) :=
  (∀ r, 0 < r → r < 1 → r ≤ t → Integrable (density (weight n r) z) (μ.prod μ)) ∧
  (1 ≤ t → Endpoint μ z)

omit [BorelSpace X] [SecondCountableTopology X] in
theorem orders_mono {z : X → ℝ} (h : Orders μ n z t) (e : r ≤ t) :
    Orders μ n z r :=
  ⟨fun s a b c => h.1 s a b (c.trans e),fun c => h.2 (c.trans e)⟩

theorem orders_of_density {z : X → ℝ} (m : Measurable z)
    (b : r < 1) (i : Integrable (density (weight n r) z) (μ.prod μ)) :
    Orders μ n z r := by
  refine ⟨?_,fun h => False.elim ((not_le.mpr b) h)⟩
  intro s _ _ e
  refine i.mono' ?_ (Eventually.of_forall fun q => ?_)
  · unfold density
    exact ((weight_meas n s).mul (((m.comp measurable_fst).sub
      (m.comp measurable_snd)).pow_const (2 : ℕ))).aestronglyMeasurable
  unfold density
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (weight_mono e n q) (sq_nonneg _)

variable [SFinite μ] {a b α : ℝ} {p z : X → ℝ}
omit [SFinite μ] [BorelSpace X] [SecondCountableTopology X] in
theorem endpoint_clip (hα : 0 < α)
    (proj : ∀ᵐ x ∂μ, z x = min b (max a (-p x / α))) (u : Endpoint μ p) :
    Endpoint μ z := by
  obtain ⟨g,i,j⟩ := u
  refine ⟨(α⁻¹ : ℝ) • g, i.const_smul _,?_⟩
  filter_upwards [j,Measure.quasiMeasurePreserving_fst.ae proj,
    Measure.quasiMeasurePreserving_snd.ae proj] with q h l r
  rw [l,r,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_add,
    mul_left_comm,← div_eq_inv_mul]
  refine le_trans ?_ (div_le_div_of_nonneg_right h hα.le)
  apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg (abs_nonneg _) hα.le)).mp
  rw [sq_abs,div_pow,sq_abs]
  exact clip_pair _ _ hα

theorem orders_clip (hα : 0 < α) (mz : Measurable z)
    (proj : ∀ᵐ x ∂μ, z x = min b (max a (-p x / α))) (u : Orders μ n p 1) :
    Orders μ n z 1 := by
  refine ⟨?_,fun _ => endpoint_clip hα proj (u.2 le_rfl)⟩
  intro t h g e
  exact (clip_integrable hα proj mz (weight_meas _ _) (weight_nonneg _ _) (u.1 t h g e)).1

#print axioms orders_clip

end NonLocalLib.Application.I7.Approximation
end
