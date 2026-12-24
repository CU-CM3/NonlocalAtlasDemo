module

public import NonLocalLib.Application.E1Range
public import NonLocalLib.Application.E1Interior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E1 · From the product-space minimizer to Sobolev functions

The kernel bounds identify finite energy with the homogeneous
fractional seminorm. On a bounded domain, one finite row of that
seminorm gives the missing local Lp estimate. The exterior datum
supplies the remainder of the global integral.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1Admissible
open MeasureTheory Real Set Metric Filter Topology E1Range E1Best E12Energy
open scoped ENNReal

variable {p a l Λ : ℝ} {q : ℝ≥0∞}

theorem split_bound (hp : 0 ≤ p) {x y z : ℝ} (hz : |z| ≤ |x|+|y|) :
    |z|^p ≤ 2^p * (|x|^p+|y|^p) := by
  have h : |z| ≤ 2*max |x| |y| :=
    hz.trans (by linarith only [le_max_left |x| |y|,le_max_right |x| |y|])
  have hm : 0 ≤ max |x| |y| := (abs_nonneg _).trans (le_max_left _ _)
  apply (rpow_le_rpow (abs_nonneg _) h hp).trans
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |x| |y| with h₁|h₁
  · rw [max_eq_right h₁]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h₁]
  exact le_add_of_nonneg_right (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
    {g u v : E → ℝ} {Ω : Set E} {K : E → E → ℝ}

def Admissible (μ : Measure E) (Ω : Set E) (p a : ℝ) (g u : E → ℝ) : Prop :=
  Space μ p a u ∧ Exterior μ Ω g u

def energy (p : ℝ) (K : E → E → ℝ) (u : E → ℝ) (z : E × E) :=
  K z.1 z.2 * |u z.1-u z.2|^p

def cost (μ : Measure E) (p : ℝ) (K : E → E → ℝ) (u : E → ℝ) :=
  ∫ z, energy p K u z ∂μ.prod μ

def Minimizer (μ : Measure E) (Ω : Set E) (p a : ℝ) (K : E → E → ℝ)
    (g u : E → ℝ) : Prop :=
  ∀ v, Admissible μ Ω p a g v → cost μ p K u ≤ cost μ p K v

structure Elliptic (μ : Measure E) (a l Λ : ℝ) (K : E → E → ℝ) : Prop where
  upper : Upper μ a Λ K
  positive : ∀ᵐ z ∂μ.prod μ, 0 < K z.1 z.2
  constant : 0 < l
  lower : ∀ᵐ z ∂μ.prod μ, l * radial a (z.1-z.2) ≤ K z.1 z.2

theorem energy_eq (hp : 0 < p) (hK : Upper μ a Λ K) (u : E → ℝ) (z : E × E) :
    |increment p K u z| ^ p = energy p K u z := by
  have h := rpow_nonneg (hK.pos z.1 z.2) p⁻¹
  rw [increment,abs_mul,abs_of_nonneg h,mul_rpow h (abs_nonneg _),
    rpow_inv_rpow (hK.pos _ _) hp.ne']
  rfl

theorem energy_int (hu : Space μ p a u) (hK : Upper μ a Λ K) :
    Integrable (energy p K u) (μ.prod μ) := by
  have hm : Measurable (energy p K u) := hK.meas.mul
    ((continuous_abs.measurable.comp ((hu.measurable.comp measurable_fst).sub
      (hu.measurable.comp measurable_snd))).pow_const _)
  apply (hu.seminorm.const_mul Λ).mono' hm.aestronglyMeasurable
  filter_upwards [hK.bound] with z hz
  simp only [Real.norm_eq_abs,energy,density,
    abs_of_nonneg (mul_nonneg (hK.pos _ _) (rpow_nonneg (abs_nonneg _) p))]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz (by positivity)

theorem represent (hp : Power p q) (hu : Space μ p a u) (hK : Upper μ a Λ K) :
    ∃ G : Lp ℝ q (μ.prod μ), Represents μ p K u G := by
  have hm : Measurable (increment p K u) := (hK.meas.pow_const _).mul
    ((hu.measurable.comp measurable_fst).sub (hu.measurable.comp measurable_snd))
  have hi : MemLp (increment p K u) q (μ.prod μ) := by
    apply (hp.mem hm).mp
    simp only [energy_eq hp.positive hK]
    exact energy_int hu hK
  exact ⟨hi.toLp _,hi.coeFn_toLp⟩

theorem cost_eq (hp : Power p q) (hK : Upper μ a Λ K)
    {G : Lp ℝ q (μ.prod μ)} (he : Represents μ p K u G) :
    cost μ p K u = ‖G‖^p := by
  rw [cost,hp.energy]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz,energy_eq hp.positive hK]

variable [BorelSpace E] [SecondCountableTopology E]

theorem seminorm (hp : Power p q) (hK : Elliptic μ a l Λ K) (hu : Measurable u)
    {G : Lp ℝ q (μ.prod μ)} (he : Represents μ p K u G) :
    Integrable (density p a u) (μ.prod μ) := by
  have hm : Measurable (density p a u) := by
    unfold density radial
    fun_prop
  apply ((hp.int G).div_const l).mono' hm.aestronglyMeasurable
  filter_upwards [he,hK.lower] with z hz h
  rw [hz,energy_eq hp.positive hK.upper,Real.norm_eq_abs,density,energy,
    abs_of_nonneg (mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _)),
    le_div_iff₀ hK.constant,mul_comm _ l,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem row_bound (ha : 0 < a) (hp : 0 < p) {x y : E} {R : ℝ}
    (hd : ‖x-y‖ ≤ R) (u : E → ℝ) :
    |u x|^p ≤ 2^p*(|u y|^p + R^a*density p a u (x,y)) := by
  apply (split_bound hp.le (x := u y) (y := u x-u y)
    (show |u x| ≤ |u y| + |u x-u y| by
      simpa only [add_sub_cancel] using abs_add_le (u y) (u x-u y))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  by_cases h : x = y
  · simp only [h,sub_self,abs_zero,zero_rpow hp.ne',density,mul_zero]
    exact le_rfl
  have hd' := rpow_pos_of_pos (norm_sub_pos_iff.mpr h) a
  rw [density,radial,rpow_neg (norm_nonneg _),← mul_assoc]
  apply le_mul_of_one_le_left (by positivity)
  rw [← div_eq_mul_inv,one_le_div hd']
  exact rpow_le_rpow (norm_nonneg _) hd ha.le


variable [ProperSpace E] [IsLocallyFiniteMeasure μ]

theorem whole_space (ha : 0 < a) (hp : 0 < p) (hΩ : MeasurableSet Ω)
    (hD : Bornology.IsBounded Ω) (hΩ' : μ Ωᶜ ≠ 0)
    (hg : Space μ p a g) (hu : Measurable u) (he : Exterior μ Ω g u)
    (h : Integrable (density p a u) (μ.prod μ)) :
    Space μ p a u := by
  obtain ⟨y,_,hy⟩ := anchor hΩ' h.prod_left_ae
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball y).mp hD
  let R := max r 1
  have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  let H := Ω.indicator (fun _ : E => |u y|^p)
  have hH : Integrable H μ :=
    (integrableOn_const hD.measure_lt_top.ne).integrable_indicator hΩ
  refine ⟨hu,?_,h⟩
  apply (hg.finite.add ((hH.add (hy.const_mul (R^a))).const_mul (2^p))).mono'
    ((continuous_abs.measurable.comp hu).pow_const _).aestronglyMeasurable
  filter_upwards [he] with x hx
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) p),Pi.add_apply]
  by_cases hin : x ∈ Ω
  · rw [show H x = |u y|^p from indicator_of_mem hin _]
    have hd : ‖x-y‖ ≤ R := by
      rw [← dist_eq_norm]
      exact (mem_ball.mp (hr hin)).le.trans (le_max_left _ _)
    exact (row_bound ha hp hd u).trans (le_add_of_nonneg_left (rpow_nonneg (abs_nonneg (g x)) p))
  rw [hx hin,show H x = 0 from indicator_of_notMem hin _,zero_add]
  apply le_add_of_nonneg_right
  unfold density
  exact mul_nonneg (by positivity) (mul_nonneg (rpow_nonneg hR _)
    (mul_nonneg (rad_nn _ _) (by positivity)))

theorem existence (ha : 0 < a) (hp : Power p q) [Fact (1 ≤ q)]
    (hΩ : MeasurableSet Ω) (hD : Bornology.IsBounded Ω) (hΩ' : μ Ωᶜ ≠ 0)
    (hg : Space μ p a g) (hK : Elliptic μ a l Λ K) :
    ∃ u, Admissible μ Ω p a g u ∧ Minimizer μ Ω p a K g u ∧
      ∀ v, Admissible μ Ω p a g v → Minimizer μ Ω p a K g v → u =ᵐ[μ] v := by
  obtain ⟨G,hG⟩ := represent hp hg hK.upper
  have hne : (Range μ Ω p q K g).Nonempty :=
    ⟨G,⟨g,hg.measurable,Eventually.of_forall (fun _ _ => rfl),hG⟩⟩
  obtain ⟨F,⟨u,hu,he,hf⟩,hl,hm⟩ :=
    best hp hne stable (closed hΩ' hK.upper.meas hK.positive)
  have h₀ : Admissible μ Ω p a g u := ⟨whole_space ha hp.positive hΩ hD hΩ' hg hu he
    (seminorm hp hK hu hf),he⟩
  refine ⟨u,h₀,?_,?_⟩
  · intro v hv
    obtain ⟨V,hV⟩ := represent hp hv.1 hK.upper
    rw [cost_eq hp hK.upper hf,cost_eq hp hK.upper hV]
    exact hl V ⟨v,hv.1.measurable,hv.2,hV⟩
  intro v hv hmin
  obtain ⟨V,hV⟩ := represent hp hv.1 hK.upper
  have hle := hmin u h₀
  rw [cost_eq hp hK.upper hV,cost_eq hp hK.upper hf] at hle
  rw [hm V ⟨v,hv.1.measurable,hv.2,hV⟩ hle] at hV
  exact injective hΩ' hK.positive he hv.2 hf hV

#print axioms existence

end NonLocalLib.Application.E1Admissible
