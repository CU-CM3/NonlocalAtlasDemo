module

public import NonLocalLib.Application.C13RoundTwo
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace NonLocalLib.Application.C13.Variation

variable {n : ℕ} {α p s : ℝ}

local notation "E" => Space n

/-- Matrices with the Frobenius inner product. -/
abbrev MatrixSpace (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)
local notation "M" => MatrixSpace n


/-- The pointwise gradient data, in the order of (59). -/
structure Density (n : ℕ) where
  W : Space n → Space n × MatrixSpace n → ℝ
  Wu : Space n → Space n × MatrixSpace n → Space n
  WF : Space n → Space n × MatrixSpace n → MatrixSpace n

/-- The Carathéodory and growth hypotheses of Theorem 6.2. Only
differentiability of the sections, implied by C¹, is needed. -/
structure Regular (W : Density n) (p α c : ℝ) (a : E → ℝ) : Prop where
  sections : ∀ z, Measurable (fun x => W.W x z)
  deriv : ∀ᵐ x ∂volume, ∀ z, HasFDerivAt (W.W x)
    ((innerSL ℝ (W.Wu x z)).coprod (innerSL ℝ (W.WF x z))) z
  growth : ∀ᵐ x ∂volume, ∀ z, ‖W.W x z‖ + ‖W.Wu x z‖ + ‖W.WF x z‖ ≤
    a x + c * (‖z.1‖ ^ α + ‖z.2‖ ^ p)
  positive : 0 < c
  integrable : Integrable a

variable {W : Density n} {c : ℝ} {a : Space n → ℝ}

theorem graph (h : Regular W p α c a) {z : E → E × M}
    (hz : AEMeasurable z volume) :
    AEStronglyMeasurable (fun x => W.W x (z x)) volume := by
  classical
  have hc : ∀ᵐ x ∂volume, Continuous (W.W x) := by
    filter_upwards [h.deriv] with x hx
    exact continuous_iff_continuousAt.mpr (fun y => (hx y).continuousAt)
  rw [ae_iff] at hc
  obtain ⟨N,sub,b,zero⟩ := exists_measurable_superset_of_null hc
  let v := fun y x => if x ∈ N then 0 else W.W x y
  have hm : Measurable (Function.uncurry v) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      by_cases hx : x ∈ N
      · simp only [v,hx,ite_true]; exact continuous_const
      simp only [v,hx,ite_false]
      exact Classical.byContradiction (fun d => hx (sub d))
    intro y
    exact Measurable.ite b measurable_const (h.sections y)
  apply (hm.comp_aemeasurable (hz.prodMk aemeasurable_id)).aestronglyMeasurable.congr
  filter_upwards [ae_iff.mpr (show volume {x | ¬x ∉ N} = 0 by simpa using zero)] with x hx
  exact ite_eq_right hx

theorem power_int {X : Type*} [NormedAddCommGroup X] {f : E → X}
    (hp : 0 < p) (h : MemLp f (ENNReal.ofReal p) volume) :
    Integrable (fun x => ‖f x‖ ^ p) := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    h.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top

theorem power_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x y : X)
    (hp : 0 < p) {t : ℝ} (ht : |t| ≤ 1) :
    ‖x + t • y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by
  have b : ‖x + t • y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,two_mul]
    exact add_le_add (le_max_left _ _)
      ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (le_max_right _ _))
  apply (Real.rpow_le_rpow (norm_nonneg _) b hp.le).trans
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖x‖ ‖y‖ with e|e
  · rw [max_eq_right e]; exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left e]; exact le_add_of_nonneg_right (by positivity)

variable {U V : Space n → Space n} {A B : Space n → MatrixSpace n}

def path (U V : E → E) (A B : E → M) (t : ℝ) (x : E) :=
  (U x + t • V x,A x + t • B x)

def slopeValue (W : Density n) (U V : E → E) (A B : E → M) (x : E) :=
  ⟪W.WF x (U x,A x),B x⟫ + ⟪W.Wu x (U x,A x),V x⟫

theorem path_diff (h : Regular W p α c a) (U V : E → E) (A B : E → M) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, HasDerivAt (fun t => W.W x (path U V A B t x))
      (slopeValue W (U+t • V) V (A+t • B) B x) t := by
  filter_upwards [h.deriv] with x hx
  intro t
  have hu : HasDerivAt (fun r : ℝ => U x + r • V x) (V x) t := by
    simpa using ((hasDerivAt_id' t).smul_const (V x)).const_add (U x)
  have ha : HasDerivAt (fun r : ℝ => A x + r • B x) (B x) t := by
    simpa using ((hasDerivAt_id' t).smul_const (B x)).const_add (A x)
  unfold slopeValue
  rw [add_comm]
  have he : HasDerivAt (fun t => path U V A B t x) (V x,B x) t := hu.prodMk ha
  exact (hx _).comp_hasDerivAt t he

theorem dominated (h : Regular W p α c a) (hp : 0 < p) (hq : 0 < α)
    (u : MemLp U (ENNReal.ofReal α) volume) (v : MemLp V (ENNReal.ofReal α) volume)
    (r : MemLp A (ENNReal.ofReal p) volume) (b : MemLp B (ENNReal.ofReal p) volume)
    {K : ℝ} (kv : ∀ x, ‖V x‖ ≤ K) (kb : ∀ x, ‖B x‖ ≤ K) :
    ∃ m : E → ℝ, Integrable m ∧ ∀ᵐ x ∂volume, ∀ t : ℝ, |t| ≤ 1 →
      ‖W.W x (path U V A B t x)‖ + ‖slopeValue W (U+t • V) V (A+t • B) B x‖ ≤ m x := by
  let m := fun x => a x + c * (2^α * (‖U x‖^α + ‖V x‖^α) +
    2^p * (‖A x‖^p + ‖B x‖^p))
  have im : Integrable m := h.integrable.add
    ((((power_int hq u).add (power_int hq v)).const_mul _).add
      (((power_int hp r).add (power_int hp b)).const_mul _)|>.const_mul c)
  have kp := (norm_nonneg _).trans (kv 0)
  refine ⟨fun x => (1+K) * m x,im.const_mul _,?_⟩
  filter_upwards [h.growth] with x hx
  intro t ht
  let z := path U V A B t x
  have g : ‖W.W x z‖ + ‖W.Wu x z‖ + ‖W.WF x z‖ ≤ m x :=
    (hx z).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (power_add _ _ hq ht) (power_add _ _ hp ht)) h.positive.le))
  have r₁ : ‖⟪W.Wu x z,V x⟫‖ ≤ ‖W.Wu x z‖ * K :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (kv x) (norm_nonneg _))
  have r₂ : ‖⟪W.WF x z,B x⟫‖ ≤ ‖W.WF x z‖ * K :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (kb x) (norm_nonneg _))
  change ‖W.W x z‖ + ‖⟪W.WF x z,B x⟫ + ⟪W.Wu x z,V x⟫‖ ≤ _
  apply (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add r₂ r₁))).trans
  nlinarith only [g,mul_le_mul_of_nonneg_left g kp,norm_nonneg (W.Wu x z),norm_nonneg (W.WF x z),
    mul_nonneg kp (norm_nonneg (W.W x z))]

/-- Equation (59) along an admissible variation. Measurability is
derived from the sections of W, including that of the derivative
via difference quotients. Both (60) and (61) follow from growth. -/
theorem first_variation (h : Regular W p α c a) (hp : 0 < p) (hq : 0 < α)
    (u : MemLp U (ENNReal.ofReal α) volume) (v : MemLp V (ENNReal.ofReal α) volume)
    (r : MemLp A (ENNReal.ofReal p) volume) (b : MemLp B (ENNReal.ofReal p) volume)
    {K : ℝ} (kv : ∀ x, ‖V x‖ ≤ K) (kb : ∀ x, ‖B x‖ ≤ K)
    (minimum : ∀ t : ℝ, (∫ x, W.W x (U x,A x)) ≤ ∫ x, W.W x (path U V A B t x)) :
    Integrable (slopeValue W U V A B) ∧ (∫ x, slopeValue W U V A B x) = 0 := by
  let F := fun t x => W.W x (path U V A B t x)
  let D := fun t : ℝ => slopeValue W (U+t • V) V (A+t • B) B
  obtain ⟨m,i,g⟩ := dominated h hp hq u v r b kv kb
  have meas (t) : AEStronglyMeasurable (F t) volume := graph h
    ((u.add (v.const_smul t)).aestronglyMeasurable.aemeasurable.prodMk (r.add (b.const_smul t)).aestronglyMeasurable.aemeasurable)
  have hi : Integrable (F 0) := by
    apply i.mono' (meas 0)
    filter_upwards [g] with x hx
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hx 0 (by norm_num))
  have hb : ∀ᵐ x ∂volume, ∀ t ∈ Ioo (-1:ℝ) 1, ‖D t x‖ ≤ m x := by
    filter_upwards [g] with x hx
    exact fun t ht => (le_add_of_nonneg_left (norm_nonneg _)).trans (hx t (abs_lt.mpr ht).le)
  have hd : ∀ᵐ x ∂volume, ∀ t : ℝ, HasDerivAt (fun t => F t x) (D t x) t :=
    path_diff h U V A B
  have dm : AEStronglyMeasurable (D 0) volume := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
      (f:=fun t x => t⁻¹ • (F (0+t) x - F 0 x))
      (fun t => ((meas (0+t)).sub (meas 0)).const_smul t⁻¹)
    filter_upwards [hd] with x hx
    exact hasDerivAt_iff_tendsto_slope_zero.mp (hx 0)
  obtain ⟨j,d⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall meas) hi dm hb i (hd.mono fun _ hx t _ => hx t)
  have k : IsLocalMin (fun t => ∫ x, F t x) 0 := by
    apply Eventually.of_forall
    intro t
    simpa only [F,path,zero_smul,add_zero] using minimum t
  simpa only [D,zero_smul,add_zero] using And.intro j (k.hasDerivAt_eq_zero d)

#print axioms first_variation

end NonLocalLib.Application.C13.Variation
