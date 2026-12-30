module

public import NonLocalLib.Application.F5ReductionLocalEnergy
public import NonLocalLib.Application.F5ReductionTangents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, local integrability and the radial variation criterion
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

def energyFactor (n : ℕ) (s : ℝ) :=
  ENNReal.ofReal (prefactor n s) * columnCost n s

def weightDensity (s : ℝ) (E : Set X) (x : X) (t : ℝ) :=
  t^(1-s) * gradientSize s E x t

theorem outer_meas (he : MeasurableSet E) (x : X) : MeasurableSet (opposite E x) := by
  unfold opposite
  split
  · exact he.compl
  exact he

theorem column_energy [NeZero n] (hs : 0 < s) (he : MeasurableSet E) (x : X) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (weightDensity s E x t)) ≤
      energyFactor n s * ∫⁻ y in opposite E x, ENNReal.ofReal (‖y-x‖^(-(n:ℝ)-s)) := by
  have hp : 0 ≤ prefactor n s := by
    have h : 0 < liftMass n (s/2) := liftWeight_mass (half_pos hs)
    unfold prefactor
    positivity
  let C (t : ℝ) (y : X) := ENNReal.ofReal (heightCost n s ‖y-x‖ t)
  calc
    _ ≤ ENNReal.ofReal (prefactor n s) *
        ∫⁻ t in Ioi (0:ℝ), ∫⁻ y in opposite E x, C t y := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      apply (ENNReal.ofReal_le_ofReal (weighted_gradient hs ht' he x)).trans
      rw [ENNReal.ofReal_mul hp]
      apply mul_le_mul_right
      by_cases hi : Integrable (fun y => heightCost n s ‖y-x‖ t) ((vol).restrict (opposite E x))
      · exact (ofReal_integral_eq_lintegral_ofReal hi
          (ae_of_all _ fun y => by simp only [Pi.zero_apply,heightCost]; positivity)).le
      rw [integral_undef hi,ENNReal.ofReal_zero]
      exact bot_le
    _ = _ := by
      have hc : Measurable (Function.uncurry C) := by
        unfold C Function.uncurry heightCost
        fun_prop
      rw [lintegral_lintegral_swap hc.aemeasurable,energyFactor,mul_assoc,
        ← lintegral_const_mul' _ _ (column_finite n hs).ne]
      apply congrArg (_ * ·)
      apply setLIntegral_congr_fun (outer_meas he x)
      intro y hy
      have hn : y ≠ x := by
        rintro rfl
        by_cases hh : y ∈ E <;> simp [opposite,hh] at hy
      exact (integrate_column n s (norm_sub_pos_iff.mpr hn)).trans (mul_comm _ _)

#print axioms outer_meas
#print axioms column_energy

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem opposite_le_field (he : MeasurableSet E) (hx : x ∈ B) (s : ℝ) :
    (∫⁻ y in opposite E x, ENNReal.ofReal (‖y-x‖^(-(n:ℝ)-s))) ≤ field s B E x := by
  rw [← lintegral_indicator (outer_meas he x),field]
  by_cases hi : x ∈ E
  · apply le_add_right
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ E <;> simp [opposite,hi,hy,pairs,hx,norm_sub_rev y x]
  apply le_add_left
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ E <;> simp [opposite,hi,hy,pairs,hx]

theorem local_energy [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : minimizes s E) (hb : MeasurableSet B)
    (hb' : Bornology.IsBounded B) :
    (∫⁻ x in B, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (weightDensity s E x t)) < ∞ := by
  have hfin := finite hs hs' he hm hb'
  have hf : energyFactor n s < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (column_finite n hs)
  have h : (∫⁻ x, energyFactor n s * field s B E x ∂vol) < ∞ := by
    rw [lintegral_const_mul' _ _ hf.ne,(pair_field s hb he).2]
    exact ENNReal.mul_lt_top hf (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hfin,hfin⟩))
  refine lt_of_le_of_lt (le_trans (setLIntegral_mono' hb ?_) (setLIntegral_le_lintegral B _)) h
  intro x hx
  exact (column_energy hs he x).trans (mul_le_mul_right (opposite_le_field he hx s) _)

#print axioms opposite_le_field
#print axioms local_energy

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem grad_meas (E : Set X) (s : ℝ) :
    Measurable (fun p : Z => gradX s E p.1 p.2) ∧
    Measurable (fun p : Z => gradT s E p.1 p.2) := by
  constructor
  · have h : Measurable (fun p : Z × X => horizontalK s p.1.1 p.1.2 p.2) := by
      unfold horizontalK poissonAt
      fun_prop
    exact (StronglyMeasurable.integral_prod_right' (ν:=(vol).restrict E)
      h.stronglyMeasurable).measurable
  have h : Measurable (fun p : Z × X => verticalK s p.1.1 p.1.2 p.2) := by
    unfold verticalK poissonAt rayFactor
    simp only [inner_zero_right]
    fun_prop
  exact (StronglyMeasurable.integral_prod_right' (ν:=(vol).restrict E)
      h.stronglyMeasurable).measurable

theorem density_meas (E : Set X) (s : ℝ) :
    Measurable (Function.uncurry (weightDensity s E)) := by
  obtain ⟨h₁,h₂⟩ := grad_meas E s
  exact (measurable_snd.pow_const _).mul ((h₁.norm.pow_const 2).add (h₂.pow_const 2))

theorem radius_meas (n : ℕ) (s : ℝ) : Measurable (scaledRadius (n:=n) s) := by
  unfold scaledRadius
  fun_prop

#print axioms grad_meas
#print axioms density_meas
#print axioms radius_meas

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

def insideUnit (s : ℝ) (p : Z) : Prop := 0 < p.2 ∧ scaledRadius s p ≤ 1

def rayChart (p : Z) : Z := (p.2 • p.1,p.2)

def rayTotal (s : ℝ) (E : Set X) (p : Z) :=
  if insideUnit s p then p.2^n * weightDensity s E (p.2 • p.1) p.2 else 0

def rayNormal (s : ℝ) (E : Set X) (p : Z) :=
  if insideUnit s p then normalPart s E p else 0

theorem inside_meas (n : ℕ) (s : ℝ) : MeasurableSet {p : Space n × ℝ | insideUnit s p} :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le (radius_meas n s) measurable_const)

theorem chart_meas (n : ℕ) : Measurable (rayChart (n:=n)) := by
  unfold rayChart
  fun_prop

theorem total_meas (E : Set X) (s : ℝ) : Measurable (rayTotal s E) :=
  Measurable.ite (inside_meas n s)
    ((measurable_snd.pow_const n).mul ((density_meas E s).comp (chart_meas n))) measurable_const

theorem total_pos (E : Set X) (s : ℝ) (p : Z) : 0 ≤ rayTotal s E p := by
  rw [rayTotal]
  split
  · rename_i h
    have ht := h.1
    unfold weightDensity gradientSize
    positivity
  exact le_rfl

theorem inside_base [NeZero n] (hs' : s < 1) {p : Z} (h : insideUnit s p) :
    p.2 • p.1 ∈ ball (0:X) 2 := by
  have hk := weight_pos (n:=n) hs'
  have h₁ : p.2^2 + ‖p.2 • p.1‖^2 ≤ 1 := by
    by_contra! hb
    exact (not_lt.mpr h.2) (Real.one_lt_rpow hb (half_pos hk))
  rw [mem_ball,dist_zero_right]
  nlinarith [sq_nonneg p.2]

#print axioms inside_meas
#print axioms chart_meas
#print axioms total_meas
#print axioms total_pos
#print axioms inside_base

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem section_bound [NeZero n] (hs' : s < 1) (E : Set X) (ht : 0 < t) :
    (∫⁻ v, ENNReal.ofReal (rayTotal s E (v,t))) ≤
      ∫⁻ x in ball (0:X) 2, ENNReal.ofReal (weightDensity s E x t) := by
  rw [← lintegral_indicator measurableSet_ball,haar_subst vol ht
      ((ball (0:X) 2).indicator (fun x => ENNReal.ofReal (weightDensity s E x t))),
    show Module.finrank ℝ X = n by simp [Space],
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  change ENNReal.ofReal (rayTotal s E (v,t)) ≤ _
  dsimp only
  by_cases h : insideUnit s (v,t)
  · rw [indicator_of_mem (inside_base hs' h),rayTotal,ite_eq_left h]
    exact le_of_eq (ENNReal.ofReal_mul (by exact pow_nonneg ht.le n))
  rw [rayTotal,ite_eq_right h,ENNReal.ofReal_zero]
  exact bot_le

theorem total_int [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : minimizes s E) : Integrable (rayTotal s E) πx := by
  refine ⟨(total_meas E s).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (total_pos E s)),
    lintegral_prod_symm _ (total_meas E s).ennreal_ofReal.aemeasurable]
  have h := local_energy (B:=ball (0:X) 2) hs hs' he hm measurableSet_ball isBounded_ball
  have hm' : Measurable (Function.uncurry fun x : X => fun t : ℝ =>
      ENNReal.ofReal (weightDensity s E x t)) := (density_meas E s).ennreal_ofReal
  rw [lintegral_lintegral_swap hm'.aemeasurable,← lintegral_indicator measurableSet_Ioi] at h
  refine lt_of_le_of_lt (lintegral_mono ?_) h
  intro t
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht)]
    exact section_bound hs' E ht
  simp [rayTotal,insideUnit,ht]

#print axioms section_bound
#print axioms total_int

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem ray_radius (ht : 0 < t) (v : X) (s : ℝ) :
    scaledRadius s (v,t) = t^(dimWeight n s)*(1+‖v‖^2)^(dimWeight n s/2) := by
  simp only [scaledRadius,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow]
  rw [show t^2 + t^2 * ‖v‖^2 = t^2 * (1+‖v‖^2) by ring,Real.mul_rpow (by positivity)
    (by positivity),← Real.rpow_natCast t 2,← Real.rpow_mul ht.le]
  push_cast
  rw [show 2*(dimWeight n s/2) = dimWeight n s by ring]

theorem jacobi_power (ht : 0 < t) (s : ℝ) (n : ℕ) :
    t^n * t^(1-s) = t^(dimWeight n s) * t := by
  rw [← Real.rpow_natCast t n,← Real.rpow_add ht,← Real.rpow_add_one ht.ne']
  unfold dimWeight
  ring_nf

theorem normal_cost (ht : 0 < t) (v : X) (s : ℝ) (E : Set X) :
    scaledRadius s (v,t) * normalPart s E (v,t) =
      (t^n * t^(1-s)) * (deriv (ray s E v) t ^ 2 / (1+‖v‖^2)) := by
  rw [ray_radius ht,normalPart,ite_eq_left ht,jacobi_power ht]
  simp only [radialUnit]
  have ha : 0 < (1+‖v‖^2)^(dimWeight n s/2) := by positivity
  field_simp

theorem direction_sq (v z : X) (g : ℝ) :
    (⟪v,z⟫ + g)^2 / (1+‖v‖^2) ≤ ‖z‖^2+g^2 := by
  rw [div_le_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le ⟪v,z⟫ g).trans
    (add_le_add_left (abs_real_inner_le_norm v z) |g|)) 2
  rw [sq_abs] at h
  refine h.trans ?_
  nlinarith [sq_nonneg (‖v‖ * |g| - ‖z‖),sq_abs g,
    congrArg (fun r : ℝ => ‖v‖^2*r) (sq_abs g)]

#print axioms ray_radius
#print axioms jacobi_power
#print axioms normal_cost
#print axioms direction_sq

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem normal_meas [NeZero n] (hs : 0 < s) (he : MeasurableSet E) :
    Measurable (rayNormal s E) := by
  obtain ⟨h₁,h₂⟩ := grad_meas E s
  let T (p : Z) := p.2 * (⟪p.1, gradX s E (p.2 • p.1) p.2⟫ +
    gradT s E (p.2 • p.1) p.2)^2 / radialUnit s p.1
  have ht : Measurable T := by
    have hu : Measurable (fun p : Z => radialUnit s p.1) := by
      unfold radialUnit
      fun_prop
    exact (measurable_snd.mul ((((continuous_fst.inner (𝕜:=ℝ) continuous_snd).measurable.comp
      (measurable_fst.prodMk (h₁.comp (chart_meas n)))).add
      (h₂.comp (chart_meas n))).pow_const 2)).div hu
  have h : rayNormal s E = fun p => if insideUnit s p then T p else 0 := by
    ext p
    unfold rayNormal T
    split
    · rename_i hp
      rw [normalPart,ite_eq_left hp.1,ray_grad hs he hp.1]
    rfl
  rw [h]
  exact Measurable.ite (inside_meas n s) ht measurable_const

theorem normal_pos (s : ℝ) (E : Set X) (p : Z) : 0 ≤ rayNormal s E p := by
  unfold rayNormal
  split
  · rename_i h
    have ht := h.1
    rw [normalPart,ite_eq_left ht]
    unfold radialUnit
    positivity
  exact le_rfl

theorem normal_control [NeZero n] (hs : 0 < s) (he : MeasurableSet E) (p : Z) :
    scaledRadius s p * rayNormal s E p ≤ rayTotal s E p := by
  rcases p with ⟨v,t⟩
  unfold rayNormal rayTotal
  split
  · rename_i hp
    have ht : 0 < t := hp.1
    rw [normal_cost ht,ray_grad hs he ht,weightDensity,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (direction_sq _ _ _) (by positivity)
  rw [mul_zero]

#print axioms normal_meas
#print axioms normal_pos
#print axioms normal_control

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

/-- A scalar inequality for the actual Poisson extension of the trace.
This comparison is distinct from minimality of the boundary perimeter. -/
def compressionCost (s : ℝ) (E : Set X) (δ : ℝ) (p : Z) :=
  pulledCost δ (scaledRadius s p) (rayTotal s E p) (rayNormal s E p)

def compressible (s : ℝ) (E : Set X) : Prop :=
  ∀ δ > (0:ℝ), (∫ p, rayTotal s E p ∂πx) ≤ ∫ p, compressionCost s E δ p ∂πx

theorem compression_estimate [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : minimizes s E) (hc : compressible s E) :
    rayEnergy s E := by
  have h : Comparisons πx (scaledRadius s) (rayTotal s E) (rayNormal s E) :=
    ⟨radius_meas n s,total_meas E s,normal_meas hs he,
      fun p => by unfold scaledRadius; positivity,normal_pos s E,
      normal_control hs he,total_int hs hs' he hm,hc⟩
  filter_upwards [h.normal_int.prod_right_ae] with w hw
  obtain ⟨R,hR,h₁⟩ := radius_small hs' w
  have hp : 0 < radialUnit s w := by unfold radialUnit; positivity
  refine ⟨R,hR,(hw.mul_const (radialUnit s w)).integrableOn.congr_fun ?_ measurableSet_Ioc⟩
  intro t ht
  have ht' : insideUnit s (w,t) := ⟨ht.1,(h₁ t ht).2.trans (by norm_num)⟩
  dsimp only
  rw [ite_eq_left (h₁ t ht),rayNormal,ite_eq_left ht',normalPart,
    ite_eq_left ht.1,div_mul_cancel₀ _ hp.ne']

#print axioms compression_estimate

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

open NonLocalLib.Application.F5Vertical NonLocalLib.Application.F5Marginal
open NonLocalLib.Application.F5Cylinder
local notation "Y" => Space (n+1)
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)
local notation "yv" => (volume : Measure (Space (n+1)))
local notation "port" => Measure.prod pvol (Measure.prod (volume : Measure ℝ) volume)
variable {p q : Space n × ℝ} {H : Set (Space n × ℝ)}
    {C U : Set (Space (n+1))} {w : Space (n+1)}

/-- The residual comparison is imposed only on the given cone translated
to its unit contact point. Nothing is assumed of the blow-up or of its base. -/
theorem reduction_of_comparison [NeZero n] (hs : 0 < s) (hs' : s < 1) (hc : MeasurableSet C)
    (hm : minimizes s C) (hh : cone C) (hw : ‖w‖ = 1) (hv : w ∈ edge C)
    (ht : Tendsto seq atTop atTop) (hp : compressible s (recenter w C)) :
    ∃ (φ : ℕ → ℕ) (e : Frame n) (A : Set X) (U : Set Y),
      StrictMono φ ∧ ReductionAt s e C w (seq ∘ φ) A U ∧ cone A := by
  obtain ⟨φ,hφ,U,hu,hl,hz⟩ := axial_subseq hs hs' hc hm hh hv ht
  obtain ⟨e,he⟩ := frame_exists hw
  have hcol := e.column_at he hu
  have hφ' := ht.comp hφ.tendsto_atTop
  have hsng := e.singular_down he hu hφ' hl
  have h₁ := recenter_meas w hc
  have h₂ := min_move hs hs' hc hm w
  have h₃ := cone_from_energy hu hs hs' h₁ (ray_smooth hs h₁)
    (compression_estimate hs hs' h₁ h₂ hp) hφ' hz
  exact ⟨φ,e,e.sectionAt U,U,hφ,
    ⟨he,hcol,hl,hu,e.section_open hu.region,e.minimum he hs hs' hu,
      e.contact he hu,hsng,e.cone_up hcol,e.cone_down⟩,e.cone_down h₃⟩

#print axioms reduction_of_comparison

end NonLocalLib.Application.F5.Reduction
