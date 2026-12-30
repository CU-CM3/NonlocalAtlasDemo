module

public import NonLocalLib.Application.F5ReductionDeformation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, the radial and tangential energy factors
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

variable {a b M : ℝ}

variable {J H : Test n}

def upperUnit (p : Z) : Prop := 0 < p.2 ∧ shell p ≤ 1
def upperOld (s : ℝ) (E : Set X) (p : Z) :=
  if upperUnit p then weightDensity s E p.1 p.2 else 0
def upperNew (s k δ : ℝ) (E : Set X) (p : Z) :=
  if upperUnit p then p.2^(1-s) * sqZ (changedGrad s k δ E p) else 0

theorem upper_meas (n : ℕ) : MeasurableSet {p : Space n × ℝ | upperUnit p} :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le (shell_cont n).measurable measurable_const)

theorem upper_old (s : ℝ) (E : Set X) :
    Measurable (upperOld s E) ∧ ∀ p, 0 ≤ upperOld s E p := by
  refine ⟨Measurable.ite (upper_meas n) (density_meas E s) measurable_const,?_⟩
  intro p
  unfold upperOld
  split
  · rename_i h
    have hp := h.1
    unfold weightDensity gradientSize
    positivity
  exact le_rfl

theorem upper_new (hk : 0 < k) (hd : 0 < δ) (s : ℝ) (E : Set X) :
    Measurable (upperNew s k δ E) ∧ ∀ p, 0 ≤ upperNew s k δ E p := by
  have hg := (changed_meas hk hd s E).2
  refine ⟨Measurable.ite (upper_meas n) (measurable_snd.pow_const _ |>.mul
    ((hg.fst.norm.pow_const 2).add (hg.snd.pow_const 2))) measurable_const,?_⟩
  intro p
  unfold upperNew
  split
  · rename_i h
    have hp := h.1
    unfold sqZ
    positivity
  exact le_rfl

theorem upper_change [NeZero n] (hs : 0 < s) (hk : 0 < k) (hd : 0 < δ) (E : Set X) :
    changeAt s E ((deformed hs hk hd E).difference (lifted hs E)) =
      fun p => upperNew s k δ E p - upperOld s E p := by
  ext ⟨x,t⟩
  by_cases ht : 0 < t
  · rw [change_eq E _ s ht]
    simp only [Test.difference,deformed,lifted,sub_add_cancel,upperNew,upperOld,sqZ]
    split
    · rfl
    · rename_i h
      have hu : 1 ≤ shell (x,t) := le_of_not_ge (fun hx => h ⟨ht,hx⟩)
      rw [(unchanged hk hd s E hu).2]
      simp [fullGrad,weightDensity,gradientSize]
  simp [changeAt,upperNew,upperOld,upperUnit,ht]

#print axioms upper_meas
#print axioms upper_old
#print axioms upper_new
#print axioms upper_change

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

variable {a b M : ℝ}

variable {J H : Test n}

def along (k δ : ℝ) (v : X) (t : ℝ) :=
  t * stretch k δ (shell (rayChart (v,t)))

def alongD (k δ : ℝ) (v : X) (t : ℝ) :=
  speedR k δ (shell (rayChart (v,t)))

theorem ray_shell (v : X) (ht : 0 ≤ t) :
    shell (rayChart (v,t)) = t * shell (v,1) := by
  rw [← shell_scales _ ht]
  simp [rayChart,Prod.smul_mk]

theorem ray_height_pos (hk : 0 < k) (hd : 0 < δ) (v : X) (ht : 0 < t) :
    0 < along k δ v t ∧ 0 < alongD k δ v t :=
  ⟨mul_pos ht (stretch_pos hk hd (shell_nn _)),
    (stretch_pos hk hd (shell_nn _)).trans_le (shrink_sizes hk hd (shell_nn _)).2.2.1⟩

theorem along_formula (k δ : ℝ) (v : X) (ht : 0 < t) :
    along k δ v t = squeezeR k δ (t*shell (v,1))/shell (v,1) := by
  have hp := shell_pos (p:=(v,1)) zero_lt_one
  rw [along,ray_shell v ht.le,squeezeR]
  field_simp

theorem along_d (hk : 0 < k) (hd : 0 < δ) (v : X) (ht : 0 < t) :
    HasDerivAt (along k δ v) (alongD k δ v t) t := by
  have hp := shell_pos (p:=(v,1)) zero_lt_one
  have h₁ := ((squeeze_d hk hd (mul_pos ht hp)).comp t
    ((hasDerivAt_id' t).mul_const (shell (v,1)))).div_const (shell (v,1))
  refine HasDerivAt.congr_of_eventuallyEq ?_
    ((lt_mem_nhds ht).mono fun u hu => along_formula k δ v hu)
  rw [alongD,ray_shell v ht.le]
  simpa only [Function.comp_def,one_mul,mul_div_cancel_right₀ _ hp.ne'] using h₁

theorem along_mono (hk : 0 < k) (hd : 0 < δ) (v : X) :
    MonotoneOn (along k δ v) (Ioi 0) := by
  intro a ha b hb h
  have hp := shell_pos (p:=(v,1)) zero_lt_one
  rw [along_formula k δ v ha,along_formula k δ v hb]
  exact div_le_div_of_nonneg_right ((squeeze_strict hk hd).monotoneOn
    (mul_pos ha hp).le (mul_pos hb hp).le (mul_le_mul_of_nonneg_right h hp.le)) hp.le

theorem along_onto (hk : 0 < k) (hd : 0 < δ) (v : X) :
    along k δ v '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (ray_height_pos hk hd v hu).1
  intro ht
  have hp := shell_pos (p:=(v,1)) zero_lt_one
  have hu := mul_pos (show 0 < t from ht) hp
  have hm := div_pos (restore_pos hk hd hu) hp
  refine ⟨_,hm,?_⟩
  rw [along_formula k δ v hm,div_mul_cancel₀ _ hp.ne',restore_apply hk hd hu.le,
    mul_div_cancel_right₀ _ hp.ne']

#print axioms ray_shell
#print axioms ray_height_pos
#print axioms along_formula
#print axioms along_d
#print axioms along_mono
#print axioms along_onto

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

variable {a b M : ℝ}

variable {J H : Test n}

def costChart (U : Z → ℝ) (v : X) (t : ℝ) := t^n * U (rayChart (v,t))
def massOf (U : Z → ℝ) := ∫⁻ p, ENNReal.ofReal (U p) ∂πx

theorem mass_section {U : Z → ℝ} (hm : Measurable U) (hz : ∀ p, p.2 ≤ 0 → U p = 0) :
    massOf U = ∫⁻ v, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (U (v,t)) := by
  rw [massOf,lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro v
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro t
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht)]
  rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),hz (v,t) (not_lt.mp ht),
    ENNReal.ofReal_zero]

theorem chart_mass {U : Z → ℝ} (hm : Measurable U) (hz : ∀ p, p.2 ≤ 0 → U p = 0) :
    massOf U = ∫⁻ v, ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (costChart U v t) := by
  have h₁ : Measurable (Function.uncurry fun v : X => fun t : ℝ => ENNReal.ofReal (U (v,t))) :=
    hm.ennreal_ofReal
  have h₂ : Measurable (Function.uncurry fun v : X => fun t : ℝ =>
      ENNReal.ofReal (costChart U v t)) :=
    ((measurable_snd.pow_const n).mul (hm.comp (chart_meas n))).ennreal_ofReal
  rw [mass_section hm hz,lintegral_lintegral_swap h₁.aemeasurable,
    lintegral_lintegral_swap h₂.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := ht
  dsimp only
  rw [haar_subst vol hp,show Module.finrank ℝ X = n by simp [Space],
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun v => (ENNReal.ofReal_mul (pow_nonneg hp.le n)).symm

theorem move_mass {U V : Z → ℝ} (hu : Measurable U) (hp : ∀ p, 0 ≤ U p)
    (hv : Integrable V πx) (hq : ∀ p, 0 ≤ V p) (h : massOf U = massOf V) :
    Integrable U πx ∧ (∫ p, U p ∂πx) = ∫ p, V p ∂πx := by
  have hf := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hq)).mp hv.hasFiniteIntegral
  have hi : Integrable U πx :=
    ⟨hu.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr
      (lt_of_eq_of_lt h hf)⟩
  refine ⟨hi,?_⟩
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hp) (integral_nonneg hq)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    ofReal_integral_eq_lintegral_ofReal hv (ae_of_all _ hq)]
  exact h

#print axioms mass_section
#print axioms chart_mass
#print axioms move_mass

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

variable {a b M : ℝ}

variable {J H : Test n}

theorem shell_weight (v : X) (s t : ℝ) :
    shell (rayChart (v,t)) ^ (dimWeight n s) = scaledRadius s (v,t) := by
  rw [rayChart,scaledRadius,shell,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity),show 1/2 * dimWeight n s = dimWeight n s/2 by ring]

theorem shell_region [NeZero n] (hs' : s < 1) (v : X) (t : ℝ) :
    shell (rayChart (v,t)) ≤ 1 ↔ scaledRadius s (v,t) ≤ 1 := by
  rw [← shell_weight]
  have hk := weight_pos (n:=n) hs'
  exact ⟨fun h => Real.rpow_le_one (shell_nn _) h hk.le,fun h =>
    le_of_not_gt fun hu => (Real.one_lt_rpow hu hk).not_ge h⟩

theorem chart_old [NeZero n] (hs' : s < 1) (E : Set X) (v : X) (t : ℝ) :
    costChart (upperOld s E) v t = rayTotal s E (v,t) := by
  have he : upperUnit (rayChart (v,t)) ↔ insideUnit s (v,t) :=
    and_congr_right fun _ => shell_region hs' v t
  simp only [costChart,upperOld,he,rayTotal]
  split
  · rfl
  exact mul_zero _

theorem old_transfer [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : minimizes s E) :
    Integrable (upperOld s E) πx ∧ (∫ p, upperOld s E p ∂πx) =
      ∫ p, rayTotal s E p ∂πx := by
  apply move_mass (upper_old s E).1 (upper_old s E).2 (total_int hs hs' he hm) (total_pos E s)
  rw [chart_mass (upper_old s E).1 (fun p ht => by simp [upperOld,upperUnit,not_lt.mpr ht]),
    mass_section (total_meas E s) (fun p ht => by simp [rayTotal,insideUnit,not_lt.mpr ht])]
  apply lintegral_congr
  intro v
  apply setLIntegral_congr_fun measurableSet_Ioi
  exact fun t _ => congrArg ENNReal.ofReal (chart_old hs' E v t)

#print axioms shell_weight
#print axioms shell_region
#print axioms chart_old
#print axioms old_transfer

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

variable {a b M : ℝ}

variable {J H : Test n}

theorem moved_chart (k δ : ℝ) (v : X) (t : ℝ) :
    rayChart (v,along k δ v t) = forward k δ (rayChart (v,t)) := by
  simp only [along,rayChart,forward,Prod.smul_mk,smul_eq_mul,smul_smul]
  rw [mul_comm t]

theorem shell_forward (hk : 0 < k) (hd : 0 < δ) (p : Z) :
    shell (forward k δ p) = squeezeR k δ (shell p) := by
  rw [forward,shell_scales p (stretch_pos hk hd (shell_nn p)).le,squeezeR,mul_comm]

theorem forward_ball (hk : 0 < k) (hd : 0 < δ) (p : Z) :
    shell (forward k δ p) ≤ 1 ↔ shell p ≤ 1 := by
  rw [shell_forward hk hd]
  have h := (squeeze_outer hk (le_refl 1) δ).2.1
  refine ⟨fun hu => le_of_not_gt fun ht =>
    ((squeeze_strict hk hd) (show 1 ∈ Ici (0:ℝ) from zero_le_one) (shell_nn p) ht).not_ge
      (hu.trans_eq h.symm),?_⟩
  exact fun hu => ((squeeze_strict hk hd).monotoneOn (shell_nn p) (mem_Ici.mpr zero_le_one) hu).trans_eq h

theorem projection_forward (hk : 0 < k) (hd : 0 < δ) (p z : Z) :
    dotZ z (forward k δ p)^2 / shell (forward k δ p)^2 =
      dotZ z p ^ 2 / shell p ^ 2 := by
  have hl := stretch_pos hk hd (shell_nn p)
  have h : dotZ z (forward k δ p) = stretch k δ (shell p) * dotZ z p := by
    simp only [dotZ,forward,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right]
    ring
  rw [h,shell_forward hk hd,squeezeR,mul_comm (shell p),mul_pow,mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hl.ne')]

theorem grad_transport (hk : 0 < k) (hd : 0 < δ) (s : ℝ) (E : Set X) (p : Z) :
    sqZ (changedGrad s k δ E (forward k δ p)) =
      (stretch k δ (shell p))⁻¹ ^ 2 *
        (sqZ (fullGrad s E p) + (ratioR δ (shell p ^ k)^2-1) *
         (dotZ (fullGrad s E p) p ^ 2 / shell p ^ 2)) := by
  rw [changedGrad,forward_after hk hd,adj_sq,projection_forward hk hd,shell_forward hk hd,
    expandR,radialR,restore_after hk hd (shell_nn p)]

#print axioms moved_chart
#print axioms shell_forward
#print axioms forward_ball
#print axioms projection_forward
#print axioms grad_transport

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

variable {a b M : ℝ}

variable {J H : Test n}

theorem chart_projection [NeZero n] (hs : 0 < s) (he : MeasurableSet E)
    (v : X) (ht : 0 < t) :
    dotZ (fullGrad s E (rayChart (v,t))) (rayChart (v,t)) ^ 2 /
        shell (rayChart (v,t)) ^ 2 =
      deriv (ray s E v) t ^ 2 / (1+‖v‖^2) := by
  have h : dotZ (fullGrad s E (rayChart (v,t))) (rayChart (v,t)) =
      t * deriv (ray s E v) t := by
    rw [ray_grad hs he ht]
    simp only [dotZ,fullGrad,rayChart,real_inner_smul_right,real_inner_comm _ v]
    ring
  rw [h,shell_sq,mul_pow]
  simp only [rayChart,norm_smul_of_nonneg ht.le,mul_pow]
  rw [show t^2+t^2*‖v‖^2 = t^2*(1+‖v‖^2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]

theorem jacobi_stretch (hd : 0 < δ) (ht : 0 < t) (hr : 0 ≤ r) (n : ℕ)
    (hk : 0 < dimWeight n s) :
    let L := stretch (dimWeight n s) δ r
    speedR (dimWeight n s) δ r * ((t*L)^n * (t*L)^(1-s)) * (L⁻¹)^2 =
      angular δ (r^(dimWeight n s)) * (t^n * t^(1-s)) := by
  have hl := stretch_pos hk hd hr
  dsimp only
  rw [mul_pow,Real.mul_rpow ht.le hl.le,mul_mul_mul_comm (t^n),
    jacobi_power hl s n,stretch_pow hk hd hr,speedR]
  have h₀ := strain_pos hd (Real.rpow_nonneg hr (dimWeight n s))
  field_simp

theorem chart_algebra (hd : 0 < δ) (hq : 0 ≤ q) (c g p d : ℝ)
    (hp : q*d = c*p) :
    angular δ q*c * (g + (ratioR δ q^2-1)*p) = pulledCost δ q (c*g) d := by
  have h := angular_pos hd hq
  rw [pulledCost,hp,ratioR]
  field_simp
  ring

#print axioms chart_projection
#print axioms jacobi_stretch
#print axioms chart_algebra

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

variable {a b M : ℝ}

variable {J H : Test n}

theorem compression_finite [NeZero n] (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (hm : minimizes s E) (hd : 0 < δ) :
    Measurable (compressionCost s E δ) ∧ Integrable (compressionCost s E δ) πx ∧
    (∀ p, 0 ≤ compressionCost s E δ p) ∧ (∀ p, p.2 ≤ 0 → compressionCost s E δ p = 0) := by
  have h₀ := radius_meas n s
  have h₁ := normal_meas hs he
  have h₂ := total_meas E s
  have hp : Measurable (compressionCost s E δ) := by
    unfold compressionCost pulledCost angular strain change
    fun_prop
  have h (p : Z) := radial_drop hd (show 0 ≤ scaledRadius s p by unfold scaledRadius; positivity)
    (normal_control hs he p) (normal_pos s E p)
  refine ⟨hp,?_,fun p => (h p).1,?_⟩
  · exact ((total_int hs hs' he hm).const_mul (1+δ)).mono_nonneg hp.aestronglyMeasurable
      (ae_of_all _ fun p => (h p).1)
      (ae_of_all _ fun p => (le_add_of_nonneg_right (mul_nonneg
        (by positivity : 0 ≤ δ/32) (h p).2.1)).trans (h p).2.2)
  intro p ht
  simp [compressionCost,pulledCost,rayTotal,rayNormal,insideUnit,not_lt.mpr ht]

theorem integrate_along (hk : 0 < k) (hd : 0 < δ) (v : X) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioi (0:ℝ), g t) =
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (alongD k δ v t) * g (along k δ v t) := by
  have h := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (fun t ht => (along_d hk hd v ht).hasDerivWithinAt) (along_mono hk hd v) g
  rw [along_onto hk hd v] at h
  exact h

#print axioms compression_finite
#print axioms integrate_along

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

variable {a b M : ℝ}

variable {J H : Test n}

theorem chart_value [NeZero n] (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (hd : 0 < δ) (v : X) (ht : 0 < t) :
    let k := dimWeight n s
    alongD k δ v t * costChart (upperNew s k δ E) v (along k δ v t) =
      compressionCost s E δ (v,t) := by
  dsimp only
  let k := dimWeight n s
  have hk : 0 < k := weight_pos hs'
  have hm := (ray_height_pos hk hd v ht).1
  have h : upperUnit (rayChart (v,along k δ v t)) ↔ insideUnit s (v,t) := by
    rw [upperUnit,insideUnit]
    have heq : shell (rayChart (v,along k δ v t)) ≤ 1 ↔ scaledRadius s (v,t) ≤ 1 := by
      rw [moved_chart,forward_ball hk hd,shell_region hs']
    exact ⟨fun h₀ => ⟨ht,heq.mp h₀.2⟩,fun h₀ => ⟨hm,heq.mpr h₀.2⟩⟩
  rw [costChart,upperNew,compressionCost,rayTotal,rayNormal]
  by_cases hb : insideUnit s (v,t)
  · rw [ite_eq_left (h.mpr hb),ite_eq_left hb,ite_eq_left hb]
    change alongD k δ v t * ((along k δ v t)^n * ((along k δ v t)^(1-s) *
      sqZ (changedGrad s k δ E (rayChart (v,along k δ v t))))) =
      pulledCost δ (scaledRadius s (v,t)) (t^n * weightDensity s E (t • v) t)
        (normalPart s E (v,t))
    rw [moved_chart,grad_transport hk hd,chart_projection hs he v ht,
      shell_weight,alongD,along,← mul_assoc _ _ ((stretch _ _ _)⁻¹ ^ 2 * _),
      ← mul_assoc _ _ ((stretch _ _ _)⁻¹ ^ 2 * _),← mul_assoc,jacobi_stretch hd ht
        (shell_nn _) n hk,shell_weight,weightDensity,← mul_assoc (t^n)]
    exact chart_algebra hd (by unfold scaledRadius; positivity) _ _ _ _
      (normal_cost ht v s E)
  rw [ite_eq_right (mt h.mp hb),ite_eq_right hb,ite_eq_right hb]
  simp [pulledCost]

#print axioms chart_value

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

variable {a b M : ℝ}

variable {J H : Test n}

theorem new_transfer [NeZero n] (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (hm : minimizes s E) (hd : 0 < δ) :
    let U := upperNew s (dimWeight n s) δ E
    Integrable U πx ∧ (∫ p, U p ∂πx) = ∫ p, compressionCost s E δ p ∂πx := by
  have hk := weight_pos (n:=n) hs'
  obtain ⟨hm₁,hi,hp,hz⟩ := compression_finite hs hs' he hm hd
  obtain ⟨hu,hq⟩ := upper_new hk hd s E
  apply move_mass hu hq hi hp
  rw [chart_mass hu (fun p ht => by simp [upperNew,upperUnit,not_lt.mpr ht]),
    mass_section hm₁ hz]
  apply lintegral_congr
  intro v
  rw [integrate_along hk hd v]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (ENNReal.ofReal_mul (ray_height_pos hk hd v ht).2.le).symm.trans
    (congrArg ENNReal.ofReal (chart_value hs hs' he hd v ht))

theorem compression_from_boundary [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : minimizes s E) : compressible s E := by
  intro δ hd
  have hk := weight_pos (n:=n) hs'
  obtain ⟨hi,h₁⟩ := old_transfer hs hs' he hm
  obtain ⟨hj,h₂⟩ := new_transfer hs hs' he hm hd
  have hc := upper_change hs hk hd E
  have h : Integrable (changeAt s E ((deformed hs hk hd E).difference (lifted hs E))) πx := by
    rw [hc]
    exact hj.sub hi
  have ht := controlled_change hs hs' hk hd he hm h
  rw [hc,integral_sub hj hi,h₁,h₂] at ht
  exact sub_nonneg.mp ht

#print axioms new_transfer
#print axioms compression_from_boundary

end NonLocalLib.Application.F5.Reduction
