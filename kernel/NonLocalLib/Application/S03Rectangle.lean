module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# S03 · Two-dimensional strip, an interior comparison rectangle

Tian and Du, Theorem 1.1, heterogeneous horizon δ(t)=t. Work
with continuous L²(ℝ)-valued slices of the strip. At height t,
sample one intermediate slice s with t/2 < s ≤ 3t/4 and horizontal
offset 0 < z ≤ t/4. The same positive-area rectangle compares
heights t and t/2, and also horizontal translates at height t.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S03.Strip
open MeasureTheory Set Filter Topology
abbrev X := Lp ℝ 2 (volume : Measure ℝ)
abbrev Plane := ℝ × ℝ
abbrev StripField := ℝ → X

def slide (h : ℝ) : C(ℝ, ℝ) := ⟨fun x => x + h, by fun_prop⟩

theorem preserving (h : ℝ) : MeasurePreserving (slide h) volume volume :=
  measurePreserving_add_right volume h

def shift (h : ℝ) : X →ₗᵢ[ℝ] X := Lp.compMeasurePreservingₗᵢ ℝ (slide h) (preserving h)

lemma shift_rep (h : ℝ) (u : X) : ⇑(shift h u) =ᵐ[volume] fun x => u (x+h) :=
  Lp.coeFn_compMeasurePreserving u (preserving h)

lemma shift_diff (f : X) (h b : ℝ) : shift h (shift (b-h) f) = shift b f := by
  apply Lp.ext
  have q := (preserving h).quasiMeasurePreserving.ae (shift_rep (b-h) f)
  filter_upwards [shift_rep h (shift (b-h) f),shift_rep b f,q] with x e₁ e₂ e
  rw [e₁,e₂]
  change (shift (b-h) f) (x+h) = f (x+h+(b-h)) at e
  rw [e,show x+h+(b-h)=x+b by ring]

lemma continuous_shift (u : X) : Continuous (fun s => shift s u) := by
  have f : Continuous slide := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ℝ × ℝ => z.2 + z.1)
    fun_prop
  exact (continuous_const (y := u)).compMeasurePreservingLp f preserving (by simp)

def inside (r t : ℝ) (p : Plane) : Prop :=
  p.1 ∈ Ioc 0 r ∧ (p.1 - t)^2 + p.2^2 ≤ t^2

open Classical in
def jump (u : StripField) (r t : ℝ) (p : Plane) : ℝ :=
  if inside r t p then ‖u t - shift p.2 (u p.1)‖^2 else 0

def row (u : StripField) (r t : ℝ) := ∫ p, jump u r t p
def energy (u : StripField) (r t : ℝ) := row u r t / t^4
def box (t : ℝ) := Ioc (t/2) (3*t/4) ×ˢ Ioc 0 (t/4)

variable {u : StripField} {r t : ℝ}

lemma jump_pos (u : StripField) (r t : ℝ) (p : Plane) : 0 ≤ jump u r t p := by
  unfold jump
  split_ifs <;> positivity

lemma energy_pos (u : StripField) (r t : ℝ) : 0 ≤ energy u r t :=
  div_nonneg (integral_nonneg (jump_pos u r t)) (by positivity)

lemma regions (ht : t ∈ Ioc 0 r) (p : Plane) (hp : p ∈ box t) :
    inside r t p ∧ inside r (t/2) p ∧ inside r t (p + (0,-(t/4))) := by
  obtain ⟨ht0,hr⟩ := ht
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hp
  have mem : p.1 ∈ Ioc 0 r := ⟨by linarith,by linarith⟩
  have first : (p.1-t)^2 ≤ (t/2)^2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < t/2)];exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have second : (p.1-t/2)^2 ≤ (t/4)^2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < t/4)];exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have third : p.2^2 ≤ (t/4)^2 := pow_le_pow_left₀ h₃.le h₄ _
  have last : (p.2 + -(t/4))^2 ≤ (t/4)^2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < t/4)];exact abs_le.mpr ⟨by linarith,by linarith⟩)
  refine ⟨⟨mem,by nlinarith only [first,third,sq_nonneg t]⟩,
    ⟨mem,by nlinarith only [second,third,sq_nonneg t]⟩,?_⟩
  simp only [inside,Prod.fst_add,Prod.snd_add,add_zero]
  exact ⟨mem,by nlinarith only [first,last,sq_nonneg t]⟩

lemma tri (x y z : X) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

lemma pair (x y z : X) : ‖x-y‖^2 ≤ 2 * (‖x-z‖^2 + ‖y-z‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (tri x z y) 2
  rw [norm_sub_rev z y] at h
  linarith only [h,sq_nonneg (‖x-z‖ - ‖y-z‖)]

lemma area {f g : Plane → ℝ} (ht : 0 < t)
    (fi : Integrable f) (gi : Integrable g)
    (fp : ∀ x, 0 ≤ f x) (gp : ∀ x, 0 ≤ g x)
    {a : ℝ} (b : ∀ p ∈ box t, a ≤ 2*(f p + g p)) :
    (t^2/16) * a ≤ 2 * ((∫ p, f p) + ∫ p, g p) := by
  have hm : MeasurableSet (box t) := measurableSet_Ioc.prod measurableSet_Ioc
  have eq : volume.real (box t) = t^2/16 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).real (Ioc (t/2) (3*t/4) ×ˢ Ioc 0 (t/4)) = _
    rw [measureReal_prod_prod,Real.volume_real_Ioc_of_le (by linarith : t/2 ≤ 3*t/4),
      Real.volume_real_Ioc_of_le (by positivity : 0 ≤ t/4)]
    ring
  have fin : volume (box t) ≠ ⊤ := by
    intro bad
    rw [measureReal_def,bad,ENNReal.toReal_top] at eq
    exact (by positivity : 0 < t^2/16).ne eq
  have q : Integrable (fun p => 2*(f p + g p)) := (fi.add gi).const_mul 2
  have h : (∫ _p in box t, a) ≤ ∫ p in box t, 2*(f p + g p) :=
    setIntegral_mono_on (integrableOn_const fin) q.integrableOn hm b
  rw [setIntegral_const,eq,smul_eq_mul] at h
  refine h.trans ((setIntegral_le_integral q ?_).trans_eq ?_)
  · exact Eventually.of_forall fun p => mul_nonneg (by norm_num) (add_nonneg (fp p) (gp p))
  · rw [integral_const_mul,integral_add fi gi]

end NonLocalLib.Application.S03.Strip
