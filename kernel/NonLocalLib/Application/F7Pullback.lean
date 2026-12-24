module

public import NonLocalLib.Application.F7Cutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F7 · Fractional pullback and superposition

A Lipschitz map with bounded volume distortion controls the energy
of a pullback. Injectivity is unnecessary, so this applies to graph folds.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F7Pullback
open MeasureTheory NonLocalLib.Application.F7Critical NonLocalLib.Application.F7 NonLocalLib.Application.F7Cutoff Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p s : ℝ} {f g : E → ℝ} {K : ℝ≥0} {P : E → E} {D : ℝ≥0∞} {S : Set E}

private theorem row_pull (hp : 0 < p) (hs : 0 < s) (hP : LipschitzWith K P) (f : E → ℝ)
    (x y : E) :
    row (f ∘ P) s p x y ≤
      ENNReal.ofReal ((K:ℝ) ^ (dim E + s*p)) * row f s p (P x) (P y) := by
  by_cases h : P x = P y
  · simp [row, h, Real.zero_rpow hp.ne']
  have hd := dist_pos.mpr (show x ≠ y from fun he => h (congrArg P he))
  have hd' := dist_pos.mpr h
  have hn : 0 ≤ dim E + s*p := by unfold dim; positivity
  have hle := Real.rpow_le_rpow hd'.le (hP.dist_le_mul x y) hn
  rw [Real.mul_rpow K.coe_nonneg hd.le] at hle
  unfold row
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}

def price (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : ℝ≥0)
    (D : ℝ≥0∞) (s p : ℝ) := D + ENNReal.ofReal ((K:ℝ) ^ (dim E + s*p)) * (D * D)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem price_finite (hD : D ≠ ∞) : price E K D s p ≠ ∞ := by
  unfold price
  finiteness

theorem pullback [SFinite μ] (hp : 0 < p) (hs : 0 < s) (hf : Measurable f)
    (hP : LipschitzWith K P) (hD : μ.map P ≤ D • μ) (hS : MeasurableSet S) :
    total (μ.restrict (P ⁻¹' S)) (f ∘ P) s p ≤
      price E K D s p * total (μ.restrict S) f s p := by
  let ν := μ.restrict (P ⁻¹' S)
  let M := μ.restrict S
  have mP := hP.continuous.measurable
  have hν : ν.map P ≤ D • M := by
    unfold ν M
    rw [← Measure.restrict_map mP hS, ← Measure.restrict_smul]
    exact Measure.restrict_mono le_rfl hD
  have h1 : ∀ (F : E → ℝ≥0∞), Measurable F →
      (∫⁻ x, F (P x) ∂ν) ≤ D * ∫⁻ y, F y ∂M := by
    intro F hF
    rw [← lintegral_map hF mP]
    refine (lintegral_mono' hν (le_refl F)).trans_eq ?_
    rw [lintegral_smul_measure, smul_eq_mul]
  have hm : lpMoment ν (f ∘ P) p ≤ D * lpMoment M f p :=
    h1 (fun x => ENNReal.ofReal |f x| ^ p) (by fun_prop)
  have mr : Measurable (Function.uncurry (row f s p)) := by
    unfold Function.uncurry row
    fun_prop
  let L := ENNReal.ofReal ((K:ℝ) ^ (dim E + s*p))
  have he : energy ν (f ∘ P) s p ≤ L * (D * D) * energy M f s p := by
    unfold energy
    rw [mul_assoc L, mul_assoc D]
    have r1 : Measurable (fun x => ∫⁻ y, row f s p x y ∂M) := mr.lintegral_prod_right
    refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right
      (h1 _ r1) D) L)
    rw [← lintegral_const_mul D (by exact r1.comp mP), ← lintegral_const_mul' L _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun x => ?_)
    have r2 : Measurable (row f s p (P x)) := by unfold row; fun_prop
    refine le_trans ?_ (mul_le_mul_right (h1 _ r2) L)
    rw [← lintegral_const_mul L (by exact r2.comp mP)]
    exact lintegral_mono (row_pull hp hs hP f x)
  unfold price total
  rw [add_mul]
  exact add_le_add (hm.trans (mul_le_mul_right le_self_add D))
    (he.trans (mul_le_mul_right le_add_self _))

theorem total_add [SFinite μ] (hp : 0 < p) (hf : Measurable f) (hg : Measurable g) :
    total μ (fun x => f x + g x) s p ≤
      ENNReal.ofReal ((2:ℝ)^p) * (total μ f s p + total μ g s p) := by
  let A := ENNReal.ofReal ((2:ℝ)^p)
  have hm : lpMoment μ (fun x => f x+g x) p ≤ A * (lpMoment μ f p + lpMoment μ g p) := by
    unfold lpMoment
    rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul A (by fun_prop)]
    apply lintegral_mono
    intro x
    simp only [A, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (plus hp _ _)
  have he : energy μ (fun x => f x + g x) s p ≤ A * (energy μ f s p + energy μ g s p) := by
    have m : Measurable (fun z : E × E => row f s p z.1 z.2) := by unfold row; fun_prop
    have m' : Measurable (fun z : E × E => row g s p z.1 z.2) := by unfold row; fun_prop
    have m'' : Measurable (fun z : E × E => row (fun x => f x + g x) s p z.1 z.2) := by
      unfold row
      fun_prop
    unfold energy
    rw [← lintegral_prod _ m.aemeasurable, ← lintegral_prod _ m'.aemeasurable,
      ← lintegral_prod _ m''.aemeasurable, ← lintegral_add_left m,
      ← lintegral_const_mul A (by exact m.add m')]
    apply lintegral_mono
    intro z
    simp only [row, A]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← add_div, ← mul_div_assoc, add_sub_add_comm]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (plus hp _ _) (by positivity))
  unfold total
  rw [add_add_add_comm, mul_add]
  exact add_le_add hm he

end NonLocalLib.Application.F7Pullback
