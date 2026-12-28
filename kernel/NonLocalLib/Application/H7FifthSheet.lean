module

public import NonLocalLib.Application.H7FifthSeries
public import NonLocalLib.Application.H7FifthPatch

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Admissibility of the sampled symbol throughout the deformed disk
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}

theorem disk_tick (h : diskPoint τ z ≠ 1) : tick ((τ:ℂ)*z) ≠ 0 := by
  rw [tick]
  intro he
  apply h
  rw [diskPoint,neg_mul,Complex.exp_neg,sub_eq_zero.mp he,inv_one]

theorem disk_base (h : diskPoint τ z ≠ 1) :
    reciprocalClock (diskPoint τ z) = discreteBase ((τ:ℂ)*z) := by
  have hn := disk_tick h
  unfold tick at hn
  have he := Complex.exp_ne_zero ((τ:ℂ)*z)
  rw [reciprocalClock,diskPoint,neg_mul,Complex.exp_neg,discreteBase,tick,
    show 1-(Complex.exp ((τ:ℂ)*z))⁻¹ =
      (Complex.exp ((τ:ℂ)*z)-1)/Complex.exp ((τ:ℂ)*z) by field_simp,inv_div]
  field_simp
  ring

theorem disk_symbol (h : diskPoint τ z ≠ 1) (α : ℝ) :
    l1Symbol α τ (diskPoint τ z) = digit (spectrum α τ) τ z := by
  rw [l1Symbol,disk_base h,transform,digit]
  exact integral_congr_ae (Eventually.of_forall fun s => zero_value _ s)

theorem clock_patch {u : ℝ} (A : Narrow K d θ) (g : Sector τ δ R θ)
    (hu : u = 1 ∨ u = -1) (hz : z ∈ patch δ R (u*θ)) :
    Cone d (-u) (reciprocalClock (diskPoint τ z)) := by
  have ht := g.patch_ne_one hu hz
  have he : |u| = 1 := by rcases hu with rfl|rfl <;> simp
  obtain ⟨hs,hb,_⟩ := g.side_patch hu hz
  have hr := half_patch A g hu hz
  change 0 ≤ z.re + d/2*(u*z.im) at hr
  have hi : ((τ:ℂ)*z).im = τ*z.im := by simp [Complex.mul_im]
  have hp : ((τ:ℂ)*z).re = τ*z.re := by simp [Complex.mul_re]
  have hcone : Cone (d/2) u ((τ:ℂ)*z) := by
    constructor
    · rw [hi,mul_left_comm]; exact mul_nonneg g.step.le hs
    · rw [hi,hp]; linarith only [mul_nonneg g.step.le hr]
  have him : |((τ:ℂ)*z).im| ≤ π := by
    rw [← hcone.nonneg he,hi,mul_left_comm,← g.cutoff]
    exact mul_le_mul_of_nonneg_left hb g.step.le
  rw [disk_base ht]
  exact tick_cone hcone he A.slope.le him (disk_tick ht)

theorem clock_sheet (A : Narrow K d θ) (g : Sector τ δ R θ) (hq : q ∈ sheet τ δ R θ) :
    ∃ u : ℝ, |u| = 1 ∧ Cone d u (reciprocalClock q) := by
  rcases hq with h|⟨z,hz,rfl⟩
  · have he := clock_disc h
    rcases le_total 0 (reciprocalClock q).im with hi|hi
    · exact ⟨1,abs_one,by simpa using hi,
        add_nonneg he.le (mul_nonneg A.slope.le (by simpa using hi))⟩
    · exact ⟨-1,by simp,by simpa using hi,
        add_nonneg he.le (mul_nonneg A.slope.le (by simpa using hi))⟩
  · rcases hz with h|h
    · exact ⟨-1,by simp,clock_patch (u := 1) A g (.inl rfl) (by simpa using h)⟩
    · exact ⟨-(-1),by simp,clock_patch (u := -1) A g (.inr rfl) (by simpa using h)⟩

theorem sheet_slit (A : Narrow K d θ) (g : Sector τ δ R θ) (hq : q ∈ sheet τ δ R θ) :
    reciprocalClock q ∈ Complex.slitPlane := by
  obtain ⟨u,_,hu⟩ := clock_sheet A g hq
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : (reciprocalClock q).im = 0
  · left
    have hl := hu.lower
    rw [hi,mul_zero,mul_zero,add_zero] at hl
    refine lt_of_le_of_ne hl ?_
    intro e
    have hx : reciprocalClock q = 0 := Complex.ext e.symm hi
    exact (inv_ne_zero (sub_ne_zero.mpr (Ne.symm (show q ≠ 1 from g.no_pole hq)))) hx
  · exact Or.inr hi

#print axioms clock_sheet
#print axioms sheet_slit

end NonLocalLib.Application.H7.Fifth
