module

public import NonLocalLib.Application.G8InteriorCancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates for one scale of a dyadic potential
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable [Nontrivial E]
variable [CompleteSpace Y] {T : ℝ → E → Y} {kappa : ℝ → ℝ}

omit [Nontrivial E] [μ.IsAddHaarMeasure] [CompleteSpace Y] in
theorem initial (h : Kernel P) (hf : Integrable F μ) (hr : 0 < r)
    (ho : IsOpen Ω) (he : ∀ x ∈ Ω, g x = a • wave μ P F r x) :
    ∃ L, SmoothBound g Ω L := by
  obtain ⟨M,_,hM⟩ := h.diff.bound
  refine ⟨‖a‖ * (‖-r⁻¹‖ * ((r^dim)⁻¹ * (M * ∫ y, ‖F y‖ ∂μ))),fun x hx => ?_⟩
  have hh : g =ᶠ[𝓝 x] a • wave μ P F r := (eventually_mem_set.mpr (ho.mem_nhds hx)).mono he
  refine ⟨_,((h.derivative hf r x).const_smul a).congr_of_eventuallyEq hh,?_⟩
  rw [norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.diff.global_bound hf hr hM x) (norm_nonneg _)) (norm_nonneg _)

theorem block (h : Kernel P) (hf : Integrable F μ) (hr : 0 < r)
    (hM : ∀ z, ‖P z‖ ≤ M) (hL : ∀ z, ‖fderiv ℝ P z‖ ≤ L)
    (hc : ‖c‖ * B ≤ K * r^σ)
    (ha : a = 0 ∨ (∫ z, P z ∂μ) = 0)
    (hh : ∀ᵐ y ∂μ.restrict (ball x r), ‖F y - a‖ ≤ B) :
    ‖c • wave μ P F r x‖ ≤ (vol₁ * M * K) * r^σ ∧
      ∃ D : E →L[ℝ] Y, HasFDerivAt (fun z => c • wave μ P F r z) D x ∧
        ‖D‖ ≤ (vol₁ * L * K) * (r^σ/r) := by
  have hm := (norm_nonneg _).trans (hM 0)
  have hl := (norm_nonneg _).trans (hL 0)
  have hv := volume_pos μ
  constructor
  · rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (h.local_bound hf hr ha hh hM) (norm_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg hv.le hm)]
  refine ⟨_,(h.derivative hf r x).const_smul c,?_⟩
  rw [norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg (inv_pos.mpr hr).le]
  have he := h.diff.local_bound hf hr (Or.inr (h.cancels μ)) hh hL
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (inv_pos.mpr hr).le) (norm_nonneg _)).trans ?_
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hc
    (show 0 ≤ vol₁*L*r⁻¹ by positivity)]

/-- The base may vary with the solution. The bound on the source is
allowed to use a different constant value on each ball when the kernel
has integral zero. -/
theorem dyadic (h : Kernel P) (hf : Integrable F μ)
    (hr : 0 < R) (ha : 0 < σ) (ha' : σ < 1) (hk : 0 < K)
    (h₀ : ∃ A, SmoothBound (T R) (ball z (R/2)) A)
    (hd : ∀ r, 0 < r → r ≤ R → ∀ x ∈ ball z (R/2),
      T (r/2) x - T r x = kappa r • wave μ P F r x)
    (hb : ∀ r, 0 < r → r ≤ R → ∀ x ∈ ball z (R/2),
      ∃ a B, ‖kappa r‖ * B ≤ K*r^σ ∧ (a = 0 ∨ (∫ y, P y ∂μ) = 0) ∧
        ∀ᵐ y ∂μ.restrict (ball x r), ‖F y - a‖ ≤ B) :
    TendstoUniformlyOn (T ∘ rad R) (limit (T ∘ rad R)) atTop (ball z (R/2)) ∧
      Regular (limit (T ∘ rad R)) (ball z (R/2)) σ := by
  obtain ⟨M,hm,hM⟩ := h.bound
  obtain ⟨L,hl,hL⟩ := h.diff.bound
  obtain ⟨A,hA⟩ := h₀
  have hv := volume_pos μ
  apply decay_limit hr ha ha' (show 0 < vol₁*M*K by positivity)
    (show 0 < vol₁*L*K by positivity) (L:=A)
  · simpa only [Function.comp_apply,rad_zero] using hA
  · intro i x hx
    obtain ⟨a,B,hc,hs,hh⟩ := hb _ (rad_pos hr i) (rad_le hr i) x hx
    simp only [Function.comp_apply,rad_succ,hd _ (rad_pos hr i) (rad_le hr i) x hx]
    exact (block h hf (rad_pos hr i) hM hL hc hs hh).1
  intro i x hx
  obtain ⟨a,B,hc,hs,hh⟩ := hb _ (rad_pos hr i) (rad_le hr i) x hx
  obtain ⟨D,hD,hn⟩ := (block h hf (rad_pos hr i) hM hL hc hs hh).2
  refine ⟨D,hD.congr_of_eventuallyEq ?_,hn⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  simp only [Function.comp_apply,rad_succ]
  exact hd _ (rad_pos hr i) (rad_le hr i) _ hy

end NonLocalLib.Application.G8.Interior
