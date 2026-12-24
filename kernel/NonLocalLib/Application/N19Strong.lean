module

public import NonLocalLib.Application.N19Derivative
public import NonLocalLib.Kernel.ExtensionLayer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Positive-height Hilbert derivatives of the spectral extension. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ℕ ℝ H}

open NonLocalLib.Kernel.Extension

variable {s y : ℝ} {e : ℕ → ℝ} {U : ℝ → H} {f : H}

/-- The solution formula (2.24) with the right-hand side of (2.26)
in the horizontal eigenbasis. No assumptions on derivatives. -/
def Resolves (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (f : H) (U : ℝ → H) :=
  ∀ n t, 0 < t → ⟪b n,U t⟫ = (⟪b n,f⟫ / (e n)^s) * mode s (e n) t

lemma termwise {A : ℝ → ℝ → ℝ} (D : ℝ → ℝ → ℝ) (C : ℝ → ℝ)
    (he : ∀ n, 0 < e n) (hy : 0 < y)
    (ha : ∀ n t, 0 < t → ⟪b n,U t⟫ = (⟪b n,f⟫ / (e n)^s) * A (e n) t)
    (hd : ∀ m t, 0 < m → 0 < t → HasDerivAt (A m) (D m t) t)
    (cont : ContinuousOn C (Ioi 0))
    (h : ∀ m t, 0 < m → 0 < t → |D m t| ≤ C t * m ^ s) :
    DifferentiableAt ℝ U y ∧ ∀ n,
      ⟪b n,deriv U y⟫ = (⟪b n,f⟫ / (e n)^s) * D (e n) y := by
  let I := Icc (y/2) (2*y)
  have hI : I ∈ 𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have sub : I ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le (by linarith : 0 < y/2) ht.1
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn
    (show I.Nonempty from ⟨y,mem_of_mem_nhds hI⟩) (cont.mono sub)
  let g := fun n => |⟪b n,f⟫| * C z
  have hg : Summable (fun n => g n ^ 2) := by
    simp only [g,mul_pow,sq_abs]
    exact (parseval b f).summable.mul_right _
  apply strong b U hI (convex_Icc _ _)
    (fun t n => (⟪b n,f⟫ / (e n)^s) * D (e n) t) _ g hg
  · intro n t ht
    have pos := he n
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (Real.rpow_pos_of_pos pos s)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (h (e n) t pos (sub ht)) (by positivity)
      _ = |⟪b n,f⟫| * C t := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hz ht) (abs_nonneg _)
  · intro n t ht
    apply ((hd _ _ (he n) (sub ht)).const_mul _).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show 0 < t from sub ht)] with x hx
    exact ha n x hx

lemma first_formula (hs : s ∈ Ioo (0:ℝ) 1) {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    deriv (mode s m) t = -(t ^ (2*s-1) * boundary s m t) := by
  rw [boundary,← flux_formula hs hm ht,flux,mul_neg,neg_neg,← mul_assoc,
    ← Real.rpow_add ht,show 2*s-1+(1-2*s)=0 by ring, Real.rpow_zero,one_mul]

lemma first (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n) (hu : Resolves b e s f U)
    (hy : 0 < y) : DifferentiableAt ℝ U y ∧ ∀ n,
      ⟪b n,deriv U y⟫ = (⟪b n,f⟫ / (e n)^s) * deriv (mode s (e n)) y := by
  apply termwise (A := mode s) (fun m => deriv (mode s m))
    (fun t => t^(2*s-1) * constant s) he hy hu
  · exact fun _ _ hm ht => (mode_deriv hs hm ht).differentiableAt.hasDerivAt
  · intro t ht
    have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
    exact ((continuousAt_id.rpow_const (Or.inl ht0)).mul continuousAt_const).continuousWithinAt
  · intro m t hm ht
    have pos := constant_pos hs
    have p := mode_range (complement hs).1 hm t
    rw [first_formula hs hm ht,abs_neg,boundary,abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le _) (mul_nonneg (by positivity) p.1))]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) p.2)
      (Real.rpow_nonneg ht.le _)).trans_eq (mul_assoc _ _ _).symm

lemma second (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n) (hu : Resolves b e s f U)
    (hy : 0 < y) : DifferentiableAt ℝ (deriv U) y ∧ ∀ n,
      ⟪b n,deriv (deriv U) y⟫ = (⟪b n,f⟫ / (e n)^s) * deriv (deriv (mode s (e n))) y := by
  apply termwise (A := fun m => deriv (mode s m))
    (fun m => deriv (deriv (mode s m))) (fun t => verticalConstant s * t^(2*s-2)) he hy
    (fun n _ ht => (first hs he hu ht).2 n)
  · intro m t hm ht
    have eq : deriv (mode s m) =ᶠ[𝓝 t] fun r => -(r ^ (2*s-1) * boundary s m r) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact first_formula hs hm hr
    exact (((Real.hasDerivAt_rpow_const (p := 2*s-1) (Or.inl ht.ne')).mul
      (boundary_deriv hs hm ht)).neg.congr_of_eventuallyEq eq).differentiableAt.hasDerivAt
  · intro t ht
    have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
    exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0))).continuousWithinAt
  · intro m t hm ht
    exact (second_bound hs hm ht).trans_eq (mul_right_comm _ _ _)

end NonLocalLib.Application.N19.Spectral
