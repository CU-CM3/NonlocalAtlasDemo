module

public import NonLocalLib.Application.N19Strong
public import NonLocalLib.Application.N19Modes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Distributional normal flux of the Hilbert-valued solution (2.24). -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ℕ ℝ H}

open NonLocalLib.Kernel.Extension

variable {s y : ℝ} {e : ℕ → ℝ} {U : ℝ → H} {u : H}

def coord (b : HilbertBasis ℕ ℝ H) (u : H) (n : ℕ) := ⟪b n,u⟫

def ExtensionOf (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (u : H) (U : ℝ → H) :=
  ∀ n t, 0 < t → ⟪b n,U t⟫ = coord b u n * mode s (e n) t

lemma regular (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : ExtensionOf b e s u U) (hy : 0 < y) :
    DifferentiableAt ℝ U y ∧
      ∀ n, ⟪b n,deriv U y⟫ = coord b u n * deriv (mode s (e n)) y := by
  let K := 4^(1-(1-s)) / Real.Gamma (1-s)
  let C := fun t : ℝ => t^(2*s-1) * constant s * (K * t^(2*(1-s)-2))
  have bound : ∀ m t : ℝ, 0 < m → 0 < t →
      |deriv (mode s m) t| ≤ C t * m ^ (0:ℝ) := by
    intro m t hm ht
    have pos := constant_pos hs
    have p := mode_range (complement hs).1 hm t
    have est : m^s * mode (1-s) m t ≤ K * t^(2*(1-s)-2) := by
      have h := mode_decay (complement hs) hm ht
      have e : m^s * m^(1-s) = m := by
        rw [← Real.rpow_add hm,show s+(1-s)=1 by ring,Real.rpow_one]
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm (1-s))
      rw [mul_right_comm (m^s),e]
      rw [mul_right_comm K]
      exact h
    rw [first_formula hs hm ht,abs_neg,boundary,abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le _) (mul_nonneg (by positivity) p.1)),
      Real.rpow_zero,mul_one]
    unfold C
    rw [← mul_assoc,← mul_assoc, mul_assoc (t^(2*s-1) * constant s)]
    exact mul_le_mul_of_nonneg_left est (by positivity)
  have cv : ContinuousOn C (Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
    exact (((continuousAt_id.rpow_const (Or.inl ht0)).mul continuousAt_const).mul
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0)))).continuousWithinAt
  have hd := termwise (s:=0) (f:=u) (U:=U) (b:=b) (A:=mode s)
    (fun m => deriv (mode s m)) C he hy
    (fun n t ht => by simpa [coord] using hu n t ht)
    (fun _ _ hm ht => (mode_deriv hs hm ht).differentiableAt.hasDerivAt) cv bound
  simpa only [coord,Real.rpow_zero,div_one] using hd

lemma reaches (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : ExtensionOf b e s u U) : Tendsto U (𝓝[>] 0) (𝓝 u) := by
  let a := fun t n => ⟪b n,U t - u⟫^2
  have eq (n : ℕ) : (fun t => a t n) =ᶠ[𝓝[>] 0]
      fun t => (coord b u n * (mode s (e n) t - 1))^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [a]
    rw [inner_sub_right,hu n t ht]
    simp only [coord,mul_sub,mul_one]
  have pt (n : ℕ) : Tendsto (fun t => a t n) (𝓝[>] 0) (𝓝 0) := by
    have h := (((mode_zero hs.1 (he n)).sub_const 1).const_mul (coord b u n)).pow 2
    apply Tendsto.congr' (eq n).symm
    simpa using h
  have dom : ∀ᶠ t in 𝓝[>] 0, ∀ n, ‖a t n‖ ≤ ⟪b n,u⟫^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro n
    have p := mode_range hs.1 (he n) t
    have h : (mode s (e n) t - 1)^2 ≤ 1 := by nlinarith only [p.1,p.2]
    dsimp only [a]
    rw [inner_sub_right,hu n t ht,Real.norm_of_nonneg (sq_nonneg _),coord,
      show ⟪b n,u⟫ * mode s (e n) t - ⟪b n,u⟫ =
        ⟪b n,u⟫ * (mode s (e n) t - 1) by ring,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) h
  have lim := tendsto_tsum_of_dominated_convergence (parseval b u).summable pt dom
  have e (t : ℝ) : ∑' n, a t n = ‖U t - u‖^2 := (parseval b _).tsum_eq
  simp only [e,tsum_zero] at lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using lim.sqrt

-- claim: N19-t2-6@1
/-- Theorem 2.6, tested against every spectral Hˢ vector. The
derivative is in the spatial Hilbert space at each positive height.
The boundary value and the flux limit both follow from (2.24). -/
theorem distributional (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (finite : NonLocalLib.Kernel.Extension.Finite s e (coord b u)) (hu : ExtensionOf b e s u U) :
    Tendsto U (𝓝[>] 0) (𝓝 u) ∧
    (∀ y > 0, DifferentiableAt ℝ U y) ∧
    ∀ v : H, NonLocalLib.Kernel.Extension.Finite s e (coord b v) →
      Summable (fun n => action s e (coord b u) n * coord b v n) ∧
      Tendsto (fun t => -(t^(1-2*s) * ⟪deriv U t,v⟫)) (𝓝[>] 0)
        (𝓝 (constant s * ∑' n, action s e (coord b u) n * coord b v n)) := by
  refine ⟨reaches hs he hu,fun _ ht => (regular hs he hu ht).1,fun v hv => ?_⟩
  obtain ⟨sm,_,lim⟩ := paired_limit hs he finite hv
  refine ⟨sm,lim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have j := (b.hasSum_inner_mul_inner (deriv U t) v).mul_left (-(t^(1-2*s)))
  rw [← neg_mul,← j.tsum_eq]
  apply tsum_congr
  intro n
  rw [← real_inner_comm (deriv U t),(regular hs he hu ht).2,conormal,flux]
  simp only [coord]
  ring

#print axioms distributional
end NonLocalLib.Application.N19.Spectral
