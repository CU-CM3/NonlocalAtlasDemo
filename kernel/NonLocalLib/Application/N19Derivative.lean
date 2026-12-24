module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import NonLocalLib.Kernel.ExtensionSpectrum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differentiating a Hilbert expansion using a local, square-summable
majorant. No absolute summability in the spatial Hilbert space is needed. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ℕ ℝ H}

lemma parseval (b : HilbertBasis ℕ ℝ H) (v : H) :
    HasSum (fun n => ⟪b n,v⟫^2) (‖v‖^2) := by
  simpa only [Real.norm_eq_abs,sq_abs] using b.hasSum_norm_inner_sq v

lemma synth (b : HilbertBasis ℕ ℝ H) (a : ℕ → ℝ)
    (s : Summable (fun n => a n ^ 2)) :
    ∃ w, ∀ n, ⟪b n,w⟫ = a n := by
  have m : Memℓp a 2 := by
    apply memℓp_gen
    simpa [Real.norm_eq_abs] using s
  let x : lp (fun _ : ℕ => ℝ) 2 := ⟨a,m⟩
  refine ⟨b.repr.symm x,fun n => ?_⟩
  rw [← b.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma strong (b : HilbertBasis ℕ ℝ H) (F : ℝ → H) {I : Set ℝ} {y : ℝ}
    (hy : I ∈ 𝓝 y) (conv : Convex ℝ I) (D : ℝ → ℕ → ℝ)
    (hd : ∀ n t, t ∈ I → HasDerivAt (fun x => ⟪b n,F x⟫) (D t n) t)
    (g : ℕ → ℝ) (hg : Summable (fun n => g n ^ 2))
    (bound : ∀ n t, t ∈ I → ‖D t n‖ ≤ g n) :
    DifferentiableAt ℝ F y ∧ ∀ n, ⟪b n,deriv F y⟫ = D y n := by
  have mem := mem_of_mem_nhds hy
  have sm : Summable (fun n => D y n ^ 2) := by
    apply Summable.of_norm_bounded hg
    intro n
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound n y mem) 2
  obtain ⟨w,hw⟩ := synth b (D y) sm
  let A (x : ℝ) (n : ℕ) := ⟪b n,slope F y x - w⟫^2
  have form (x : ℝ) (n : ℕ) : A x n =
      (slope (fun t => ⟪b n,F t⟫) y x - D y n)^2 := by
    simp only [A,inner_sub_right,hw,slope_def_module,real_inner_smul_right,
      smul_eq_mul]
  have pt (n : ℕ) : Tendsto (fun x => A x n) (𝓝[≠] y) (𝓝 0) := by
    have h := ((hasDerivAt_iff_tendsto_slope.mp (hd n y mem)).sub_const (D y n)).pow 2
    simpa only [form,sub_self,zero_pow (by decide : 2 ≠ 0)] using h
  have dom : ∀ᶠ x in 𝓝[≠] y, ∀ n, ‖A x n‖ ≤ 4 * g n ^ 2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hy,self_mem_nhdsWithin] with x hx hxy
    have ne : x ≠ y := hxy
    intro n
    have j := conv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => ⟪b n,F t⟫) (f' := fun t => D t n)
      (fun t ht => (hd n t ht).hasDerivWithinAt) (bound n) mem hx
    have hq : ‖slope (fun t => ⟪b n,F t⟫) y x‖ ≤ g n := by
      rw [slope_def_module,norm_smul,norm_inv,mul_comm,← div_eq_mul_inv,
        div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ne))]
      exact j
    have a := (norm_sub_le (slope (fun t => ⟪b n,F t⟫) y x) (D y n)).trans
      (add_le_add hq (bound n y mem))
    rw [form,Real.norm_of_nonneg (sq_nonneg _),← sq_abs,← Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans_eq (by ring)
  have lim := tendsto_tsum_of_dominated_convergence (hg.mul_left 4) pt dom
  have e (x : ℝ) : ∑' n, A x n = ‖slope F y x-w‖^2 :=
    (parseval b _).tsum_eq
  simp only [e,tsum_zero] at lim
  have derivation : HasDerivAt F w y := by
    rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using lim.sqrt
  exact ⟨derivation.differentiableAt,by rw [derivation.deriv]; exact hw⟩

end NonLocalLib.Application.N19.Spectral
