module

public import NonLocalLib.Application.H9ContinueExpansion
public import NonLocalLib.Application.H9ContinuePeriod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Coefficient inversion and deformation

Prove the inversion at the requested step using a finite Taylor
expansion, with a periodic primitive for the entire tail. Convex
patches supply the Cauchy deformation to the truncated sector.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {τ B δ R θ : ℝ} {n : ℕ} {u : ℕ → E} {F G : ℂ → E}

def integrand (τ : ℝ) (n : ℕ) (F : ℂ → E) (z : ℂ) :=
  weight τ n z • F (diskPoint τ z)

def polynomialIntegral (τ : ℝ) (n : ℕ) (u : ℕ → E) (z : ℂ) :=
  ∑ j ∈ range (n+1), antiderivative τ n j z • u j

theorem polynomial_deriv (hτ : 0 < τ) (n : ℕ) (u : ℕ → E) (z : ℂ) :
    HasDerivAt (polynomialIntegral τ n u)
      (weight τ n z • prefixSum u n (diskPoint τ z)) z := by
  unfold polynomialIntegral prefixSum
  rw [Finset.smul_sum]
  simp only [smul_smul]
  exact HasDerivAt.fun_sum (fun i _ => (primitive_deriv hτ n i z).smul_const (u i))

theorem polynomial_cycle (hB : τ*B = Real.pi) (n : ℕ) (u : ℕ → E) (δ : ℝ) :
    polynomialIntegral τ n u (line δ B)-polynomialIntegral τ n u (line δ (-B)) =
      ((2:ℂ)*B*I) • u n := by
  unfold polynomialIntegral
  rw [← sum_sub_distrib]
  simp [← sub_smul,primitive_period hB,ite_smul]

theorem disk_inside (hτ : 0 < τ) {z : ℂ} (hz : 0 < z.re) : diskPoint τ z ∈ disc := by
  rw [disc,Metric.mem_ball,dist_zero_right,diskPoint,norm_exp,Real.exp_lt_one_iff]
  simp only [neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact neg_neg_of_pos (mul_pos hτ hz)

def primitive (τ : ℝ) (n : ℕ) (u : ℕ → E) (G : ℂ → E) (z : ℂ) :=
  polynomialIntegral τ n u z - (τ:ℂ)⁻¹ • G (diskPoint τ z)

variable [CompleteSpace E]

theorem Expansion.primitive (h : Expansion n F u) (hτ : 0 < τ) :
    ∃ P : ℂ → E, (∀ z : ℂ, 0 < z.re → HasDerivAt P (integrand τ n F z) z) ∧
      ∀ B, τ*B = Real.pi → ∀ δ, P (line δ B)-P (line δ (-B)) = ((2:ℂ)*B*I) • u n := by
  obtain ⟨H,hH,he⟩ := h
  obtain ⟨G,hG⟩ := disc_convex.exists_forall_hasDerivWithinAt hH
  refine ⟨H9Continue.primitive τ n u G,?_,?_⟩
  · intro z hz
    have hq := disk_inside hτ hz
    have hg := ((hG _ hq).hasDerivAt (disc_open.mem_nhds hq)).scomp z (disk_deriv τ z)
    have hp := (polynomial_deriv hτ n u z).fun_sub (hg.const_smul (τ:ℂ)⁻¹)
    apply hp.congr_deriv
    have hτ' : (τ:ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    rw [integrand,he _ hq,smul_add,smul_smul,smul_smul,phase_succ,neg_mul,
      mul_neg,inv_mul_cancel_left₀ hτ',neg_smul,sub_neg_eq_add]
  · intro B hB δ
    rw [H9Continue.primitive,H9Continue.primitive,periodic_disk hB,
      sub_sub_sub_cancel_right,polynomial_cycle hB]

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

def inverseContour (τ δ R θ : ℝ) (n : ℕ) (F : ℂ → E) :=
  ((τ:ℂ)/(2 * (Real.pi:ℂ) * I)) • contour δ R θ (integrand τ n F)

/-- The two analyticity requirements on the closed patches are the
contour hypotheses. No contour identity or convergence hypothesis on
the unknown numerical sequence is assumed. -/
theorem Expansion.invert (h : Expansion n F u) (hτ : 0 < τ) (hδ : 0 < δ)
    (hR : τ * (R * Real.sin θ) = Real.pi)
    (hu : DifferentiableOn ℂ (integrand τ n F) (patch δ R θ))
    (hl : DifferentiableOn ℂ (integrand τ n F) (patch δ R (-θ))) :
    u n = inverseContour τ δ R θ n F := by
  obtain ⟨P,hP,hcycle⟩ := h.primitive hτ
  have hp (x : ℝ) : integrand τ n F (line x (R * Real.sin θ)) =
      integrand τ n F (line x (-(R * Real.sin θ))) := by
    rw [integrand,integrand,periodic_disk hR,periodic_weight hR]
  have hv (B : ℝ) : vertical δ B (integrand τ n F) = P (line δ B)-P (line δ 0) := by
    have hr (y : ℝ) : 0 < (line δ y).re := by simpa [line] using hδ
    have hd (y : ℝ) := (hP _ (hr y)).scomp y (line_deriv δ y)
    have hc : Continuous (fun y => I • integrand τ n F (line δ y)) := by
      have hc : Continuous (fun y => integrand τ n F (line δ y)) := by
        apply continuous_iff_continuousAt.mpr
        intro y
        have hd : DifferentiableOn ℂ P {z : ℂ | 0 < z.re} :=
          fun z hz => (hP z hz).differentiableAt.differentiableWithinAt
        have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have hcont : ContinuousOn (integrand τ n F) {z : ℂ | 0 < z.re} :=
          (hd.deriv ho).continuousOn.congr (fun z hz => (hP z hz).deriv.symm)
        exact (hcont.continuousAt (ho.mem_nhds (hr y))).comp (line_deriv δ y).continuousAt
      exact hc.const_smul I
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P ∘ line δ)
      (fun y _ => hd y) (hc.intervalIntegrable _ _)
  rw [inverseContour,deform hu hl hp,hv,hv,sub_sub_sub_cancel_right,hcycle _ hR δ,smul_smul]
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI := Complex.I_ne_zero
  have hB : (τ:ℂ)*(↑(R * Real.sin θ):ℂ) = (Real.pi:ℂ) := by exact_mod_cast hR
  have he : (τ:ℂ)/(2 * (Real.pi:ℂ) * I) * (2 * (↑(R * Real.sin θ):ℂ) * I) = 1 := by
    field_simp
    exact hB
  rw [he,one_smul]

#print axioms Expansion.invert

end NonLocalLib.Application.H9Continue
