module

public import NonLocalLib.Application.H7ContinueMeshGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Oscillation of zero-boundary tests on a convex patch
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

variable {R : Polytope d}
  {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E}

variable {B : Set (Plane d)} {y z : Plane d}

theorem Jet.oscillation (f : Jet d) (x y z : Plane d) (hδ : ‖y-z‖ ≤ r) :
    (f.value y - f.value z)^2 ≤ 3*((f.residual y x)^2 + (f.residual z x)^2 +
      r^2 * ‖f.grad x‖^2) := by
  have he : f.value y - f.value z =
      f.residual y x - f.residual z x + ⟪f.grad x,y-z⟫ := by
    unfold residual
    simp only [inner_sub_right]
    ring
  have hh := pow_le_pow_left₀ (abs_nonneg _)
    ((abs_real_inner_le_norm (f.grad x) (y-z)).trans
      (mul_le_mul_of_nonneg_left hδ (norm_nonneg _))) 2
  rw [sq_abs,mul_pow,mul_comm] at hh
  rw [he]
  generalize f.residual y x = a
  generalize f.residual z x = b
  generalize ⟪f.grad x,y-z⟫ = c at *
  nlinarith only [hh,sq_nonneg (a+b),sq_nonneg (a-c),sq_nonneg (b+c)]

theorem Dirichlet.local_rem (D : Dirichlet R S grad) (f : DirichletTest R)
    (hd : d ≤ 3) (hf : ‖D.source f‖ ≤ 1)
    (hc : IsCompact B) (hb : Convex ℝ B) (hB : B ⊆ R.body)
    (hy : y ∈ B) (hs : ∀ x ∈ B, ‖x-y‖ ≤ h) :
    (∫ x in B, (f.residual y x)^2) ≤ 4*h^4 := by
  refine (f.residual_sq hd hc hb hy hs).trans (mul_le_of_le_one_right (by positivity) ?_)
  refine (setIntegral_mono_set (f.hs_cont.continuousOn.integrableOn_compact R.compact)
    (Eventually.of_forall fun _ => hsSquare_nonneg _) (Eventually.of_forall fun _ => @hB _)).trans ?_
  rw [f.miranda,← D.source_sq]
  exact pow_le_one₀ (norm_nonneg _) hf

theorem Dirichlet.local_osc (D : Dirichlet R S grad) (f : DirichletTest R)
    (hd : d ≤ 3) (hf : ‖D.source f‖ ≤ 1)
    (hc : IsCompact B) (hb : Convex ℝ B) (hB : B ⊆ R.body)
    (hy : y ∈ B) (hz : z ∈ B)
    (hs : ∀ x ∈ B, ‖x-y‖ ≤ h) (hs' : ∀ x ∈ B, ‖x-z‖ ≤ h) (hδ : ‖y-z‖ ≤ r) :
    volume.real B * (f.value y - f.value z)^2 ≤ 3*(4*h^4 + 4*h^4 + r^2 * (‖S‖^2+1)) := by
  have h₀ := D.local_rem f hd hf hc hb hB hy hs
  have h₁ := D.local_rem f hd hf hc hb hB hz hs'
  have hg : Continuous (fun x => ‖f.grad x‖^2) := f.grad_cont.norm.pow 2
  have hh := (setIntegral_mono_set (hg.continuousOn.integrableOn_compact R.compact)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => @hB _)).trans
    (D.gradient f hf)
  have ha : IntegrableOn (fun x => (f.residual y x)^2) B := ((f.residual_cont y).pow 2).continuousOn.integrableOn_compact hc
  have hb' : IntegrableOn (fun x => (f.residual z x)^2) B := ((f.residual_cont z).pow 2).continuousOn.integrableOn_compact hc
  have hd' : IntegrableOn (fun x => r^2 * ‖f.grad x‖^2) B := (hg.continuousOn.integrableOn_compact hc).const_mul (r^2)
  have hj : IntegrableOn (fun _ => (f.value y - f.value z)^2) B := integrableOn_const hc.measure_ne_top
  have hl := integral_mono hj
    (((ha.add hb').add hd').const_mul 3) (fun x => f.oscillation x y z hδ)
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_add' (ha.add hb') hd',
    integral_add' ha hb',integral_const_mul] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁)
    (mul_le_mul_of_nonneg_left hh (sq_nonneg _))) (by norm_num))

#print axioms Dirichlet.local_osc

end NonLocalLib.Application.H7Continue
