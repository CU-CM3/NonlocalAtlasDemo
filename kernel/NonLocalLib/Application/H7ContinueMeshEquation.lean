module

public import NonLocalLib.Application.H7ContinueMeshPDE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Both vector formulations imply the test equation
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

  {j : G →L[ℝ] H} {F : BoundedContinuousFunction (↥R.body) ℝ →L[ℝ] H}

open NonLocalLib.Kernel.CaputoCell

variable {α τ T μ : ℝ} {n : ℕ} {u du : ℝ → H} {uh dh : ℝ → E} {v : ℕ → E}
  {x e Ax : H} {X Y : ℕ → H} {Z : EnergySpace R j}

/-- The direct L²-valued form of (1.1)–(1.2) with zero source.
The weak Dirichlet Laplacian of u(t) equals minus its Caputo derivative. -/
structure CaputoPDE (α T : ℝ) (j : G →L[ℝ] H) (u du : ℝ → H) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  deriv : ∀ t ∈ Ioc 0 T, HasDerivAt u (du t) t
  finite : ∀ t ∈ Ioc 0 T, IntervalIntegrable (fun s => kernel α t s • du s) volume 0 t
  eq : ∀ t ∈ Ioc 0 T, (u t,-((Gamma (1-α))⁻¹ •
    (∫ s in (0:ℝ)..t, kernel α t s • du s))) ∈ WeakGraph j

variable [CompleteSpace H]

theorem test_caputo (e : H)
    (hi : IntervalIntegrable (fun s => kernel α t s • du s) volume 0 t) :
    IntervalIntegrable (fun s => kernel α t s * ⟪e,du s⟫) volume 0 t ∧
    caputo α t (fun s => ⟪e,du s⟫) =
      ⟪e,(Gamma (1-α))⁻¹ • (∫ s in (0:ℝ)..t, kernel α t s • du s)⟫ := by
  constructor
  · rw [intervalIntegrable_iff]
    have hh := (innerSL ℝ e).integrable_comp (intervalIntegrable_iff.mp hi)
    simpa only [IntegrableOn,innerSL_apply_apply,real_inner_smul_right] using hh
  have hh := (innerSL ℝ e).intervalIntegral_comp_comm hi
  simp only [innerSL_apply_apply,real_inner_smul_right] at hh
  rw [caputo,real_inner_smul_right,hh,div_eq_inv_mul]

theorem CaputoPDE.weak (r : CaputoPDE α T j u du) : WeakPDE α T j u := by
  refine ⟨r.cont,?_⟩
  intro w x hw
  refine ⟨fun s => ⟪j w,du s⟫,?_,fun t ht => (test_caputo (j w) (r.finite t ht)).1,?_⟩
  · intro t ht
    simpa only [inner_zero_left,add_zero] using
      (hasDerivAt_const t (j w)).inner ℝ (r.deriv t ht)
  intro t ht
  obtain ⟨y,hy,h⟩ := r.eq t ht
  change j y = u t at hy
  rw [(test_caputo (j w) (r.finite t ht)).2,← hy,hw,real_inner_comm y w,← h w]
  simp only [real_inner_comm (j w),inner_neg_right,add_neg_cancel]

variable [CompleteSpace G]

theorem Reference.weak (r : Reference α T (poisson j) u du) : WeakPDE α T j u := by
  refine ⟨r.cont,?_⟩
  intro w x hw
  have he : (fun s => ⟪j w,u s⟫) = fun s => ⟪x,poisson j (u s)⟫ := by
    funext s
    rw [← j.adjoint_inner_right,← hw]
    rfl
  refine ⟨fun s => ⟪x,du s⟫,?_,fun t ht => (test_caputo x (r.finite t ht)).1,?_⟩
  · intro t ht
    rw [he]
    simpa only [inner_zero_left,add_zero] using
      (hasDerivAt_const t x).inner ℝ (r.deriv t ht)
  intro t ht
  rw [(test_caputo x (r.finite t ht)).2,← inner_add_right,r.eq t ht,inner_zero_right]

#print axioms CaputoPDE.weak
#print axioms Reference.weak

end NonLocalLib.Application.H7Continue
