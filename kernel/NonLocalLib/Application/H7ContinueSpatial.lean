module

public import NonLocalLib.Application.H7ContinueCombined
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Spatial error at any positive time

Jin, Lazarov and Zhou, UCL manuscript (2014), Theorem 2.1, p. 5.
At the time being estimated choose an auxiliary L1 grid fine enough
that both time errors fit inside the elliptic scale. This gives
the two spatial estimates without appealing to an external bound
for a fractional evolution problem.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory NonLocalLib.Kernel.CaputoCell
open scoped RealInnerProductSpace

variable {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E} {C h α τ T β : ℝ} {n N : ℕ} {x Ax : H}
  {u dw : ℝ → H} {uh du : ℝ → E} {X Z : ℕ → H} {v : ℕ → E} {d : ℕ → ℝ}


structure Semidiscrete (α T : ℝ) (A : E →ₗ[ℝ] E) (u du : ℝ → E) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  deriv : ∀ t ∈ Ioc 0 T, HasDerivAt u (du t) t
  finite : ∀ t ∈ Ioc 0 T, IntervalIntegrable (fun s => kernel α t s • du s) volume 0 t
  eq : ∀ t ∈ Ioc 0 T,
    (Gamma (1-α))⁻¹ • (∫ s in (0:ℝ)..t, kernel α t s • du s) + A (u t) = 0

theorem fine_grid {t : ℝ} (α : ℝ) (ht : 0 < t) (hh : 0 < h) :
    ∃ (n : ℕ) (τ : ℝ), 0 < n ∧ 0 < τ ∧ τ*n = t ∧
      τ * t^(α-1) ≤ h^2 ∧ τ * t^(-1:ℝ) ≤ h^2 * t^(-α) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t^α/h^2)
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have he : t^α/(n:ℝ) ≤ h^2 := by
    rw [div_le_iff₀ hp,mul_comm]
    exact ((div_lt_iff₀ (by positivity : (0:ℝ) < h^2)).mp hn).le
  refine ⟨n,t/n,by exact_mod_cast hp,div_pos ht hp,div_mul_cancel₀ _ hp.ne',?_,?_⟩
  · rw [rpow_sub ht,rpow_one]
    refine le_trans (le_of_eq ?_) he
    field_simp
  · rw [rpow_neg_one,rpow_neg ht.le,← div_eq_mul_inv (h^2),le_div_iff₀ (by positivity : 0 < t^α)]
    refine le_trans (le_of_eq ?_) he
    field_simp

variable [FiniteDimensional ℝ E] [CompleteSpace H]

-- claim: H7-t2-1@1
/-- Theorem 2.1 in the conforming elliptic framework. The first
hypothesis on the data means u_h(0) = R_h u(0), and the second
means u_h(0) = P_h u(0). The constant C is the stationary Poisson
approximation constant, not a fractional error constant. -/
theorem spatial (g : Conforming S ι grad A P J C h)
    (r : Reference α T S u dw) (s : Semidiscrete α T A uh du)
    (ha : 0 < α) (ha' : α < 1) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    (∀ Ax, S Ax = u 0 → uh 0 = J Ax →
      ‖u t-ι (uh t)‖ ≤ (2 * K α * Gamma (1-α) + 43 * C^2) * h^2 * ‖Ax‖) ∧
    (uh 0 = P (u 0) →
      ‖u t-ι (uh t)‖ ≤ (2 * K α + spaceK α C) * (h^2 * t^(-α)) * ‖u 0‖) := by
  obtain ⟨n,τ,hn,hτ,het,hreg,hrough⟩ := fine_grid α ht.1 g.mesh
  obtain ⟨V,h₀,hstep⟩ := g.stiffness.grid ha ha' hτ (uh 0)
  have hlast := het.le.trans ht.2
  have ev : Evolution α τ T n A uh du V := ⟨ha,ha',hτ,hlast,s.cont,s.deriv,s.finite,
    s.eq,h₀,fun j _ => hstep j⟩
  have he := g.grid_to_solution r ha ha' (ev.scheme le_rfl) hτ hn hlast
  rw [het] at he
  have ht₁ := norm_add_le (u t-ι (V n)) (ι (V n)-ι (uh t))
  rw [sub_add_sub_cancel,← map_sub,ι.norm_map,norm_sub_rev (V n)] at ht₁
  have hk := K_pos ha ha'
  have hg := Gamma_pos_of_pos (sub_pos.mpr ha')
  constructor
  · intro Ax hx hAx
    have hr (e : E) : ⟪grad (ι (uh 0)),grad (ι e)⟫ = ⟪grad (u 0),grad (ι e)⟫ := by
      rw [hAx,g.ritz,hx]
    have htest (e : E) : ⟪Ax,ι e⟫ = ⟪grad (u 0),grad (ι e)⟫ := by rw [g.test,hx]
    have hv := regular g.stiffness ev htest hr hn le_rfl
    rw [het] at hv
    have hf := he.1 Ax hx (h₀.trans hAx)
    have hc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hreg (mul_pos hk hg).le) (norm_nonneg Ax)
    linarith only [hv,hf,hc,ht₁]
  · intro hp
    have hp' (e : E) : ⟪uh 0,e⟫ = ⟪u 0,ι e⟫ := by rw [hp,g.project]
    have hv := rough g.stiffness ev hp' hn le_rfl
    rw [het] at hv
    have hf := he.2 (h₀.trans hp)
    have hc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrough hk.le) (norm_nonneg (u 0))
    linarith only [hv,hf,hc,ht₁]

#print axioms spatial

end NonLocalLib.Application.H7Continue
