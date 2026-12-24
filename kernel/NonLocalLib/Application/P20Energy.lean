module

public import NonLocalLib.Application.P20
public import NonLocalLib.Kernel.PIMPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P20Energy
open NonLocalLib.Application.P20 Set
open scoped RealInnerProductSpace

-- claim: P20-t2@2
/-- The convex-concave case in (33), (166)–(169). From the sampled
force error control and differential energy identity derive an L²
energy bound with the actual terminal integration time. The force
error estimate from the constitutive law remains an input. -/
theorem boundedError {d : ℕ} {D : Set (Space d)}
    {v b σ : ℝ → P20.Field D} {E : ℝ → ℝ} {t ε C : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) (hC : 0 ≤ C)
    (hv : ContinuousOn v (Icc 0 t)) (hb : ContinuousOn b (Icc 0 t))
    (hc : ContinuousOn σ (Icc 0 t))
    (hr : ∀ s ∈ Icc 0 t, ‖σ s‖ ≤ C / ε ^ 2)
    (hk : ∀ s ∈ Icc 0 t, ‖v s‖^2 ≤ 2 * E s)
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt E ⟪b s + σ s, v s⟫ (Icc 0 t) s) :
    E t ≤ (√(E 0) + t*C / ε ^ 2 + ∫ s in (0 : ℝ)..t, ‖b s‖)^2 := by
  rw [mul_div_assoc]
  exact NonLocalLib.Kernel.PIMPower.withError ⟨ht, le_rfl⟩ (by positivity) hv hb hc hr hk hd
#print axioms boundedError

/-- From the product bound (170) and both controls (171), preserve
the constants of (172) using two translated squares. -/
theorem production {E b u v A B : ℝ} (hA : 0 ≤ A)
    (hu : u^2 ≤ 2*E) (hv : v^2 ≤ 2*E) :
    (b + B)*v + (A+1)*u*v ≤ B^2 + b^2 + 3*(A+1)*E := by
  have hp : 0 ≤ E := by linarith only [hu, sq_nonneg u]
  have hq : u*v ≤ 2*E := by linarith only [sq_nonneg (u-v), hu, hv]
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ A+1 by positivity),
    mul_nonneg hA hp, sq_nonneg (b-v/2), sq_nonneg (B-v/2), hv]

-- claim: P20-t2@2
/-- The quadratic case of Theorem 2. Assuming the scalar production
estimate (170) with reconstructed L² norms and (171), derive (172)
and integrate to (173), which uses t as the upper limit. The separate
force estimate and construction of the augmented energy are not proved. -/
theorem quadratic {d : ℕ} {D : Set (Space d)} {u v b : ℝ → P20.Field D}
    {E R : ℝ → ℝ} {t ε C₁ C₂ : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (hC : 0 ≤ C₂)
    (hb : ContinuousOn b (Icc 0 t)) (hc : ContinuousOn R (Icc 0 t))
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt E (R s) (Icc 0 t) s)
    (hu : ∀ s ∈ Icc 0 t, ‖u s‖^2 ≤ 2 * E s)
    (hv : ∀ s ∈ Icc 0 t, ‖v s‖^2 ≤ 2 * E s)
    (hr : ∀ s ∈ Icc 0 t, R s ≤ (‖b s‖ + C₁ / ε^2) * ‖v s‖ +
      (C₂ / ε^2 + 1) * ‖u s‖ * ‖v s‖) :
    E t ≤ Real.exp (3*(C₂/ε^2+1)*t) * (E 0 +
      ∫ s in (0 : ℝ)..t, (C₁^2/ε^4 + ‖b s‖^2) * Real.exp (-(3*(C₂/ε^2+1)*s))) := by
  let k := 3*(C₂/ε^2+1)
  let w (s : ℝ) := Real.exp (-(k*s))
  let g (s : ℝ) := C₁^2/ε^4 + ‖b s‖^2
  let q (s : ℝ) := R s*w s + E s*(w s*(-k))
  have hw (s : ℝ) : HasDerivAt w (w s*(-k)) s := by
    simpa [w] using ((hasDerivAt_id' s).const_mul k).neg.exp
  have hq (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun r => E r*w r) (q s) (Icc 0 t) s :=
    (hd s hs).mul (hw s).hasDerivWithinAt
  have ec : ContinuousOn E (Icc 0 t) := fun s hs => (hd s hs).continuousWithinAt
  have wc : ContinuousOn w (Icc 0 t) := fun s _ => (hw s).continuousAt.continuousWithinAt
  have gc : ContinuousOn g (Icc 0 t) := continuousOn_const.add (hb.norm.pow 2)
  have qc : ContinuousOn q (Icc 0 t) :=
    (hc.mul wc).add (ec.mul (wc.mul continuousOn_const))
  have iq : IntervalIntegrable q MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  have iw : IntervalIntegrable (fun s => g s * w s) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact gc.mul wc
  have ie := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (show ContinuousOn (fun s => E s * w s) (Icc 0 t) from ec.mul wc)
    (fun s hs => (hq s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) iq
  have ib : (∫ s in (0 : ℝ)..t, q s) ≤ ∫ s in (0 : ℝ)..t, g s * w s := by
    apply intervalIntegral.integral_mono_on ht iq iw
    intro s hs
    have ep : R s ≤ g s + k * E s := by
      have h := (hr s hs).trans
        (production (by positivity : 0 ≤ C₂/ε^2) (hu s hs) (hv s hs))
      rw [div_pow, ← pow_mul] at h
      exact h
    unfold q
    linarith only [mul_le_mul_of_nonneg_right ep (show 0 ≤ w s from (Real.exp_pos _).le)]
  rw [ie, show w 0 = 1 by simp [w], mul_one] at ib
  change E t ≤ Real.exp (k*t) * (E 0 + ∫ s in (0 : ℝ)..t, g s * w s)
  rw [mul_comm (Real.exp _), ← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  exact (sub_le_iff_le_add.mp ib).trans_eq (add_comm _ _)
#print axioms quadratic

end NonLocalLib.Application.P20Energy
