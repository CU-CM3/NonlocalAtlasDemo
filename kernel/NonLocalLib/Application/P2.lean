module

public import NonLocalLib.Kernel.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# P2 · State-based peridynamics at a fixed time

Silling, Epton, Weckner, Xu and Askari, Journal of Elasticity 88 (2007).
Here μ is the body measure, T x y is the state at x evaluated on the
reference bond y − x, and Y is the current position. All proofs work
at each fixed time at which the hypotheses hold.
-/

@[expose] public section

open MeasureTheory Function
open NonLocalLib.Kernel.Interaction NonLocalLib.Kernel.EdgeKernel

noncomputable section

namespace NonLocalLib.Application.P2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {H : X → Set X} {T : X → X → Vec3} {b a Y : X → Vec3} {ρ : X → ℝ}

/-- The local equation of motion (28) integrated against the body measure
in the second variable, with the original neighborhood H x retained. -/
def Motion (μ : Measure X) (H : X → Set X) (T : X → X → Vec3)
    (ρ : X → ℝ) (a b : X → Vec3) : Prop :=
  ∀ᵐ x ∂μ, ρ x • a x = net (μ.restrict (H x)) (directed T) x + b x

omit [SFinite μ] in
theorem Motion.ambient (hm : Motion μ H T ρ a b)
    (hs : ∀ x y, x ∈ H y ↔ y ∈ H x) (hz : ∀ x y, y ∉ H x → T x y = 0) :
    ∀ᵐ x ∂μ, ρ x • a x = net μ (directed T) x + b x := by
  filter_upwards [hm] with x hx
  rwa [directed_restrict hs hz] at hx

-- claim: P2-result-2@1
/-- Proposition 7.1, p. 160. The local equation (28) implies the integrated
linear momentum identity (31) at each fixed time. This proof uses a symmetric
neighborhood, zero extension of the state outside it, and Bochner integrability
of the force difference and body force. It does not derive these assumptions
or a differentiation-under-the-time-integral theorem. -/
theorem linearMomentum (hm : Motion μ H T ρ a b)
    (hs : ∀ x y, x ∈ H y ↔ y ∈ H x) (hz : ∀ x y, y ∉ H x → T x y = 0)
    (hi : Integrable (uncurry (directed T)) (μ.prod μ)) (hb : Integrable b μ) :
    (∫ x, ρ x • a x ∂μ) = ∫ x, b x ∂μ := by
  have hn : Integrable (net μ (directed T)) μ := hi.integral_prod_left
  rw [integral_congr_ae (hm.ambient hs hz), integral_add hn hb,
    net_zero (directed_skew T) hi, zero_add]

#print axioms linearMomentum

/-- The torque of the internal force equals minus the integrated bond moment.
This is the sign in (42) for bonds directed from x to y. -/
theorem torque (hm : Motion μ H T ρ a b)
    (hs : ∀ x y, x ∈ H y ↔ y ∈ H x) (hz : ∀ x y, y ∉ H x → T x y = 0)
    (hi : Integrable (uncurry (directed T)) (μ.prod μ))
    (hl : Integrable (fun z : X × X => crossLeft (Y z.1) (T z.1 z.2)) (μ.prod μ))
    (hr : Integrable (fun z : X × X => crossLeft (Y z.2) (T z.1 z.2)) (μ.prod μ)) :
    (∫ x, crossLeft (Y x) (ρ x • a x - b x) ∂μ) =
      -(∫ x, ∫ y in H x, crossLeft (Y y - Y x) (T x y) ∂μ ∂μ) := by
  let L := fun x => (crossLeft (Y x)).toContinuousLinearMap
  calc
    _ = ∫ x, L x (net μ (directed T) x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hm.ambient hs hz] with x hx
      rw [hx, add_sub_cancel_right]
      rfl
    _ = ∫ z : X × X, crossLeft (Y z.1) (T z.1 z.2) -
        crossLeft (Y z.2) (T z.1 z.2) ∂μ.prod μ :=
      tested_exchange (T := L) hi hl hr
    _ = _ := by
      rw [integral_prod (fun z : X × X => crossLeft (Y z.1) (T z.1 z.2) -
        crossLeft (Y z.2) (T z.1 z.2)) (hl.sub hr), ← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      have hzero : ∀ y ∉ H x, crossLeft (Y y - Y x) (T x y) = 0 := by
        intro y hy
        rw [hz x y hy, map_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_neg]
      apply integral_congr_ae
      filter_upwards with y
      rw [crossLeft_sub, neg_sub]

-- claim: P2-result-3@1
/-- Propositions 8.1–8.2, pp. 162–164. At a fixed time, zero integrated
bond moment at almost every point or an ordinary force parallel to the
deformed bond implies (34). This uses the motion equation, symmetric
neighborhoods, zero extension and explicit product integrability for both
torque terms. It does not construct a constitutive law or a motion. -/
theorem angularMomentum (hm : Motion μ H T ρ a b)
    (hs : ∀ x y, x ∈ H y ↔ y ∈ H x) (hz : ∀ x y, y ∉ H x → T x y = 0)
    (hi : Integrable (uncurry (directed T)) (μ.prod μ))
    (hl : Integrable (fun z : X × X => crossLeft (Y z.1) (T z.1 z.2)) (μ.prod μ))
    (hr : Integrable (fun z : X × X => crossLeft (Y z.2) (T z.1 z.2)) (μ.prod μ))
    (h : (∀ᵐ x ∂μ, (∫ y in H x, crossLeft (Y y - Y x) (T x y) ∂μ) = 0) ∨
      ∃ t : X → X → ℝ, ∀ x y, T x y = t x y • (‖Y y - Y x‖⁻¹ • (Y y - Y x))) :
    (∫ x, crossLeft (Y x) (ρ x • a x - b x) ∂μ) = 0 := by
  rw [torque hm hs hz hi hl hr, neg_eq_zero]
  rcases h with hlocal | ⟨t, ht⟩
  · exact (integral_congr_ae hlocal).trans (integral_zero _ _)
  · simp only [ht, map_smul, crossLeft_self, smul_zero, integral_zero]

#print axioms angularMomentum

end NonLocalLib.Application.P2
