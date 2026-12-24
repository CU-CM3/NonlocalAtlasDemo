module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Radial energy and frequency

Use a fixed angular real inner product space. A surface density of degree `d`
is absorbed into the two profiles by multiplying each by `r^(d/2)`.
The mass and the flux therefore still use the surface measure at radius `r`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Frequency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial frequency at positive surface mass. -/
def ratio (H D : ℝ → ℝ) (r : ℝ) : ℝ := r * D r / H r

/-- Pointwise radial identities. The defect `e` measures lower-order contributions to
the derivative of the flux. No derivative of the normal trace itself is required. -/
structure RadialAt (d : ℝ) (H D e : ℝ → ℝ) (U V : ℝ → E) (r : ℝ) : Prop where
  radius : 0 < r
  pos : 0 < H r
  mass : H r = ‖U r‖ ^ 2
  flux : D r = ⟪U r, V r⟫
  dMass : HasDerivAt H (d / r * H r + 2 * D r) r
  dFlux : HasDerivAt D ((d - 1) / r * D r + 2 * ‖V r‖ ^ 2 - e r) r

variable {d r R c : ℝ} {H D e : ℝ → ℝ} {U V : ℝ → E}

/-- The first variation is an exact squared residual plus a signed error. -/
theorem RadialAt.derivative (h : RadialAt d H D e U V r) :
    HasDerivAt (ratio H D)
      (2 * r / H r * ‖V r - (D r / H r) • U r‖ ^ 2 - r * e r / H r) r := by
  have hr := h.radius
  have hp := h.pos
  convert ((hasDerivAt_id' r).mul h.dFlux).div h.dMass hp.ne' using 1
  · rfl
  simp only [Pi.mul_apply]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm (U r) (V r), ← h.flux, ← h.mass]
  field_simp
  ring

/-- Derivative criterion that works also on closed subintervals. -/
theorem increasing {s : Set ℝ} {f : ℝ → ℝ} (hs : Convex ℝ s)
    (h : ∀ r ∈ s, ∃ v, HasDerivAt f v r ∧ 0 ≤ v) : MonotoneOn f s := by
  apply monotoneOn_of_deriv_nonneg hs
  · intro x hx
    obtain ⟨v, hv, _⟩ := h x hx
    exact hv.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨v, hv, _⟩ := h x (interior_subset hx)
    exact hv.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨v, hv, hv0⟩ := h x (interior_subset hx)
    exact hv.deriv.symm ▸ hv0

/-- No strict positivity of the flux is needed, in particular zero energy is allowed. -/
theorem monotone (h : ∀ r ∈ Ioo 0 R, RadialAt d H D 0 U V r) :
    MonotoneOn (ratio H D) (Ioo 0 R) := by
  apply increasing (convex_Ioo _ _)
  intro r hr
  have j := h r hr
  refine ⟨_, j.derivative, ?_⟩
  simp only [Pi.zero_apply, mul_zero, zero_div, sub_zero]
  have := j.radius
  have := j.pos
  positivity

/-- Equality in the frequency formula forces the normal trace to equal the radial
multiple of the trace. Conversely that identity gives the exact constant frequency. -/
theorem constant_iff_normal (h : ∀ r ∈ Ioo 0 R, RadialAt d H D 0 U V r) :
    EqOn (ratio H D) (fun _ => c) (Ioo 0 R) ↔
      ∀ r ∈ Ioo 0 R, V r = (c / r) • U r := by
  constructor
  · intro hc r hr
    have j := h r hr
    have hp := j.pos
    have h0 := j.radius
    have hder : HasDerivAt (ratio H D) 0 r :=
      (hasDerivAt_const r c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun _ hx => hc hx)
    have he := j.derivative.unique hder
    simp only [Pi.zero_apply, mul_zero, zero_div, sub_zero] at he
    have hsq := (mul_eq_zero.mp he).resolve_left (by positivity)
    have hv : V r = (D r / H r) • U r :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rw [← show ratio H D r = c from hc hr, ratio, hv]
    congr 1
    field_simp
  · intro hv r hr
    have j := h r hr
    have hp := j.pos
    have h0 := j.radius
    change r * D r / H r = c
    rw [j.flux, hv r hr, real_inner_smul_right, real_inner_self_eq_norm_sq, ← j.mass]
    field_simp

/-- Constancy of a profile on a convex set from a vanishing vector derivative. -/
theorem equal_of_zero {s : Set ℝ} {W : ℝ → E} {x y : ℝ} (hs : Convex ℝ s)
    (h : ∀ r ∈ s, HasDerivAt W 0 r) (hx : x ∈ s) (hy : y ∈ s) : W y = W x := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : E)) (C := 0) (fun r hr => (h r hr).hasDerivWithinAt)
    (by simp) hs hx hy
  simpa [sub_eq_zero] using he

/-- The profile is homogeneous of degree `c` after the surface factor is removed.
Differentiability of the trace as an angular vector is an explicit hypothesis. -/
theorem constant_iff_homogeneous (h : ∀ r ∈ Ioo 0 R, RadialAt d H D 0 U V r)
    (hu : ∀ r ∈ Ioo 0 R, HasDerivAt U (V r + (d / (2 * r)) • U r) r) :
    EqOn (ratio H D) (fun _ => c) (Ioo 0 R) ↔
      ∀ x ∈ Ioo 0 R, ∀ y ∈ Ioo 0 R,
        y ^ (-(c + d / 2)) • U y = x ^ (-(c + d / 2)) • U x := by
  rw [constant_iff_normal h]
  let p := -(c + d / 2)
  let W := fun t : ℝ => t ^ p • U t
  have hw (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt W (r ^ p • (V r - (c / r) • U r)) r := by
    have h0 := hr.1
    convert (Real.hasDerivAt_rpow_const (p := p) (Or.inl h0.ne')).smul (hu r hr) using 1
    rw [Real.rpow_sub_one h0.ne', smul_add, smul_sub, smul_smul, smul_smul,
      add_assoc, ← add_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    dsimp [p]
    field_simp
    ring
  constructor
  · intro hv x hx y hy
    apply equal_of_zero (W := W) (convex_Ioo _ _) _ hx hy
    intro r hr
    simpa [hv r hr] using hw r hr
  · intro he r hr
    have hder : HasDerivAt W 0 r :=
      (hasDerivAt_const r (W r)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun y hy => he r hr y hy)
    have hp : 0 < r ^ p := Real.rpow_pos_of_pos hr.1 _
    exact sub_eq_zero.mp ((smul_eq_zero.mp ((hw r hr).unique hder)).resolve_left hp.ne')

end NonLocalLib.Kernel.Frequency
