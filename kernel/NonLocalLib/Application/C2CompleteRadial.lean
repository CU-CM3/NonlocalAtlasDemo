module

public import NonLocalLib.Application.C2CompleteOperators
public import NonLocalLib.Application.C2More
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# C2 · Radial component and operator signs

Du, Gunzburger, Lehoucq and Zhou, Oxford manuscript dated
7 September 2011, PDF pp. 26–27, (5.9)–(5.12). Reflection is
applied to the sum of the two actual integrable rows. The proof
does not assume integrability of each directed term separately.
The sign identities require neither normalization nor positivity
of the radial profile.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Radial
open MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction
open NonLocalLib.Application.C2
open scoped RealInnerProductSpace

variable {n : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Precisely the two rows defining the forward operator K and
the weighted adjoint of L at a point. -/
structure Rows (K : EdgeKernel (R n) E F) (L : EdgeKernel (R n) F E)
    (ω : R n → R n → ℝ) (v : R n → E) (x : R n) : Prop where
  forward : Integrable (K.edge (liftField ω v) x)
  adjoint : Integrable (L.dualRow ω v x)

/-- If the reverse adjoint is σ times the action and the action
is odd about the base point, the weighted sum cancels. -/
theorem cancellation {K : EdgeKernel (R n) E F} {L : EdgeKernel (R n) F E}
    {ω : R n → R n → ℝ} {σ : ℝ} {v : R n → E} {x : R n}
    (H : Rows K L ω v x)
    (hdual : ∀ x y e, σ • L.adj x y e = K.act x y e)
    (hsym : ∀ x y, ω y x = ω x y)
    (heven : ∀ x z, ω x (x-z) = ω x (x+z))
    (hodd : ∀ x z e, K.act x (x-z) e = -K.act x (x+z) e) :
    K.weighted volume ω v x + σ • L.weightedDual volume ω v x = 0 := by
  have expand (y : R n) :
      K.edge (liftField ω v) x y + σ • L.dualRow ω v x y =
        ω x y • (K.act x y (v x) + K.act x y (v x)) := by
    rw [dualRow, dual, smul_comm σ, hdual, edge, liftField, liftField,
      hsym x y, map_add, map_smul, map_smul, map_sub, ← smul_add, ← smul_add]
    congr 1
    abel
  unfold weighted weightedDual point net
  have hi : Integrable (fun y => σ • L.dualRow ω v x y) := H.adjoint.smul σ
  rw [← integral_smul, ← integral_add H.forward hi]
  apply centered_zero x
  intro z
  rw [expand, expand, heven, hodd, ← neg_add, smul_neg]

theorem gradient_sign {ε : ℝ} {φ : ℝ → ℝ} {u : R n → ℝ} {x : R n}
    (H : Rows (G n) (D n) (radial ε φ) u x) :
    (G n).weighted volume (radial ε φ) u x =
      -(D n).weightedDual volume (radial ε φ) u x := by
  have h := cancellation (σ := 1) H (fun _ _ _ => by rw [one_smul]; rfl)
    (radial_symm ε φ) (radial_even ε φ) (fun p z v => by
      change v • direction p (p-z) = -(v • direction p (p+z))
      rw [direction_odd, smul_neg])
  rw [one_smul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem divergence_sign {ε : ℝ} {φ : ℝ → ℝ} {v : R n → R n} {x : R n}
    (H : Rows (D n) (G n) (radial ε φ) v x) :
    (D n).weighted volume (radial ε φ) v x =
      -(G n).weightedDual volume (radial ε φ) v x := by
  have h := cancellation (σ := 1) H (fun _ _ _ => by rw [one_smul]; rfl)
    (radial_symm ε φ) (radial_even ε φ) (fun p z e => by
      change ⟪direction p (p-z), e⟫ = -⟪direction p (p+z), e⟫
      rw [direction_odd, inner_neg_left])
  rw [one_smul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem curl_sign {ε : ℝ} {φ : ℝ → ℝ} {w : Vec3 → Vec3} {p : Vec3}
    (H : Rows C C (radial ε φ) w p) :
    C.weighted volume (radial ε φ) w p =
      C.weightedDual volume (radial ε φ) w p := by
  have h := cancellation (σ := -1) H
    (fun _ _ _ => by rw [neg_one_smul]; exact neg_neg _)
    (radial_symm ε φ) (radial_even ε φ) (fun q z e => by
      change crossLeft (direction q (q-z)) e = -crossLeft (direction q (q+z)) e
      rw [direction_odd]
      simp only [crossLeft, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_neg,
        LinearMap.neg_apply])
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

-- claim: C2-C5.2@1
/-- Corollary 5.2. The radial choices (5.9) are used in every
branch. Curl is taken in dimension three, and the first two
equalities hold in arbitrary finite dimension. -/
theorem radial_signs (ε : ℝ) (φ : ℝ → ℝ)
    (u : R n → ℝ) (v : R n → R n) (w : Vec3 → Vec3)
    (hd : ∀ x, Rows (D n) (G n) (radial ε φ) v x)
    (hg : ∀ x, Rows (G n) (D n) (radial ε φ) u x)
    (hc : ∀ p, Rows C C (radial ε φ) w p) :
    (D n).weighted volume (radial ε φ) v = -(G n).weightedDual volume (radial ε φ) v ∧
    (G n).weighted volume (radial ε φ) u = -(D n).weightedDual volume (radial ε φ) u ∧
    C.weighted volume (radial ε φ) w = C.weightedDual volume (radial ε φ) w :=
  ⟨funext (fun x => divergence_sign (hd x)), funext (fun x => gradient_sign (hg x)),
    funext (fun x => curl_sign (hc x))⟩

/-- Converting the weight times the unit direction to the radial
displacement, including the convention at zero. -/
theorem displacement (ε : ℝ) (φ : ℝ → ℝ) (x z : R n) :
    radial ε φ x (x+z) • direction x (x+z) =
      if ‖z‖ < ε then φ ‖z‖ • z else 0 := by
  rw [radial, direction, add_sub_cancel_left]
  split_ifs
  · by_cases h : z = 0
    · simp [h]
    rw [smul_smul, mul_comm ‖z‖, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),
      mul_one]
  · rw [zero_smul]

/-- The component of a radial row integral, after the translation
y=x+z and restriction to the open ball. -/
theorem translated {ε : ℝ} {φ : ℝ → ℝ} {x : R n} {f : R n → R n}
    (hf : Integrable f) (a : R n → ℝ)
    (he : ∀ y, f y = a y • (radial ε φ x y • direction x y)) (j : Fin n) :
    (∫ y, f y) j = ∫ z in Metric.ball (0 : R n) ε, a (x+z) * z j * φ ‖z‖ := by
  let p : R n →L[ℝ] ℝ := EuclideanSpace.proj j
  change p (∫ y, f y) = _
  rw [← p.integral_comp_comm hf, ← integral_add_left_eq_self _ x,
    ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with z
  change p (f (x+z)) = _
  rw [he, displacement]
  by_cases hz : ‖z‖ < ε
  · rw [ite_eq_left hz, Set.indicator_of_mem (show z ∈ Metric.ball (0 : R n) ε by simpa using hz),
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change a (x+z)*(φ ‖z‖ * z j) = _
    ring
  · rw [ite_eq_right hz, Set.indicator_of_notMem (show z ∉ Metric.ball (0 : R n) ε by simpa using hz),
      smul_zero, map_zero]

-- claim: C2-L5.1@1
/-- Lemma 5.1, (5.10a)–(5.11). The first two equalities identify
the Euclidean components with the printed ball integrals. The
third is the sign relation for every component. -/
theorem component_sign (ε : ℝ) (φ : ℝ → ℝ) (u : R n → ℝ) (x : R n)
    (H : Rows (G n) (D n) (radial ε φ) u x) (j : Fin n) :
    (G n).weighted volume (radial ε φ) u x j =
      (∫ z in Metric.ball (0 : R n) ε, (u (x+z)+u x)*z j*φ ‖z‖) ∧
    (D n).weightedDual volume (radial ε φ) u x j =
      -(∫ z in Metric.ball (0 : R n) ε, (u (x+z)-u x)*z j*φ ‖z‖) ∧
    (G n).weighted volume (radial ε φ) u x j =
      -((D n).weightedDual volume (radial ε φ) u x j) := by
  refine ⟨?_, ?_, ?_⟩
  · apply translated H.forward (fun y => u y + u x) _ j
    intro y
    change (radial ε φ x y * u x + radial ε φ y x * u y) • direction x y = _
    rw [radial_symm ε φ x y, ← mul_add, smul_smul, mul_comm _ (radial ε φ x y), add_comm]
  · have e := translated H.adjoint (fun y => u x-u y) (fun y => by
      rw [dualRow, dual_divergence, smul_comm]) j
    rw [← integral_neg]
    simp_rw [← neg_mul, neg_sub]
    exact e
  · rw [gradient_sign H]
    rfl

#print axioms radial_signs
#print axioms component_sign

end NonLocalLib.Application.C2Complete.Radial
