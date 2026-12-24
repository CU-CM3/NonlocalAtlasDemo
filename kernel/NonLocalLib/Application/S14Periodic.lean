module

public import NonLocalLib.Application.S14
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Ring

/-!
# S14. Periodic DG dissipation
Translation on the circle of circumference L implements periodic extension.
A trial space is used only to test against the discrete state and flux, so
the calculation works for any subspace of real L², including every mesh
and polynomial degree of (3.4). No discrete shift invariance is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S14Periodic
open MeasureTheory Set

abbrev Space (L : ℝ) [Fact (0 < L)] := Lp ℝ 2 (volume : Measure (AddCircle L))

variable {L : ℝ} [Fact (0 < L)]

def shift (s : ℝ) : Space L →ₗᵢ[ℝ] Space L :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume (s : AddCircle L))

theorem shift_cancel (s : ℝ) (w : Space L) : shift s (shift (-s) w) = w := by
  change Lp.compMeasurePreserving _ (measurePreserving_add_right volume (s : AddCircle L))
    (Lp.compMeasurePreserving _ (measurePreserving_add_right volume ((-s : ℝ) : AddCircle L)) w) = w
  rw [← Lp.compMeasurePreserving_comp_apply]
  have h : (fun x : AddCircle L => x + ((-s : ℝ) : AddCircle L)) ∘
      (fun x => x + (s : AddCircle L)) = id := by
    funext x
    simp
  simp only [h, Lp.compMeasurePreserving_id_apply]

def forward (s : ℝ) (v w : Space L) : ℝ :=
  inner ℝ (shift s v - v) w / s

def backward (s : ℝ) (w v : Space L) : ℝ :=
  inner ℝ (w - shift (-s) w) v / s

/-- Lemma 4.1, first identity. Only the shifts on the ambient circle
are used. In particular a translated polynomial need not lie on the mesh. -/
theorem summation_by_parts (s : ℝ) (v w : Space L) :
    backward s w v = - forward s v w := by
  have h := (shift (L := L) s).inner_map_map v (shift (-s) w)
  rw [shift_cancel] at h
  unfold backward forward
  rw [inner_sub_left, inner_sub_left, real_inner_comm v w, real_inner_comm v (shift (-s) w), h]
  ring

variable (V : Submodule ℝ (Space L))

/-- The global DG equation (3.9) with the original weak test space.
The integrability clause makes the integral in (3.9) a genuine finite pairing. -/
def Pairing (γ : ℝ → ℝ) (δ : ℝ) (du : V) (q : ℝ → V) (v : V) : Prop :=
  IntegrableOn (fun s => s ^ 2 * γ s * backward s (q s).val v.val) (Ioc 0 δ) ∧
  inner ℝ v du = 2 * ∫ s in Ioc 0 δ, s ^ 2 * γ s * backward s (q s).val v.val

-- claim: S14-result-1@1
/-- Proposition 4.1, pp. 128–130. For any continuously evolving DG solution
on the periodic interval, (3.9) and (3.10) yield the exact energy identity
and the norm bound up to any chosen terminal time. No time discretization
or prior adjoint identity is assumed. -/
theorem stability {δ T : ℝ} (hT : 0 ≤ T) (γ : ℝ → ℝ)
    (hγ : ∀ s ∈ Ioc 0 δ, 0 ≤ γ s)
    (u du : ℝ → V) (q : ℝ → ℝ → V)
    (hc : ContinuousOn u (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt u (du t) t)
    (eq : ∀ t ∈ Ioo 0 T, ∀ v : V, Pairing V γ δ (du t) (q t) v)
    (aux : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioc 0 δ, ∀ w : V,
      forward s (u t).val w.val = inner ℝ (q t s) w) :
    (∀ t ∈ Ioo 0 T, HasDerivAt (fun s => ‖u s‖ ^ 2 / 2)
      (-2 * ∫ s in Ioc 0 δ, s ^ 2 * γ s * ‖q t s‖ ^ 2) t) ∧
      ‖u T‖ ≤ ‖u 0‖ := by
  refine S14.fluxStability hT γ hγ
    (fun s (v w : V) => forward s v.val w.val)
    (fun s (w v : V) => backward s w.val v.val)
    (fun s _ v w => summation_by_parts s v.val w.val) u du q hc hd
    (fun t ht v => (eq t ht v).2) aux ?_
  intro t ht
  apply (eq t ht (u t)).1.neg.congr_fun _ measurableSet_Ioc
  intro s hs
  simp only [Pi.neg_apply]
  rw [summation_by_parts, aux t ht s hs, real_inner_self_eq_norm_sq, mul_neg, neg_neg]
#print axioms stability

end NonLocalLib.Application.S14Periodic
