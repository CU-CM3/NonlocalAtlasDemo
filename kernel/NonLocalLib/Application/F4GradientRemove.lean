module

public import NonLocalLib.Application.F4GradientTranslate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, removing a controlled exterior term from signed tests

The two functions coincide in the open test region. Their patches
therefore have exactly the same difference as the original functions.
We compare their linear actions before taking the extremal supremum.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L κ a b s σ : ℝ}
  {u v f g q : Space n → ℝ} {x y z h k : Space n} {Ω : Set (Space n)}
  {K : Set (Space n → ℝ)} {W : Space n → ℝ} {I : Operator n}

variable {p : Space n → ℝ}

theorem linear_sub (hen : Envelope K W) (hp : p ∈ K)
    (hu : Datum u) (hv : Datum v) (hq : QuadAt u x) (hr : QuadAt v x) :
    linear p (u-v) x = linear p u x - linear p v x := by
  have hi := hen.integrable_member hu hq hp
  have hj := hen.integrable_member hv hr hp
  rw [linear,linear,linear,← integral_sub hi hj]
  congr 1
  ext z
  simp only [Viscosity.jump,Pi.sub_apply]
  ring

theorem linear_neg (p u : X → ℝ) (x : X) : linear p (-u) x = -linear p u x := by
  have he : Viscosity.jump (-u) x = fun z => -Viscosity.jump u x z := by
    ext z
    simp only [Viscosity.jump,Pi.neg_apply]
    ring
  simp only [linear,he,mul_neg,integral_neg]

theorem remove_upper (hen : Envelope K W) (hu : Datum u) (hv : Datum v)
    (he : EqOn u v Ω) (ht : UpperTests (plus K) u (fun _ => -(0:ℝ)) Ω)
    (hc : ∀ x ∈ Ω, ∀ p ∈ K, linear p (u-v) x ≤ D) :
    UpperTests (plus K) v (fun _ => -D) Ω := by
  intro x hx r hr hd q hq heq hh
  have hut := ht x hx r hr hd q hq (heq.trans (he hx).symm)
    (fun z hz hn => (he (hd (ball_subset_closedBall hz))).trans_lt (hh z hz hn))
  have he' : patch u q x r - patch v q x r = u-v := by
    ext z
    simp only [Pi.sub_apply,patch]
    split
    next hz => rw [he (hd (ball_subset_closedBall hz)),sub_self,sub_self]
    rfl
  have hle : plus K (patch u q x r) x ≤ plus K (patch v q x r) x + D := by
    apply csSup_le (hen.nonempty.image _)
    rintro _ ⟨p,hp,rfl⟩
    have h₁ := patch_data hu hq
    have h₂ := patch_data hv hq
    have h₃ := quad_of_smooth (patch_smooth hq hr u)
    have h₄ := quad_of_smooth (patch_smooth hq hr v)
    have hsub := linear_sub hen hp h₁ h₂ h₃ h₄
    rw [he'] at hsub
    change linear p (patch u q x r) x ≤ _
    linarith [hc x hx p hp,hen.member_le h₂ h₄ hp]
  linarith

theorem Signed.remove (h : Signed K u Ω 0) (hen : Envelope K W) (ho : IsOpen Ω)
    (hv : Datum v) (he : EqOn u v Ω)
    (hc : ∀ x ∈ Ω, ∀ p ∈ K, |linear p (u-v) x| ≤ D) : Signed K v Ω D := by
  refine ⟨hv,?_,remove_upper hen h.data hv he h.upper
    (fun x hx p hp => (abs_le.mp (hc x hx p hp)).2),?_⟩
  · intro x hx
    exact (h.continuous _ hx).congr (he.eventuallyEq_of_mem (ho.mem_nhds hx))
  refine remove_upper hen (negative_data h.data) (negative_data hv)
    (fun z hz => congrArg Neg.neg (he hz)) h.opposite ?_
  intro x hx p hp
  rw [show -u - -v = -(u-v) by abel,linear_neg]
  exact neg_le.mp (abs_le.mp (hc x hx p hp)).1

#print axioms Signed.remove

end NonLocalLib.Application.F4.Weak
