module

public import NonLocalLib.Kernel.DiscreteComparison
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-!
# Dirichlet solvability with summable jumps

Only the set of free nodes is finite. Jump rows may have infinite
support, and exterior data need only give summable jumps at free nodes.
A strict comparison barrier makes the finite-dimensional restriction
injective and hence surjective.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.DiscreteComparison

variable {X J : Type*} [DecidableEq X] {s : Finset X}
  {w : X → J → ℝ} {next : X → J → X} {q f g u v b : X → ℝ} {x : X}

def Solves (s : Finset X) (w : X → J → ℝ) (next : X → J → X) (q f g u : X → ℝ) : Prop :=
  (∀ x ∈ s, Summable (jump w next u x) ∧ op w next q u x = f x) ∧
    ∀ x ∉ s, u x = g x

def pad (s : Finset X) (a : s → ℝ) (x : X) : ℝ :=
  if hx : x ∈ s then a ⟨x,hx⟩ else 0

theorem pad_supported (a : s → ℝ) : extend s (pad s a) = pad s a :=
  extend_eq fun y hy => by simp [pad, hy]

theorem pad_summable (hw : Summable (w x)) (a : s → ℝ) :
    Summable (jump w next (pad s a) x) := by
  simpa only [pad_supported] using summableExtend (next := next) hw (pad s a) s

omit [DecidableEq X] in
theorem jump_sub_summable (hu : Summable (jump w next u x))
    (hv : Summable (jump w next v x)) :
    Summable (jump w next (fun y => u y - v y) x) := by
  have h : jump w next (fun y => u y - v y) x =
      fun j => jump w next u x j - jump w next v x j := by
    funext j
    simp only [jump]
    ring
  rw [h]
  exact hu.sub hv

def interiorMap (next : X → J → X) (q : X → ℝ)
    (hw : ∀ x ∈ s, Summable (w x)) : (s → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun a y := op w next q (pad s a) y
  map_add' a c := by
    funext y
    have h := op_sub (q := q) (next := next)
      (pad_summable (hw _ y.2) (a+c)) (pad_summable (hw _ y.2) c)
    have he : (fun x => pad s (a+c) x - pad s c x) = pad s a := by
      funext x
      by_cases hx : x ∈ s <;> simp [pad, hx]
    rw [he] at h
    exact sub_eq_iff_eq_add.mp h.symm
  map_smul' r a := by
    funext y
    have h := restricted_scale s w next q (pad s a) r y
    have he : (fun x => r * pad s a x) = pad s (r • a) := by
      funext x
      by_cases hx : x ∈ s <;> simp [pad, hx]
    rw [he, restricted, pad_supported, restricted, pad_supported] at h
    exact h

variable (hw : ∀ x ∈ s, Summable (w x))
  (hpos : ∀ x ∈ s, ∀ j, 0 ≤ w x j)
  (hb : ∀ x ∈ s, 0 < b x) (hstrict : ∀ x ∈ s, 0 < restricted s w next q b x)
include hw hpos hb hstrict

theorem interior_injective : Function.Injective (interiorMap next q hw) := by
  intro a c h
  have he (y) (hy : y ∈ s) :
      restricted s w next q (pad s a) y = restricted s w next q (pad s c) y := by
    rw [restricted, pad_supported, restricted, pad_supported]
    exact congrFun h ⟨y,hy⟩
  have hp : pad s a = pad s c := le_antisymm
    (compare hw hpos hb hstrict _ _ (fun y hy => (he y hy).le)
      (fun y hy => by simp [pad, hy]))
    (compare hw hpos hb hstrict _ _ (fun y hy => (he y hy).ge)
      (fun y hy => by simp [pad, hy]))
  funext y
  simpa [pad, y.2] using congrFun hp y

/-- Existence and uniqueness for an inhomogeneous source and prescribed
exterior values. The free-node values of the exterior lift g may be
chosen arbitrarily subject to jump summability. -/
theorem dirichlet (f g : X → ℝ) (hg : ∀ y ∈ s, Summable (jump w next g y)) :
    ∃! u, Solves s w next q f g u := by
  obtain ⟨a, ha⟩ := LinearMap.surjective_of_injective (interior_injective hw hpos hb hstrict)
    (fun y : s => op w next q g y - f y)
  let u := fun y => g y - pad s a y
  have hu : Solves s w next q f g u := by
    constructor
    · intro y hy
      have hp := pad_summable (next := next) (hw y hy) a
      refine ⟨jump_sub_summable (hg y hy) hp, ?_⟩
      have he : op w next q (pad s a) y = op w next q g y - f y := congrFun ha ⟨y,hy⟩
      unfold u
      rw [op_sub (hg y hy) hp, he, sub_sub_cancel]
    · intro y hy
      simp [u, pad, hy]
  refine ⟨u, hu, ?_⟩
  intro v hv
  let c : s → ℝ := fun y => v y - u y
  have hp : pad s c = fun y => v y - u y := by
    funext y
    by_cases hy : y ∈ s
    · simp [pad, hy, c]
    · simp [pad, hy, hv.2 _ hy, hu.2 _ hy]
  have hz : interiorMap next q hw c = 0 := by
    funext y
    change op w next q (pad s c) y = 0
    rw [hp, op_sub (hv.1 _ y.2).1 (hu.1 _ y.2).1, (hv.1 _ y.2).2, (hu.1 _ y.2).2, sub_self]
  have hc := interior_injective hw hpos hb hstrict
    (hz.trans (map_zero (interiorMap next q hw)).symm)
  funext y
  apply sub_eq_zero.mp
  change (fun z => v z - u z) y = 0
  rw [← hp, hc]
  simp [pad]

end NonLocalLib.Kernel.DiscreteComparison
