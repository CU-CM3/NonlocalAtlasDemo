module

public import NonLocalLib.Kernel.Interaction
import Mathlib.Tactic.Abel

/-!
# Exchange between regions

The abstract result allows overlapping sets and arbitrary additive outputs.
For a flux given by an integral we derive both disjoint union identities on
measurable regions directly, with the normalization at the empty region.
-/

@[expose] public section

noncomputable section

open MeasureTheory Function Set

namespace NonLocalLib.Kernel.Exchange

section Abstract

variable {X E : Type*} [AddCommGroup E] {I : Set X → Set X → E}

/-- Inclusion–exclusion in both arguments, with no convention at the empty set. -/
structure Valuation (I : Set X → Set X → E) : Prop where
  left : ∀ A B C, I (A ∪ B) C = I A C + I B C - I (A ∩ B) C
  right : ∀ A B C, I C (A ∪ B) = I C A + I C B - I C (A ∩ B)

/-- Interactions with the empty region vanish in both orientations. -/
def Normalized (I : Set X → Set X → E) : Prop :=
  ∀ C, I ∅ C = 0 ∧ I C ∅ = 0

/-- Disjoint additivity imposes no disjointness requirement on the third region. -/
def DisjointAdditive (I : Set X → Set X → E) : Prop :=
  ∀ A B C, Disjoint A B →
    I (A ∪ B) C = I A C + I B C ∧ I C (A ∪ B) = I C A + I C B

theorem Valuation.disjoint_iff (hv : Valuation I) :
    DisjointAdditive I ↔ Normalized I := by
  constructor
  · intro h C
    have hc := h ∅ ∅ C disjoint_bot_left
    simpa using hc
  · intro h A B C hd
    rw [hv.left, hv.right, disjoint_iff_inter_eq_empty.mp hd, (h C).1, (h C).2,
      sub_zero, sub_zero]
    exact ⟨rfl, rfl⟩

theorem disjoint_cancel (ha : DisjointAdditive I) (h0 : ∀ A, I A A = 0)
    {A B : Set X} (hd : Disjoint A B) : I A B + I B A = 0 := by
  have h := h0 (A ∪ B)
  rwa [(ha A B _ hd).1, (ha A B A hd).2, (ha A B B hd).2, h0, h0,
    zero_add, add_zero] at h

/-- Split both regions into their common part and their two exclusive parts.
Every remaining term cancels with its reverse. -/
theorem cancel (ha : DisjointAdditive I) (h0 : ∀ A, I A A = 0) (A B : Set X) :
    I A B + I B A = 0 := by
  let R := A ∩ B
  let P := A \ B
  let Q := B \ A
  have hpq : Disjoint P Q := disjoint_left.mpr (fun _ hx hy => hx.2 hy.1)
  have hpr : Disjoint P R := disjoint_left.mpr (fun _ hx hy => hx.2 hy.2)
  have hqr : Disjoint Q R := disjoint_left.mpr (fun _ hx hy => hx.2 hy.1)
  have hp : A = P ∪ R := by
    ext x
    simp only [P, R, mem_union, mem_sdiff, mem_inter_iff]
    tauto
  have hq : B = Q ∪ R := by
    ext x
    simp only [Q, R, mem_union, mem_sdiff, mem_inter_iff]
    tauto
  calc
    _ = (I P Q + I Q P) + (I P R + I R P) + (I Q R + I R Q) := by
      rw [hp, hq, (ha P R _ hpr).1, (ha Q R _ hqr).1,
        (ha Q R P hqr).2, (ha Q R R hqr).2, (ha P R Q hpr).2, (ha P R R hpr).2, h0]
      abel
    _ = 0 := by
      rw [disjoint_cancel ha h0 hpq, disjoint_cancel ha h0 hpr, disjoint_cancel ha h0 hqr,
        add_zero, add_zero]

end Abstract

section Integral

open Interaction

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [SFinite μ] {q : X → X → E}

/-- Total oriented flux from a region to another region. -/
def flux (μ : Measure X) (q : X → X → E) (A B : Set X) : E :=
  ∫ x in A, net (μ.restrict B) q x ∂μ

omit [SFinite μ] in
theorem flux_normalized : Normalized (flux μ q) := by
  intro C
  simp [flux, net]

theorem flux_disjoint (hq : Integrable (uncurry q) (μ.prod μ))
    {A B : Set X} (hd : Disjoint A B) (hB : MeasurableSet B) (C : Set X) :
    flux μ q (A ∪ B) C = flux μ q A C + flux μ q B C ∧
      flux μ q C (A ∪ B) = flux μ q C A + flux μ q C B := by
  have hi (S : Set X) : Integrable (net (μ.restrict S) q) μ :=
    (restrict_right hq S).integral_prod_left
  constructor
  · exact setIntegral_union hd hB (hi C).integrableOn (hi C).integrableOn
  · unfold flux
    rw [← integral_add (hi A).integrableOn (hi B).integrableOn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hq.prod_right_ae] with x hx
    exact setIntegral_union hd hB hx.integrableOn hx.integrableOn

theorem flux_cancel (hq : Integrable (uncurry q) (μ.prod μ))
    (hs : ∀ x y, q y x = -q x y) (A B : Set X) :
    flux μ q A B + flux μ q B A = 0 := by
  apply eq_neg_iff_add_eq_zero.mp
  exact exchange hs ((restrict_right hq B).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl))

end Integral

end NonLocalLib.Kernel.Exchange
