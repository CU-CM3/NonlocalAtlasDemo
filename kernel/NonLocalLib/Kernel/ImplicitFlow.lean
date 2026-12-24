module

public import NonLocalLib.Kernel.OrderGap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Implicit steps with a nonlinear trace and their strong L¹ limits

The energy coefficient ρ absorbs the time step and the extension
weight. A step only requires the family of weak identities against
smooth approximations of the positive sign. No differentiability
of the inverse trace law is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.ImplicitFlow
open Real MeasureTheory SignTest OrderGap Filter

def pressure (m s : ℝ) : ℝ := max s 0 ^ m - max (-s) 0 ^ m

theorem pressure_strict {m : ℝ} (hm : 0 < m) : StrictMono (pressure m) := by
  intro x y h
  have le : max (-y) 0 ^ m ≤ max (-x) 0 ^ m :=
    rpow_le_rpow (le_max_right _ _) (max_le_max (neg_le_neg h.le) le_rfl) hm.le
  by_cases hy : 0 < y
  · have hlt : max x 0 < max y 0 := (max_lt h hy).trans_le (le_max_left _ _)
    unfold pressure
    linarith only [le,rpow_lt_rpow (le_max_right _ _) hlt hm]
  have hx := h.trans_le (le_of_not_gt hy)
  have hlt : max (-y) 0 < max (-x) 0 :=
    (max_lt (neg_lt_neg h) (neg_pos.mpr hx)).trans_le (le_max_left _ _)
  unfold pressure
  linarith only [rpow_le_rpow (le_max_right x 0) (max_le_max h.le le_rfl) hm.le,
    rpow_lt_rpow (le_max_right _ _) hlt hm]

theorem pressure_zero (m : ℝ) : pressure m 0 = 0 := by simp [pressure]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u v f g : X → ℝ} {ρ U G : Y → ℝ} {m : ℝ}

def trace (m : ℝ) (u v : X → ℝ) (x : X) := pressure m (u x) - pressure m (v x)

structure Step (μ : Measure X) (ν : Measure Y) (m : ℝ) (u v f g : X → ℝ)
    (ρ U G : Y → ℝ) : Prop where
  first : Integrable u μ
  second : Integrable v μ
  data : Integrable f μ
  other : Integrable g μ
  weight : 0 ≤ᵐ[ν] ρ
  finite : ∀ n, Integrable (dissipation ρ U G n) ν
  weak : ∀ n, (∫ y, dissipation ρ U G n y ∂ν) +
      (∫ x, (u x - v x) * smooth n (trace m u v x) ∂μ) ≤
    ∫ x, (f x - g x) * smooth n (trace m u v x) ∂μ

theorem resolvent (hm : 0 < m) (s : Step μ ν m u v f g ρ U G) :
    gap μ u v ≤ gap μ f g := by
  have c : Continuous (pressure m) :=
    ((continuous_rpow_const hm.le).comp (continuous_id.max continuous_const)).sub
      ((continuous_rpow_const hm.le).comp (continuous_id.neg.max continuous_const))
  refine contraction (s.first.sub s.second) (s.data.sub s.other)
    (w := trace m u v) (ν := ν) (ρ := ρ) (U := U) (G := G)
    ⟨(c.comp_aestronglyMeasurable s.first.aestronglyMeasurable).sub
       (c.comp_aestronglyMeasurable s.second.aestronglyMeasurable),
      ?_,s.weight,s.finite,s.weak⟩
  filter_upwards with x
  rw [trace,Pi.sub_apply,sub_pos,sub_pos,(pressure_strict hm).lt_iff_lt]

theorem comparison (hm : 0 < m) (s : Step μ ν m u v f g ρ U G) (le : f ≤ᵐ[μ] g) :
    u ≤ᵐ[μ] v :=
  OrderGap.compare s.first s.second s.data s.other (resolvent hm s) le

def Grid (μ : Measure X) (ν : Measure Y) (m : ℝ) (P Q : ℕ → X → ℝ) (N : ℕ) :=
  ∀ k, k < N → ∃ ρ U G : Y → ℝ, Step μ ν m (P (k+1)) (Q (k+1)) (P k) (Q k) ρ U G

theorem iterate {P Q : ℕ → X → ℝ} {N : ℕ}
    (hm : 0 < m) (steps : Grid μ ν m P Q N) :
    gap μ (P N) (Q N) ≤ gap μ (P 0) (Q 0) := by
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨ρ,U,G,s⟩ := steps n (Nat.lt_succ_self n)
    exact (resolvent hm s).trans (ih fun k hk => steps k (Nat.lt_succ_of_lt hk))

structure Approximation (μ : Measure X) (ν : Measure Y) (m : ℝ)
    (u v f g : X → ℝ) (P Q : ℕ → ℕ → X → ℝ) (N : ℕ → ℕ) : Prop where
  grid : ∀ n, Grid μ ν m (P n) (Q n) (N n)
  left : Approximates μ (fun n => P n (N n)) u
  right : Approximates μ (fun n => Q n (N n)) v
  datum : Approximates μ (fun n => P n 0) f
  other : Approximates μ (fun n => Q n 0) g

theorem limit {P Q : ℕ → ℕ → X → ℝ} {N : ℕ → ℕ} (hm : 0 < m)
    (h : Approximation μ ν m u v f g P Q N) :
    gap μ u v ≤ gap μ f g ∧ (f ≤ᵐ[μ] g → u ≤ᵐ[μ] v) := by
  have c := pass h.left h.right h.datum h.other fun n => iterate hm (h.grid n)
  exact ⟨c,OrderGap.compare h.left.finite h.right.finite h.datum.finite h.other.finite c⟩

end NonLocalLib.Kernel.ImplicitFlow
