module

public import NonLocalLib.Application.E5ParabolicRecenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding a terminal cylinder on the implicit time grid
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable {b' t₀ t₁ α₀ ξ : ℝ}

def first (h s : ℝ) := ⌈s/h⌉₊

theorem first_bounds (hh : 0 < h) (hs : 0 ≤ s) :
    (first h s:ℝ)*h ∈ Ico s (s+h) := by
  unfold first
  refine ⟨(div_le_iff₀ hh).mp (Nat.le_ceil _),?_⟩
  have ht := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hs hh.le)) hh
  rwa [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at ht

theorem grid_slice (hh : 0 < h) (ht : s ≤ t) (hd : h ≤ s/4)
    (hi : i*h ∈ Icc (t-s/4) t) :
    ∃ n : ℕ, first h (t-s) + n = i ∧ (n:ℝ)*h ∈ Icc (s/2) s ∧
      ∀ k ≤ n, ((first h (t-s) + k : ℕ):ℝ)*h ∈ Icc (t-s) t := by
  let j := first h (t-s)
  have hf := first_bounds hh (sub_nonneg.mpr ht)
  have hj : j ≤ i := by
    unfold j first
    rw [Nat.ceil_le,div_le_iff₀ hh]
    linarith [hi.1]
  refine ⟨i-j,Nat.add_sub_of_le hj,?_,?_⟩
  · rw [Nat.cast_sub hj,sub_mul]
    unfold j
    constructor <;> linarith [hi.1,hi.2,hf.1,hf.2]
  intro k hk
  have hk' : first h (t-s)+k ≤ i := (Nat.add_le_add_left hk j).trans_eq (Nat.add_sub_of_le hj)
  constructor
  · apply hf.1.trans
    exact mul_le_mul_of_nonneg_right (by simp) hh.le
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') hh.le).trans hi.2

def Cylinder (μ : Measure E) (z : E) (p κ ε R b A t h : ℝ) (V : ℕ → E → ℝ) : Prop :=
  ∀ i : ℕ, i*h ∈ Icc (t-span p b κ R) t → Band μ z R b A ε (V i)

def Cutoffs (μ : Measure E) (c K : ℝ) : Prop :=
  ∀ R > (0:ℝ), ∀ z : E, ∃ φ, Cutoff μ c K R z φ

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem Cutoffs.nested (hw : Cutoffs μ c K) (z : E) (hr : 0 < R) :
    ∃ φ ψ, Cutoff μ c K R z φ ∧ Window μ 1 c K (R/2) z ψ := by
  obtain ⟨φ,hφ⟩ := hw R hr z
  obtain ⟨ψ,hψ⟩ := hw (2*R) (by positivity) z
  unfold Cutoff at hψ
  rw [show 2*R/4=R/2 by ring] at hψ
  exact ⟨φ,ψ,hφ,hψ⟩

end NonLocalLib.Application.E5Parabolic
