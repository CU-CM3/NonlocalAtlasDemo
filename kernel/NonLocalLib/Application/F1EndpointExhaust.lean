module

public import NonLocalLib.Application.F1EndpointSumPower
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An almost everywhere exhaustion, without boundedness of f
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {b₀ : ℝ}
variable {u : ℕ → ℝ}
open Finset

theorem Levels.cover (h : Levels μ f u) (hf : Measurable f) :
    AECover μ atTop (fun n => {x | f x ≤ u n}) := by
  have e : ∀ᵐ x ∂μ, ∃ n, f x ≤ u n := by
    rw [ae_iff,← measureReal_eq_zero_iff]
    have m : Tendsto mass atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    apply le_antisymm _ measureReal_nonneg
    apply ge_of_tendsto m
    apply Eventually.of_forall
    intro n
    have c : {x | ¬∃ k, f x ≤ u k} ⊆ {x | u n < f x} :=
      fun x hx => lt_of_not_ge fun e => hx ⟨n,e⟩
    exact (measureReal_mono c).trans ((h.upper n).trans
      (half_le_self (mass_pos n).le))
  refine ⟨e.mono ?_,fun _ => measurableSet_le hf measurable_const⟩
  rintro x ⟨i,hi⟩
  exact (eventually_ge_atTop i).mono (fun _ hj => hi.trans (h.mono hj))

def above (q a : ℝ) (f : X → ℝ) (x : X) := (max (f x-a) 0)^q

def roof (q : ℝ) (f : X → ℝ) (u : ℕ → ℝ) (k : ℕ) :=
  {x | u k < f x}.indicator (fun _ => (u (k+1)-u 0)^q)

omit [MeasurableSpace X] in
theorem roof_nn (h : Monotone u) (q : ℝ) (f : X → ℝ) (x : X) (k : ℕ) :
    0 ≤ roof q f u k x :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (sub_nonneg.mpr (h (Nat.zero_le _))) _) _

omit [MeasurableSpace X] in
theorem roof_bound (h : Monotone u) (hq : 0 < q) (x : X) (n : ℕ) (hx : f x ≤ u n) :
    above q (u 0) f x ≤ ∑ i ∈ range n, roof q f u i x := by
  induction n with
  | zero => simp [above,max_eq_right (sub_nonpos.mpr hx),Real.zero_rpow hq.ne']
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hy : f x ≤ u n
    · exact (ih hy).trans (le_add_of_nonneg_right (roof_nn h q f x n))
    apply le_add_of_nonneg_of_le (sum_nonneg fun i _ => roof_nn h q f x i)
    rw [roof,indicator_of_mem (show x ∈ {x | u n < f x} from lt_of_not_ge hy)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (sub_le_sub_right hx _)
      (sub_nonneg.mpr (h (Nat.zero_le _)))) hq.le

end NonLocalLib.Application.F1.Endpoint
