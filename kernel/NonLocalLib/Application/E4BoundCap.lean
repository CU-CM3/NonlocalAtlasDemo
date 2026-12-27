module

public import NonLocalLib.Application.E4BoundLayer
public import NonLocalLib.Application.E6ContinueEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Passing the geometric layer bound to the full source term
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {u w f v : X → ℝ}
variable {S T : Set X}

variable {T₀ L : ℕ → ℝ}

theorem count_exhaust [IsFiniteMeasure ν] (hm : Monotone T₀)
    (h : Tendsto L atTop (𝓝 0)) (hb : ∀ i, count ν v (T₀ i) ≤ L i) :
    ∀ᵐ x ∂ν, ∀ᶠ i in atTop, v x ≤ T₀ i := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto h (Eventually.of_forall ?_)) ENNReal.toReal_nonneg
  intro i
  refine le_trans (measureReal_mono ?_) (hb i)
  intro x hx
  exact lt_of_not_ge (fun he => hx ((eventually_ge_atTop i).mono fun j hj =>
    he.trans (hm hj)))

theorem Source.sum_layers [IsFiniteMeasure ν] (hf : Source ν b F f)
    (hfm : Measurable f) (hv : Measurable v) (hw : Measurable w)
    (hn : ∀ x, 0 ≤ w x) (hle : ∀ x, w x ≤ v x) (h₀ : T₀ 0 = 0) (hm : Monotone T₀)
    (hL : Tendsto L atTop (𝓝 0)) (hb : ∀ i, count ν v (T₀ i) ≤ L i)
    (ha : 0 ≤ A) (hq : 0 ≤ q) (hl : q < 1)
    (h : ∀ i, F * count ν v (T₀ i)^(1-b) * (T₀ (i+1)-T₀ i) ≤ A*q^i) :
    Integrable (fun x => |f x| * w x) ν ∧ (∫ x, |f x| * w x ∂ν) ≤ A*(1-q)⁻¹ := by
  have ht (i : ℕ) : 0 ≤ T₀ i := h₀.symm.trans_le (hm (Nat.zero_le i))
  let J (i : ℕ) := ∫ x, cap f w (T₀ i) x ∂ν
  have hJ (i : ℕ) : J i ≤ A * ∑ j ∈ Finset.range i, q^j := by
    induction i with
    | zero =>
      have he : ∀ x, min (w x) 0 = 0 := fun x => min_eq_right (hn x)
      simp [J,h₀,cap,he]
    | succ i ih =>
      have he := hf.layer hv hw hn hle (ht i)
        (sub_nonneg.mpr (hm (Nat.le_succ i)))
      rw [add_sub_cancel] at he
      rw [Finset.sum_range_succ,mul_add]
      exact he.trans (add_le_add ih (h i))
  have hu (i : ℕ) : J i ≤ A*(1-q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hl]
    exact (hJ i).trans (mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hq hl).sum_le_tsum _ (fun j _ => pow_nonneg hq j)) ha)
  refine E6Continue.bounded_ae (f := fun i => cap f w (T₀ i)) (fun i => cap_int hf.finite hw hn (ht i))
    (fun i x => mul_nonneg (abs_nonneg _) (le_min (hn _) (ht i))) hu
    tendsto_const_nhds (show Measurable (fun x => |f x| * w x) by fun_prop) ?_
  filter_upwards [count_exhaust hm hL hb] with x hx
  refine tendsto_const_nhds.congr' (hx.mono ?_)
  intro i hi
  simp [cap,min_eq_left ((hle x).trans hi)]

end NonLocalLib.Application.E4.Bound
