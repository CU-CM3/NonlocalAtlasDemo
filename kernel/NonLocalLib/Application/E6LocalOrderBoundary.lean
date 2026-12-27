module

public import NonLocalLib.Application.E6LocalOrderPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible region with its order-two face and explicit interior approximants
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

variable {u : bounded (volume : Measure E)}

variable {F : ℕ → Flow (bounded (volume : Measure E))} {t τ : ℝ≥0} {τs : ℕ → ℝ≥0}
    {f g : State E} {fs : ℕ → State E}

variable {Z : ℕ → domain E} {z : domain E} {p : ℝ × ℝ}

/-- On the new face, d(1-m) ≤ 2 is automatic for d ≤ 2 and m > 0.
For d > 2 it includes m = (d-2)/d. -/
def extended (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Set (ℝ × ℝ) :=
  {p | p ∈ domain E ∨ p.2 = 2 ∧ 0 < p.1 ∧ (finrank ℝ E : ℝ) * (1-p.1) ≤ 2}

def adjusted (m : ℝ) (n : ℕ) := m + 2 * (2 - orders n)

omit [MeasurableSpace E] [BorelSpace E] in
theorem adjusted_in (hm : 0 < m) (hd : (finrank ℝ E : ℝ) * (1-m) ≤ 2) (n : ℕ) :
    (adjusted m n,orders n) ∈ domain E := by
  have hσ := (orders_in n).2
  have hd' : (1:ℝ) ≤ (finrank ℝ E : ℝ) := by
    exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hp : 0 < (finrank ℝ E:ℝ) := zero_lt_one.trans_le hd'
  have hm' : 0 < adjusted m n := by unfold adjusted; linarith
  have hs : (finrank ℝ E:ℝ) - orders n < adjusted m n * (finrank ℝ E:ℝ) := by
    unfold adjusted
    nlinarith only [hd,hσ,mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr hσ.le)]
  refine ⟨hm',orders_in n,?_⟩
  split_ifs
  · exact (div_lt_iff₀ hp).mpr hs |>.le
  · exact (div_lt_iff₀ hp).mpr (max_lt hs (mul_pos hm' hp))

def interior (hm : 0 < m) (hd : (finrank ℝ E : ℝ) * (1-m) ≤ 2) (n : ℕ) : domain E :=
  ⟨_,adjusted_in hm hd n⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem interior_limit (hm : 0 < m) (hd : (finrank ℝ E : ℝ) * (1-m) ≤ 2) :
    Tendsto (fun n => (interior hm hd n).val) atTop (𝓝 (m,2)) := by
  have ha : Tendsto (adjusted m) atTop (𝓝 m) := by
    unfold adjusted
    simpa using (tendsto_const_nhds (x := m)).add
      (((tendsto_const_nhds (x := (2:ℝ))).sub orders_two).const_mul 2)
  exact ha.prodMk_nhds orders_two

theorem approach_two (hm : 0 < m) (hz : Tendsto (fun n => (Z n).val) atTop (𝓝 (m,2))) :
    Approach m 1 (fun n => (Z n).val.1) (fun n => (Z n).val.2) (fun _ => 1)
      (fun n => resolver (Z n)) :=
  ⟨hm,fun n => systems (Z n),hz.fst_nhds,hz.snd_nhds,tendsto_const_nhds⟩

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
