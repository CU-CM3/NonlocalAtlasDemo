module

public import NonLocalLib.Application.E6BaySolutions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The critical threshold and all admissible exponents, including infinity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral Module E6Continue.Entropy
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {U : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    {J : Resolver (volume.restrict Ω)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
    {V : ℝ → chamber volume Ω hσ} {a b t ε : ℝ}

variable {P F G W : chamber volume Ω hσ} {u v y g f : Lp ℝ 1 (volume.restrict Ω)}
local notation "H₀" => chamber volume Ω hσ

variable {x : Lp ℝ 1 (volume.restrict Ω)}

variable {W₀ : Curve (chamber volume Ω hσ)} {hm : 0 < m}
  {q : ℝ≥0 → bounded (volume.restrict Ω)}

omit [Nontrivial E] in
theorem admissible_power {p : ℝ≥0∞}
    (hp : ENNReal.ofReal ((1-m)*(finrank ℝ E : ℝ)/σ) < p)
    (hi : MemLp (⇑f) p (volume.restrict Ω)) :
    Admissible (volume.restrict Ω) m σ f := by
  intro _
  let q := (1-m)*(finrank ℝ E : ℝ)/σ
  by_cases ht : p = ⊤
  · subst p
    let u : bounded (volume.restrict Ω) := ⟨f,hi⟩
    refine ⟨max 1 (q+1),(lt_add_one q).trans_le (le_max_right _ _),?_⟩
    exact E6StepIteration.initial_finite (le_max_left _ _) u
  have h0 : p ≠ 0 := (lt_of_le_of_lt bot_le hp).ne'
  have hq : q < p.toReal := by
    rcases le_or_gt 0 q with h|h
    · have he : (ENNReal.ofReal q).toReal < p.toReal :=
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ht).mpr hp
      rwa [ENNReal.toReal_ofReal h] at he
    exact h.trans_le ENNReal.toReal_nonneg
  refine ⟨p.toReal,hq,?_⟩
  simpa only [Real.norm_eq_abs] using hi.integrable_norm_rpow h0 ht

theorem initial_power (hb : Bornology.IsBounded Ω) (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hm : 0 < m) (hc : m ≤ max ((finrank ℝ E:ℝ)-σ) 0 / (finrank ℝ E:ℝ))
    {p : ℝ≥0∞} (hp : ENNReal.ofReal ((1-m)*(finrank ℝ E:ℝ)/σ) < p)
    {g : E → ℝ} (hg : MemLp g p (volume.restrict Ω)) :
    ∃ f : State₀, (⇑f =ᵐ[ν₀] g) ∧ Admissible (volume.restrict Ω) m σ f := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hN : 0 < (finrank ℝ E : ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hx := (le_div_iff₀ hN).mp hc
  have h1 : 1 ≤ ENNReal.ofReal ((1-m)*(finrank ℝ E:ℝ)/σ) := by
    rw [ENNReal.one_le_ofReal,le_div_iff₀ hσ.1]
    rcases le_max_iff.mp hx with h|h
    · linarith only [h]
    · exact (not_lt.mpr h (mul_pos hm hN)).elim
  have h := hg.mono_exponent (h1.trans hp.le)
  exact ⟨h.toLp g,h.coeFn_toLp,admissible_power hp (hg.ae_eq h.coeFn_toLp.symm)⟩

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
