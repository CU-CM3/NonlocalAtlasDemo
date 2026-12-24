module

public import NonLocalLib.Application.P10Responses
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P10.Moments

/-!
# P10 · Boundedness and the bond-state approximation

Choose a common bound B for the two masses times their bounded
contrasts. Choose R large enough for the long range, the body diameter
and the reference short range. For the short interactions one may set
Δ to zero beyond the diameter without changing any retained term.
-/

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {Ω : Set X} {d : ℕ} {A Q B R ε : ℝ}
    {m : Measure X} [Measure.IsAddRightInvariant m] [SigmaFinite m]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

structure Scales (Ω : Set X) (d : ℕ) (A Q B R ε : ℝ) where
  coefficients : Material X A Q
  long : Layer Ω d B R
  short : Layer Ω d B (min R (ε * R))

namespace Scales

variable (K : Scales Ω d A Q B R ε)

/-- The explicit coefficient bound used in the state terms. -/
theorem moduli {c L : ℝ} (hc : 0 < c) (ha : 0 ≤ A) (hl : 0 ≤ L) (D : ℝ)
    {m α k : ℝ} (hm : c ≤ m) (hα : |α| ≤ A) (hk : |k| ≤ L) :
    |D^2*k/m^2 - α/m| ≤ D^2*L/c^2 + A/c := by
  have hp := hc.trans_le hm
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg D), abs_of_nonneg (sq_nonneg m),
    abs_div, abs_of_pos hp]
  exact add_le_add (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hk (sq_nonneg D))
    (by positivity) (pow_le_pow_left₀ hc.le hm 2)) (div_le_div₀ ha hα hc hm)

def totalBound (A Q B R : ℝ) := 16*B*A + (8*B*Q*R)*(8*B*R)

def Represents (U V : Operators Ω m p d) :=
  U.Represents K.coefficients K.long ∧ V.Represents K.coefficients K.short

theorem pair (m : Measure X) [Measure.IsAddRightInvariant m] [SigmaFinite m]
    (hp : p ≠ ∞) : ∃ U V : Operators Ω m p d, K.Represents U V := by
  obtain ⟨U,hu,_⟩ := Operators.exists_ops K.coefficients K.long m hp
  obtain ⟨V,hv,_⟩ := Operators.exists_ops K.coefficients K.short m hp
  exact ⟨U,V,hu,hv⟩

def longOps (m : Measure X) [Measure.IsAddRightInvariant m] [SigmaFinite m]
    (hp : p ≠ ∞) := (K.pair m hp).choose

def shortOps (m : Measure X) [Measure.IsAddRightInvariant m] [SigmaFinite m]
    (hp : p ≠ ∞) := (K.pair m hp).choose_spec.choose

theorem reps (m : Measure X) [Measure.IsAddRightInvariant m] [SigmaFinite m]
    (hp : p ≠ ∞) : K.Represents (K.longOps m hp) (K.shortOps m hp) :=
  (K.pair m hp).choose_spec.choose_spec

theorem caps {U V : Operators Ω m p d} (hp : p ≠ ∞) (h : K.Represents U V) :
    U.Bounds A Q B R ∧ V.Bounds A Q B (min R (ε*R)) := by
  obtain ⟨U',hu,bu⟩ := Operators.exists_ops K.coefficients K.long m hp
  obtain ⟨V',hv,bv⟩ := Operators.exists_ops K.coefficients K.short m hp
  rw [Operators.unique h.1 hu, Operators.unique h.2 hv]
  exact ⟨bu,bv⟩

def force (m : Measure X) [Measure.IsAddRightInvariant m] [SigmaFinite m]
    (hp : p ≠ ∞) := (K.longOps m hp).force (K.shortOps m hp)

def auxiliary (m : Measure X) [Measure.IsAddRightInvariant m] [SigmaFinite m]
    (hp : p ≠ ∞) := (K.longOps m hp).auxiliary (K.shortOps m hp)

private theorem estimate {U V : Operators Ω m p d} (hp : p ≠ ∞) (h : K.Represents U V) :
    ‖U.force V‖ ≤ totalBound A Q B R ∧ ‖U.auxiliary V‖ ≤ totalBound A Q B R ∧
    ‖U.force V - U.auxiliary V‖ ≤ ε * (48*B^2*Q*R^2) := by
  obtain ⟨a,b⟩ := K.caps hp h
  have bp := K.long.bpos
  have qp := K.coefficients.qpos
  have rp := K.long.rpos
  have ep := K.short.rpos
  have j : ‖U.bond + V.bond‖ ≤ 16*B*A :=
    (norm_add_le _ _).trans ((add_le_add a.bond b.bond).trans_eq (by ring))
  have h₁ := min_le_left R (ε * R)
  have h₂ := min_le_right R (ε * R)
  have z₁ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*B)
  have z₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*B*Q)
  have g : ‖U.moment+V.moment‖ ≤ 8*B*R :=
    (norm_add_le _ _).trans (by linarith only [a.moment,b.moment,z₁])
  have s : ‖U.state+V.state‖ ≤ 8*B*Q*R :=
    (norm_add_le _ _).trans (by linarith only [a.state,b.state,z₂])
  constructor
  · refine (norm_add_le _ _).trans (add_le_add j ?_)
    exact ((U.state+V.state).opNorm_comp_le _).trans
      (mul_le_mul s g (norm_nonneg _) (by positivity))
  constructor
  · refine (norm_add_le _ _).trans (add_le_add j ?_)
    refine (U.state.opNorm_comp_le _).trans
      ((mul_le_mul a.state a.moment (norm_nonneg _) (by positivity)).trans ?_)
    linarith only [show 0 ≤ B^2*Q*R^2 by positivity]
  have eq : U.force V - U.auxiliary V =
      U.state.comp V.moment + V.state.comp (U.moment+V.moment) := by
    apply ContinuousLinearMap.ext
    intro x
    change U.bond x + V.bond x + (U.state (U.moment x + V.moment x) +
      V.state (U.moment x + V.moment x)) - (U.bond x + V.bond x + U.state (U.moment x)) =
      U.state (V.moment x) + V.state (U.moment x + V.moment x)
    simp only [map_add]
    abel
  rw [eq]
  have z₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*B)
  have z₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*B*Q)
  have e : 0 ≤ ε * R := ep.trans h₂
  have g' : ‖V.moment‖ ≤ 4*B*(ε*R) := by linarith only [b.moment,z₃]
  have s' : ‖V.state‖ ≤ 4*B*Q*(ε*R) := by linarith only [b.state,z₄]
  exact (norm_add_le _ _).trans ((add_le_add
    ((U.state.opNorm_comp_le _).trans (mul_le_mul a.state g' (norm_nonneg _) (by positivity)))
    ((V.state.opNorm_comp_le _).trans (mul_le_mul s' g (norm_nonneg _) (by positivity)))).trans_eq
      (by ring))

-- claim: P10-t4-3@1
/-- Theorem 4.3. The common force bound is independent of the short
interaction scale. Take X to be the spatial domain's ambient space. -/
theorem uniform (m : Measure X) [Measure.IsAddRightInvariant m] [SigmaFinite m]
    (hp : p ≠ ∞) :
    K.Represents (K.longOps m hp) (K.shortOps m hp) ∧
    ‖K.force m hp‖ ≤ totalBound A Q B R :=
  ⟨K.reps m hp, (K.estimate hp (K.reps m hp)).1⟩

#print axioms uniform

-- claim: P10-t4-6@1
/-- Theorem 4.6. For space-time use the ambient product space, with
zero time shift. Each discarded term contains a short first moment. -/
theorem limit {I : Type*} {l : Filter I} {e : I → ℝ}
    (D : ∀ i, Scales Ω d A Q B R (e i))
    (m : Measure X) [Measure.IsAddRightInvariant m] [SigmaFinite m]
    (hp : p ≠ ∞) (he : Tendsto e l (𝓝 0)) :
    (∀ i, ‖(D i).auxiliary m hp‖ ≤ totalBound A Q B R) ∧
    (∀ i, ‖(D i).force m hp - (D i).auxiliary m hp‖ ≤ e i * (48*B^2*Q*R^2)) ∧
    Tendsto (fun i => (D i).force m hp - (D i).auxiliary m hp) l (𝓝 0) := by
  have b (i : I) := ((D i).estimate hp ((D i).reps m hp)).2
  refine ⟨fun i => (b i).1, fun i => (b i).2, ?_⟩
  exact squeeze_zero_norm (fun i => (b i).2) (by simpa using he.mul_const (48*B^2*Q*R^2))

#print axioms limit

end Scales

end NonLocalLib.Application.P10.Moments

end
