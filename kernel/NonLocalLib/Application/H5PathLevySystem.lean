module

public import NonLocalLib.Application.H5PathLawCost
public import NonLocalLib.Application.H5PathBefore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · The nonnegative raw jump-compensator rule

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1705–1706 and 1717–1719.
DOI 10.1214/13-AOP905.
Equation (2.11) is used only in its nonnegative form. Both sides
are extended nonnegative integrals, with no prior integrability or
uniqueness assumption. The jump measure is tested at actual jumps.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}


variable {J : X × ℝ → Flow X}

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

def positiveJumps (Z : Indicator X) (g : Probe X) (p : Path X) : ℝ≥0∞ :=
  ∑' u, ENNReal.ofReal (charge Z g p u)

def positiveIntensity (Z : Indicator X) (K : JumpLaw X)
    (g : Probe X) (a : Path X × ℝ≥0) : ℝ≥0∞ :=
  if a ∈ Z then
    ∫⁻ q, ENNReal.ofReal (g (sample true a.2 a.1,q)) ∂K (sample true a.2 a.1) else 0

def LevySystem (P : Measure (Path X)) (du : Measure ℝ≥0)
    (K : JumpLaw X) (Z : Indicator X) : Prop :=
  ∀ g : Probe X, Measurable g → (∀ y, 0 ≤ g y) → (∃ C, ∀ y, |g y| ≤ C) →
    AEMeasurable (positiveJumps Z g) P ∧
    AEMeasurable (positiveIntensity Z K g) (P.prod du) ∧
    (∫⁻ p, positiveJumps Z g p ∂P) = ∫⁻ a, positiveIntensity Z K g a ∂P.prod du

def Alone (P : Measure (Path X)) (Z : Indicator X) (g : Probe X) : Prop :=
  ∀ᵐ p ∂P, ∃ v, ∀ u, u ≠ v → charge Z g p u = 0

def total (Z : Indicator X) (g : Probe X) (p : Path X) :=
  ∑' u, charge Z g p u

def intensity (Z : Indicator X) (K : JumpLaw X) (g : Probe X) (a : Path X × ℝ≥0) :=
  spend Z K g a.1 a.2

omit [ProperSpace X] [BorelSpace X] in
theorem positive_density (hg : Measurable g) (hn : ∀ y, 0 ≤ g y)
    (Z : Indicator X) (K : JumpLaw X) (a : Path X × ℝ≥0) :
    (positiveIntensity Z K g a).toReal = intensity Z K g a := by
  rw [positiveIntensity,intensity,spend]
  split
  · exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => hn _)
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
  · exact ENNReal.toReal_zero

omit [ProperSpace X] [BorelSpace X] in
theorem intensity_inner (hg : Measurable g) (hn : ∀ y, 0 ≤ g y)
    {a : Path X × ℝ≥0} (h : positiveIntensity Z K g a < ∞) (ha : a ∈ Z) :
    Integrable (fun q => g (sample true a.2 a.1,q)) (K (sample true a.2 a.1)) := by
  rw [positiveIntensity,ite_eq_left ha] at h
  exact ⟨(hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => hn _)).mpr h⟩

#print axioms intensity_inner

end NonLocalLib.Application.H5Path
