module

public import NonLocalLib.Application.I4FifthState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Weak equation and a local denominator

Use g = q u on the interior. Thus g represents the negative of the
fractional Laplacian in the weak equation. For nonzero exterior data,
the field has positive mass on every interior ball.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I4.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

open Metric

variable {W₁ W₂ : Set (Space n)} {u v f g k : Data (Space n)}
    {q p : Space n → ℝ}

structure Solution (s : ℝ) (U : Set X) (q : X → ℝ) (f u g : Data X) : Prop where
  trace : Trace s U u f
  load : ∀ᵐ x ∂volume, x ∈ U → g x = q x • field s u x
  equation : ∀ φ : 𝓢(X,ℂ), Test U φ →
    Pair g φ = -realize (-s) (laplace s u) φ

theorem Solution.agree (ht : Solution s U q f u g)
    (hv : Solution s U p f u k) (ho : IsOpen U) :
    ∀ᵐ x ∂volume, x ∈ U → g x = k x :=
  recover_load ho fun φ hφ => (ht.equation φ hφ).trans (hv.equation φ hφ).symm

theorem Solution.nonvanishing [NeZero n] (ht : Solution s U q f u g)
    (hs : 0 < s) (hs' : s < 1) (hn : u ≠ 0)
    (ho : IsOpen W) (hne : W.Nonempty) (hw : W ⊆ U) :
    ¬ (∀ᵐ x ∂volume, x ∈ W → field s u x = 0) := by
  intro h
  have hz := silent h
  rw [field_weak hs.le] at hz
  have hg : Off (Lp.toTemperedDistribution g) W := by
    apply silent
    filter_upwards [h,ht.load] with x hx hl hw'
    rw [hl (hw hw'),hx hw',smul_zero]
  have he : FractionalOff (regular s u) s W := by
    intro φ hc ht'
    have ee := ht.equation φ ⟨hc,Set.Subset.trans ht' hw⟩
    rw [Pair,hg φ hc ht'] at ee
    rw [← pairing hs.le]
    exact neg_eq_zero.mp ee.symm
  apply hn
  apply realize_injective s
  rw [unique_continuation hs hs' (regular s u) ho hne hz he]
  exact (map_zero (realizeL s (E:=X))).symm

def mass (s : ℝ) (u : Data X) (B : Set X) := ∫ y in B, ‖field s u y‖^2

theorem Solution.positive [NeZero n] (ht : Solution s U q f u g)
    (hs : 0 < s) (hs' : s < 1) (hn : u ≠ 0)
    (ho : IsOpen W) (hne : W.Nonempty) (hw : W ⊆ U) :
    0 < mass s u W := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (field s u))).mp (Lp.memLp _)
  have hp : 0 ≤ mass s u W := integral_nonneg fun _ => sq_nonneg _
  refine lt_of_le_of_ne hp ?_
  intro e
  have hh := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hi.integrableOn (s:=W))).mp e.symm
  apply ht.nonvanishing hs hs' hn ho hne hw
  change ∀ᵐ y ∂volume.restrict W, ‖field s u y‖ ^ 2 = 0 at hh
  rw [ae_restrict_iff' ho.measurableSet] at hh
  filter_upwards [hh] with y hy hy'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hy hy'))

#print axioms Solution.positive

end NonLocalLib.Application.I4.Exterior
