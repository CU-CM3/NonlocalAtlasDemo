module

public import NonLocalLib.Application.I3FifthRange
public import NonLocalLib.Kernel.SobolevPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Approximation with support inside the prescribed larger domain

Use the exterior open difference itself. The equation is written against
smooth interior tests, with complex L² pairing and zero extensions.
The L² conclusion does not assert smooth weighted approximation.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I3.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation Moment

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

theorem on_patch [NeZero n] {Q : Data X →L[ℂ] Data X}
    (b : Function.Bijective (dirichlet s U Q)) (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen U) {V : Set X} (hv : IsOpen V) (hi : U ⊆ V)
    (hne : (V \ closure U).Nonempty)
    (x : Data X) (hx : ∀ᵐ z, z ∉ U → x z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Data X, (∀ᵐ z, z ∉ V → field s y z = 0) ∧ interior s U Q y = 0 ∧
      ‖restrictField s U y - x‖ < ε := by
  let W := V \ closure U
  have hw : IsOpen W := hv.sdiff isClosed_closure
  have hd : Disjoint U W := Set.disjoint_left.mpr fun _ hz hz' => hz'.2 (subset_closure hz)
  obtain ⟨_,⟨f,rfl⟩,he⟩ := Metric.mem_closure_iff.mp
    (density b hs hl ho hw hne hd x hx) ε hε
  refine ⟨extension W b f,?_,solves b f,?_⟩
  · let v := solver b (interior s U Q f)
    rw [extension_eq,map_sub]
    filter_upwards [Lp.coeFn_sub (field s f) (field s v),
      support_field hs.le hw.measurableSet f,support_field hs.le ho.measurableSet v]
      with z hc h₁ h₂ hz
    change (field s (f : Data X) - field s (v : Data X) : Data X) z = 0
    rw [hc,Pi.sub_apply,h₁ (fun h => hz h.1),h₂ (fun h => hz (hi h)),sub_self]
  rw [dist_comm,dist_eq_norm] at he
  exact he

-- claim: I3-t1-3@1
/-- L² clause of Theorem 1.3. For a bounded measurable representative q and
nonresonant weak form, every zero-extended L² target is approximated by
solutions vanishing almost everywhere off the larger open set. -/
theorem runge_l2 [NeZero n] (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen U) (hu : Bornology.IsBounded U) {V : Set X}
    (hv : IsOpen V) (hi : U ⊆ V) (hne : (V \ closure U).Nonempty)
    {q : X → ℂ} {m : ℝ} (hq : L2Multiplier.Bound m q)
    (unique : ∀ u : space s U, (∀ φ : 𝓢(X,ℂ), Test U φ →
      Lp.toTemperedDistribution (L2Multiplier.op volume m q (field s u)) φ =
        -realize (-s) (laplace s u) φ) → u = 0)
    (x : Data X) (hx : ∀ᵐ z, z ∉ U → x z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y g : Data X, (∀ᵐ z, z ∉ V → field s y z = 0) ∧
      (∀ᵐ z, z ∈ U → g z = q z * field s y z) ∧
      (∀ φ : 𝓢(X,ℂ), Test U φ →
        Lp.toTemperedDistribution g φ = -realize (-s) (laplace s y) φ) ∧
      ‖restrictField s U y - x‖ < ε := by
  let Q := L2Multiplier.op (volume : Measure X) m q
  have b : Function.Bijective (dirichlet s U Q) :=
    solvable_by_tests hs hl ho.measurableSet (hu.measure_lt_top (μ := volume)).ne unique
  obtain ⟨y,hy,he,hlt⟩ := on_patch b hs hl ho hv hi hne x hx hε
  refine ⟨y,Q (restrictField s U y),hy,?_,fun _ h => test_equation hs.le ho.measurableSet he h,hlt⟩
  filter_upwards [hq.apply_ae (restrictField s U y),cut_ae ho.measurableSet (field s y)]
    with z hz he' hz'
  change Q (restrictField s U y) z = q z * restrictField s U y z at hz
  change restrictField s U y z = _ at he'
  rw [hz,he',ite_eq_left hz']

#print axioms runge_l2

end NonLocalLib.Application.I3.Exterior
