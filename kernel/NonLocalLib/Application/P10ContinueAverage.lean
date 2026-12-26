module

public import NonLocalLib.Application.P10ContinueTranslation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation invariance gives the average on the periodic cell
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
     [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}

/-- The quotient map may ignore a slow time coordinate. -/
structure Cell (X Y : Type*) [NormedAddCommGroup X] [AddCommGroup Y]
    [TopologicalSpace Y] where
  proj : X →+ Y
  onto : Function.Surjective proj
  cont : Continuous proj

namespace Cell
variable (P : Cell X Y) {f : X → C(Y,ℝ)}

def phase (e : ℝ) (x : X) := P.proj (e⁻¹ • x)

omit [MeasurableSpace X] [FiniteDimensional ℝ X] [BorelSpace X]
  [SecondCountableTopology Y] [BorelSpace Y] [MeasurableSpace Y] [CompactSpace Y]
  [IsTopologicalAddGroup Y] in
theorem phase_cont (e : ℝ) : Continuous (P.phase e) :=
  P.cont.comp (continuous_const.smul continuous_id)

omit [MeasurableSpace X] [FiniteDimensional ℝ X] [BorelSpace X]
  [SecondCountableTopology Y] [BorelSpace Y] [MeasurableSpace Y] [CompactSpace Y]
  [IsTopologicalAddGroup Y] in
theorem phase_add {e : ℝ} (he : e ≠ 0) (x a : X) :
    P.phase e (x + e • a) = P.phase e x + P.proj a := by
  rw [phase,smul_add,inv_smul_smul₀ he,map_add]
  rfl

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ X] in
theorem gap (hf : Integrable f m) {e : ℝ} (he : e ≠ 0) (a : X) :
    |(∫ x, f x (P.phase e x) ∂m) - ∫ x, f x (P.phase e x + P.proj a) ∂m| ≤
      ∫ x, ‖f (x + e • a) - f x‖ ∂m := by
  have hi : Continuous (fun x => P.phase e x + P.proj a) := (P.phase_cont e).add (continuous_const (y := P.proj a))
  have h₁ := hf.comp_add_right (e • a)
  rw [←integral_add_right_eq_self (fun x => f x (P.phase e x)) (e • a)]
  simp_rw [P.phase_add he]
  rw [←integral_sub (integrate h₁ hi.stronglyMeasurable) (integrate hf hi.stronglyMeasurable)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((integrate h₁ hi.stronglyMeasurable).sub
    (integrate hf hi.stronglyMeasurable)).abs (h₁.sub hf).norm
  intro x
  exact (f (x+e • a) - f x).norm_coe_le_norm _

theorem average (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (hf : Integrable f m)
    (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f x (P.phase (ε n) x) ∂m)
      atTop (𝓝 (∫ x, ∫ y, f x y ∂ν ∂m)) := by
  let F := fun n : ℕ => fun x : X => fun y : Y => f x (P.phase (ε n) x + y)
  have hi (n) : Integrable (Function.uncurry (F n)) (m.prod ν) := by
    have hc : Continuous (fun p : X × Y => P.phase (ε n) p.1 + p.2) :=
      ((P.phase_cont _).comp continuous_fst).add continuous_snd
    exact integrate (hf.comp_fst ν) hc.stronglyMeasurable
  let D := fun n y => (∫ x, f x (P.phase (ε n) x) ∂m) - (∫ x, F n x y ∂m)
  have ht (y : Y) : Tendsto (fun n => D n y) atTop (𝓝 0) := by
    obtain ⟨a,rfl⟩ := P.onto y
    have h : Tendsto (fun n => ε n • a) atTop (𝓝 0) := by
      simpa using hε.smul (tendsto_const_nhds (x := a))
    exact squeeze_zero_norm (fun n => P.gap hf (he n) a) ((translate hf).comp h)
  have hd (n) : Integrable (D n) ν :=
    (integrable_const _).sub (hi n).integral_prod_right
  have hb (n) : ∀ᵐ y ∂ν, ‖D n y‖ ≤ 2 * ∫ x, ‖f x‖ ∂m := by
    refine Eventually.of_forall fun y => ?_
    obtain ⟨a,rfl⟩ := P.onto y
    have hj := hf.comp_add_right (ε n • a)
    apply (P.gap hf (he n) a).trans
    apply (integral_mono (hj.sub hf).norm (hj.norm.add hf.norm) (fun x => norm_sub_le _ _)).trans_eq
    simp only [Pi.add_apply]
    rw [integral_add hj.norm hf.norm,integral_add_right_eq_self (fun x => ‖f x‖),two_mul]
  have hs := tendsto_integral_of_dominated_convergence
    (fun _ : Y => 2 * ∫ x, ‖f x‖ ∂m) (fun n => (hd n).aestronglyMeasurable)
      (integrable_const _) hb (Eventually.of_forall ht)
  rw [integral_zero] at hs
  rw [←tendsto_sub_nhds_zero_iff]
  apply hs.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [D]
  rw [integral_sub (g := fun y => ∫ x, F n x y ∂m) (integrable_const _) (hi n).integral_prod_right, integral_const,
    probReal_univ,one_smul,← integral_integral_swap (hi n)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => integral_add_left_eq_self (f x) _

end Cell

end NonLocalLib.Application.P10.Periodic
