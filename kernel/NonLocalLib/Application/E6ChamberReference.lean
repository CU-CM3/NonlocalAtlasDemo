module

public import NonLocalLib.Application.E6ChamberDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of the changing pressure in the finite base space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open E6Continue E6Continue.Spectral E6Continue.Spectral.Variation
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open E6EulerDefect (loss nn)
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {m B : ℝ} {M : ℕ → ℝ}

variable [IsFiniteMeasure ν] {f : bounded ν} {F : ℕ → bounded ν}

theorem fixed_pressure (hm : 0 < m) (hp : ∀ n, 0 < M n) (hM : Tendsto M atTop (𝓝 m))
    (f : bounded ν) : Tendsto (fun n => state (hp n) f) atTop (𝓝 (state hm f)) := by
  obtain ⟨A,hA,ha⟩ := E6StepMoment.bound f
  obtain ⟨B,hb⟩ := (tendsto_const_nhds.rpow hM (Or.inl hA.ne')).bddAbove_range
  have h (p : ℝ) (h₀ : 0 < p) : ∀ᵐ x ∂ν, ‖state h₀ f x‖ ≤ A^p := by
    filter_upwards [state_ae h₀ f,ha] with x hx ht
    rw [hx,Real.norm_eq_abs,magnitude h₀]
    exact Real.rpow_le_rpow (abs_nonneg _) ht h₀.le
  apply strong_of_point (D := max B (A^m))
  · intro n
    exact (h (M n) (hp n)).mono fun _ hx => hx.trans
      ((hb (Set.mem_range_self n)).trans (le_max_left _ _))
  · exact (h m hm).mono fun _ hx => hx.trans (le_max_right _ _)
  filter_upwards [state_ae hm f,ae_all_iff.mpr (fun n => state_ae (hp n) f)] with x hx hy
  rw [hx]
  exact (pressure_limit hm hM (tendsto_const_nhds (x := f.val x))).congr'
    (Eventually.of_forall fun n => (hy n).symm)

theorem uniform_size (hm : 0 < m) (hp : ∀ n, 0 < M n) (hM : Tendsto M atTop (𝓝 m))
    (hB : 0 < B) (hu : ∀ n, Cap ν (F n).val B) (f : bounded ν) :
    ∃ C, ∀ n, ‖state (hp n) (F n) - state hm f‖ ≤ C := by
  have ht : Tendsto (fun n => size ν (B^(M n))) atTop (𝓝 (size ν (B^m))) :=
    (tendsto_const_nhds.rpow hM (Or.inl hB.ne')).const_mul _
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  exact ⟨C + ‖state hm f‖,fun n => (norm_sub_le _ _).trans
    (add_le_add_left ((bounded_state (hp n) hB.le (hu n)).trans (hC (Set.mem_range_self n))) _)⟩

end NonLocalLib.Application.E6Cylinder.Trajectories
