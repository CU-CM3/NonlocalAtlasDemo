module

public import NonLocalLib.Kernel.ClockMesh
public import NonLocalLib.Kernel.JumpLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform grid for random counting clocks

The endpoint cutoff is chosen before the mesh tolerance. The
increments telescope up to that cutoff, so a single small error
budget works with any number of grid cells.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {Ω W ι : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {l : Filter ι} {X : ι → Ω → ℝ → ℝ} {A : W → ℝ → ℝ} {η : ℝ}

theorem clock_cutoff (hv : Observations P X l Q A) (ht : 0 < T) (he : 0 < ε)
    (ha : ∀ᵐ w ∂Q, Continuous (A w)) (hη : 0 < η) :
    ∃ M > 0, ∀ δ > 0, ∃ h ∈ Ioo (0:ℝ) ε, ∃ n, tick h n = T ∧
      ∀ᶠ i in l, P.real ((sample h n ∘ X i) ⁻¹' excess M δ n) < η := by
  have hh : 0 < η/3 := by positivity
  have hm : AEMeasurable (fun w => A w T) Q := by
    have h := (measurable_pi_apply (1 : Fin (1+1))).comp_aemeasurable
      (hv T ht 1).aemeasurable_limit
    simpa only [Function.comp_def,sample,tick,Fin.val_one,Nat.cast_one,one_mul] using h
  let D (j : ℕ) := {w | (j:ℝ) ≤ A w T}
  have hD (j) : NullMeasurableSet (D j) Q := hm.nullMeasurable measurableSet_Ici
  have hd : ∀ᵐ w ∂Q, w ∉ (∅ : Set W) → ∀ᶠ j in atTop, w ∉ D j := by
    refine Eventually.of_forall fun w _ => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (A w T))]
      with j hj
    exact hj.not_ge
  obtain ⟨m,h₁,h₂⟩ := ((tail_upper hD hd hh).and (eventually_gt_atTop 0)).exists
  rw [measureReal_empty,zero_add] at h₁
  refine ⟨m,Nat.cast_pos.mpr h₂,?_⟩
  intro δ hδ
  let F (n : ℕ) := (sample (mesh T n) (n+1) ∘ A) ⁻¹' excess m δ (n+1)
  have hp (n) : 0 < mesh T n := by unfold mesh; positivity
  have hF (n) : NullMeasurableSet (F n) Q :=
    (hv _ (hp n) (n+1)).aemeasurable_limit.nullMeasurable (closed_excess _ _ _).measurableSet
  have hf : ∀ᵐ w ∂Q, w ∉ D m → ∀ᶠ n in atTop, w ∉ F n := by
    filter_upwards [ha] with w hw
    exact fun h => regular_clock hw ht (lt_of_not_ge h) hδ
  obtain ⟨n,hn,hn'⟩ := ((tail_upper hF hf hh).and
    ((finite_mesh T).1.eventually (gt_mem_nhds he))).exists
  refine ⟨_,⟨hp n,hn'⟩,_,(finite_mesh T).2 n,?_⟩
  filter_upwards [eventual_upper (P := P) (Q := Q) (hv _ (hp n) (n+1))
    (closed_excess m δ (n+1)) hh] with i hi
  exact lt_trans hi (show Q.real (F n)+η/3 < η by linarith)

#print axioms clock_cutoff

end NonLocalLib.Kernel.Skorokhod
