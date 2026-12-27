module

public import NonLocalLib.Application.E6CylinderEnergy
public import NonLocalLib.Kernel.TrajectoryWeak
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single weak limit on the entire time axis
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

open E6Mild (Resolver)
open E6StepMoment NonLocalLib.Kernel ContractiveExtension ImplicitFlow
open E6Continue.Clock (mu mu_pos)
open E6EulerContinuity (Limit)

variable {X H : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] Base ν} {J : Resolver ν} {Z : ℝ → bounded ν → H}
    {U : ℝ≥0 → bounded ν → bounded ν} {m h c B : ℝ} {hm : 0 < m}

abbrev Curve (Y : Type*) [NormedAddCommGroup Y] := Lp Y 2 (volume : Measure ℝ)

variable {d : ℕ → ℝ} {W : Curve H}

def Converges (F : ℕ → ℝ → H) (W : Curve H) : Prop :=
  ∀ g : ℝ → H, MemLp g 2 volume →
    Tendsto (fun n => ∫ t, ⟪F n t,g t⟫) atTop (𝓝 (∫ t, ⟪W t,g t⟫))

theorem testing {F : ℕ → ℝ → H} (hF : ∀ n, MemLp (F n) 2 volume)
    (hw : ∀ V : Curve H, Tendsto (fun n => ⟪(hF n).toLp _,V⟫) atTop (𝓝 ⟪W,V⟫)) :
    Converges F W := by
  intro g hg
  have he := hw (hg.toLp _)
  have eq : ⟪W,hg.toLp _⟫ = ∫ t, ⟪W t,g t⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with t ht
    rw [ht]
  rw [eq] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp,(hF n).coeFn_toLp] with t ht ht'
  rw [ht,ht']

theorem curve_norm (G : Curve H) : ‖G‖^2 = ∫ t, ‖G t‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem Scheme.extract [IsFiniteMeasure ν] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (S : Scheme T hm c J Z) (f : bounded ν) :
    ∃ (d : ℕ → ℝ) (W : Curve H), (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      c*‖W‖^2 ≤ storage ν m f.val ∧ Converges (fun n => fieldAt J Z (d n) f) W := by
  let _ : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let a := E6Dissipation.ε
  have ha : ∀ n, 0 < a n := E6Dissipation.ε_pos
  let v : ℕ → Curve H := fun n => (S.path (ha n) f).toLp _
  let R := storage ν m f.val / c
  have hR := div_nonneg (E6Continue.storage_nn hm f) S.positive.le
  have h₁ (n : ℕ) : ‖v n‖ ≤ Real.sqrt R := by
    rw [Real.le_sqrt (norm_nonneg _) hR,curve_norm]
    refine le_trans (le_of_eq ?_) (S.integral (ha n) f).2
    apply integral_congr_ae
    filter_upwards [(S.path (ha n) f).coeFn_toLp] with t ht
    unfold v
    rw [ht]
  obtain ⟨W,s,hs,hb,hw⟩ := Trajectory.weak_subsequence v h₁
  refine ⟨a ∘ s,W,fun n => ha _,E6Dissipation.ε_lim.comp hs.tendsto_atTop,?_,
    testing (fun n => S.path (ha (s n)) f) hw⟩
  rw [Real.le_sqrt (norm_nonneg _) hR] at hb
  rw [mul_comm]
  exact (le_div_iff₀ S.positive).mp hb

theorem separable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ω : Set E) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 2) :
    TopologicalSpace.SeparableSpace (chamber μ Ω hσ) := by
  let _ : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

#print axioms Scheme.extract

end NonLocalLib.Application.E6Cylinder
