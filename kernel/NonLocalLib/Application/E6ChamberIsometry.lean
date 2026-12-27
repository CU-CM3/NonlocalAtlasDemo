module

public import NonLocalLib.Application.E6ChamberCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cylinder gradient and the half-space energy have the same pairing
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

omit [Nontrivial E] in
theorem Match.inner (ha : Match P A) (hd : Match Q D) :
    ⟪P,Q⟫ = ⟪A,D⟫ := by
  let F := fun i z => ⟪Jets.read i A.val z,Jets.read i D.val z⟫
  have hi (i) : Integrable (F i) (cylinder E) := L2.integrable_inner _ _
  have he : ⟪A,D⟫ = ⟪Jets.read none A.val,Jets.read none D.val⟫ +
      ∑ i, ⟪Jets.read (some i) A.val,Jets.read (some i) D.val⟫ := by
    change ⟪A.val,D.val⟫ = _
    rw [WithLp.prod_inner_apply,PiLp.inner_apply]
    rfl
  rw [he,L2.inner_def]
  simp only [L2.inner_def]
  change _ = (∫ z, F none z ∂cylinder E) + ∑ i, ∫ z, F (some i) z ∂cylinder E
  rw [← integral_finsetSum _ (fun i _ => hi (some i)),← integral_add (hi none)
    (integrable_finsetSum _ (fun i _ => hi (some i)))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr ha,ae_all_iff.mpr hd] with z hz hy
  have hx (i) : F i z = slot i (P z) * slot i (Q z) := by
    unfold F
    rw [Real.inner_apply,hz i,hy i,mul_comm]
  simp only [split_inner (P z),hx]

omit [Nontrivial E] in
theorem Match.dist (ha : Match P A) (hd : Match Q D) :
    ‖P-Q‖ = ‖A-D‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq Q,ha.inner ha,ha.inner hd,hd.inner hd,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

theorem core_global (hu : Core Ω u) (hσ : σ ∈ Ioo (0:ℝ) 2) :
    ∃ Z : Layer.Dir E hσ, Match (lift volume hσ hu) Z ∧ Clock.HasTrace Z (foot u) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
  obtain ⟨Z,_,hg,ht⟩ := Jets.smooth_field hσ
    ((hu.smooth.of_le (by simp)).comp e.contDiff) (hu.compact.comp_homeomorph e.toHomeomorph)
  exact ⟨Z,match_of_core hu hg,ht⟩

end NonLocalLib.Application.E6Cylinder.Trajectories
