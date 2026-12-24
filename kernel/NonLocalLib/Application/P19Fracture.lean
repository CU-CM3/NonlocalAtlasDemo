module

public import NonLocalLib.Application.P18P19Crack
public import NonLocalLib.Application.P19Cohesive
public import NonLocalLib.Kernel.TrajectoryWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Application.P18P19.BondFlow
open scoped NNReal RealInnerProductSpace

/-!
# P19 · Uniform bounds and weak limits including exterior jumps

These estimates use a common segment condition on the initial data.
A swept set for crossing segments may contain a boundary jump. A
comparison with an interior-only jump set is not needed.
-/

namespace NonLocalLib.Application.P19.Cohesive

open NonLocalLib.Kernel.Trajectory

variable {d : ℕ} (dim : 2 ≤ d) {D : Set (Space d)} (hD : MeasurableSet D) {u₀ v₀ : Field D}
    {p : Profile} (w : Envelope p)
    (s : SegmentBound u₀ direction)

private theorem initial (k : Radial) {U : ℝ} (hu : k.upper ≤ U) :
    p.energy ((bonds dim k).operator hD univ) u₀ ≤ U * s.budget w := by
  have h := s.upper w hD univ (bonds dim k) rfl (radial d k) rfl
  change _ ≤ volume.real (Metric.ball (0 : Space d) k.ε) *
    ((volumeFactor d k)⁻¹ * k.upper * (s.budget w * k.ε)) at h
  refine h.trans ?_
  calc
    _ = volumeFactor d k * (volumeFactor d k)⁻¹ * (k.upper * s.budget w) := by
      unfold volumeFactor
      ring
    _ = k.upper * s.budget w := by rw [mul_inv_cancel₀ (volumePos d k).ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (s.positive w)

variable {ι : Type*} {T ρ U : ℝ} {b : ℝ → Field D} {k : ι → Radial} {u v : ι → ℝ → Field D}

theorem motion {k : Radial} {x y : ℝ → Field D} (hρ : 0 < ρ)
    (sol : Classical ρ T b (gradient dim k hD p) u₀ v₀ x y) :
    Motion ρ T b (potential dim k p) x y (fun t => ρ⁻¹ • (b t - gradient dim k hD p (x t)))
      (fun t => gradient dim k hD p (x t)) := by
  have he : p.energy ((bonds dim k).operator hD univ) = potential dim k p :=
    funext fun z => (bonds dim k).energy hD univ p z
  rw [← he]
  exact p.trajectory ((bonds dim k).operator hD univ) hρ sol

/-- The energy (1.3) with only the base points in the body. -/
def bodyPotential (dim : 2 ≤ d) (k : Radial) (p : Profile) (x : Field D) : ℝ :=
  ∫ q, p.value ((bonds dim k).strain x q) ∂(bonds dim k).measure D

include hD w in
theorem body_le (k : Radial) (x : Field D) :
    bodyPotential dim k p x ≤ potential dim k p x := by
  have h := ((bonds dim k).estimate hD univ x).1
  have c : Continuous p.value := continuous_iff_continuousAt.mpr
    (fun z => (p.derivative z).continuousAt)
  have j := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have l : (bonds dim k).measure D ≤ (bonds dim k).measure univ :=
    Measure.prod_mono le_rfl (Measure.restrict_mono_set volume (subset_univ _))
  apply integral_mono_measure l (.of_forall fun _ => p.nonneg _)
  apply (j.const_mul w.A).mono' (c.comp_aestronglyMeasurable h.aestronglyMeasurable)
  refine .of_forall fun q => ?_
  rw [Real.norm_of_nonneg (p.nonneg _)]
  exact w.tangent _

include hD in
-- claim: P19-t2-1@2
/-- Revised (2.6). A non-sharp bulk plus surface bound counts jumps
through the boundary and also controls the potential with both
orientations. It does not give the sharp interior LEFM constants. -/
theorem fractureBound (k : Radial) {U : ℝ} (hu : k.upper ≤ U) :
    bodyPotential dim k p u₀ ≤ potential dim k p u₀ ∧
    potential dim k p u₀ ≤ U * (w.A * (∫ x, s.strainSq x) + w.B * s.area) := by
  refine ⟨body_le dim hD w k u₀, ?_⟩
  rw [potential, ← (bonds dim k).energy hD univ p]
  exact initial dim hD w s k hu

#print axioms fractureBound

include s w

-- claim: P19-t2-2@2
/-- Revised Theorem 2.2. The bound holds for any family of positive
horizons with the all-base-point potential. -/
theorem energyBound (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hu : ∀ n, (k n).upper ≤ U)
    (sol : ∀ n, Classical ρ T b (gradient dim (k n) hD p) u₀ v₀ (u n) (v n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ t ∈ Icc 0 T,
      total ρ (bodyPotential dim (k n) p) (u n) (v n) t ≤ C ∧
      total ρ (potential dim (k n) p) (u n) (v n) t ≤ C := by
  suffices ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ t ∈ Icc 0 T,
      total ρ (potential dim (k n) p) (u n) (v n) t ≤ C by
    obtain ⟨C, pos, bnd⟩ := this
    refine ⟨C, pos, fun n t ht => ⟨?_, bnd n t ht⟩⟩
    exact (add_le_add_left (body_le dim hD w (k n) (u n t)) _).trans (bnd n t ht)
  apply uniform_energy (C := U * s.budget w +
    ρ / 2 * ‖v₀‖ ^ 2) hρ hb (fun n => motion dim hD hρ (sol n))
  intro n
  rw [total, (sol n).1, (sol n).2.1]
  exact add_le_add_left (fractureBound dim hD w s (k n) (hu n)).2 _

#print axioms energyBound

-- claim: P19-t2-3@2
/-- Revised Theorem 2.3. The vector time modulus is independent of
the horizon and of the index of the motion. -/
theorem timeBound (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hu : ∀ n, (k n).upper ≤ U)
    (sol : ∀ n, Classical ρ T b (gradient dim (k n) hD p) u₀ v₀ (u n) (v n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖u n r - u n t‖ ≤ K * |r - t| := by
  obtain ⟨_, _, bound⟩ := energyBound dim hD w s hρ hb hu sol
  exact uniform_time hρ (fun n => motion dim hD hρ (sol n)) (fun n t ht => (bound n t ht).2)

#print axioms timeBound

-- claim: P19-t6-6@2
/-- Revised Theorem 6.6. A strong limit of displacements is taken
as in Theorem 5.1. The weak limit in the Bochner space is identified
by testing against paths vanishing at both endpoints. -/
theorem weakLimit (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hu : ∀ n, (k n).upper ≤ U)
    (sol : ∀ n, Classical ρ T b (gradient dim (k n) hD p) u₀ v₀ (u n) (v n)) (hT : 0 ≤ T)
    (r : ℕ → ι) (hr : Tendsto (fun n => (k (r n)).ε) atTop (𝓝 0))
    (x : ℝ → Field D) (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => u (r n) t) atTop (𝓝 (x t))) :
    ∃ (z : Path T (Field D)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => (k (r (φ n))).ε) atTop (𝓝 0) ∧
      (∀ f : Path T (Field D),
        Tendsto (fun n => ∫ t in Icc (0 : ℝ) T, ⟪v (r (φ n)) t, f t⟫)
          atTop (𝓝 (∫ t in Icc (0 : ℝ) T, ⟪z t, f t⟫))) ∧
      ∀ ψ dψ : ℝ → Field D, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪x t, dψ t⟫) := by
  obtain ⟨_, _, bound⟩ := energyBound dim hD w s hρ hb hu sol
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Field D) := inferInstance
  have hm (n : ℕ) := motion dim hD hρ (sol (r n))
  obtain ⟨z, φ, hφ, hw, hd⟩ := derivative_limit hρ hT hm
    (fun n t ht => (bound (r n) t ht).2) (fun n => (sol (r n)).1) hx
  refine ⟨z, φ, hφ, hr.comp hφ.tendsto_atTop, ?_, hd⟩
  intro f
  have hf := hw f
  rw [L2.inner_def z f] at hf
  refine hf.congr' (Eventually.of_forall fun n => ?_)
  rw [L2.inner_def]
  apply integral_congr_ae
  unfold sample
  filter_upwards [(path_mem (motion_continuous (hm (φ n))).2).coeFn_toLp] with t ht
  rw [ht]

#print axioms weakLimit

end NonLocalLib.Application.P19.Cohesive

end
