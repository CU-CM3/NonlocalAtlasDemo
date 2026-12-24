module

public import NonLocalLib.Application.P18P19Crack
public import NonLocalLib.Application.P18Antiplane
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
# P18 · Uniform bounds and weak limits including exterior jumps

These estimates use a common segment condition on the initial data.
A swept set for crossing segments may contain a boundary jump. A
comparison with an interior-only jump set is not needed.
-/

namespace NonLocalLib.Application.P18.Antiplane

open NonLocalLib.Kernel.Trajectory

variable {D : Set Plane} (hD : MeasurableSet D) {u₀ v₀ : Field D}
    {p : Profile} (w : Envelope p)
    (s : SegmentBound u₀ (fun _ : Plane => (1 : ℝ)))

private theorem initial (k : Radial) {U : ℝ} (hu : k.upper ≤ U) :
    p.energy ((bonds k).operator hD D) u₀ ≤
      volume.real (Metric.ball (0 : Plane) 1) * U * s.budget w := by
  have h := s.upper w hD D (bonds k) rfl (radial k) rfl
  have eq : volume.real (Metric.ball (0 : Plane) k.ε) =
      k.ε ^ 2 * volume.real (Metric.ball (0 : Plane) 1) := by
    rw [Measure.real_def, Measure.addHaar_ball volume _ k.radius.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by have := k.radius; positivity), Measure.real_def]
    simp [Plane]
  change _ ≤ volume.real (Metric.ball (0 : Plane) k.ε) *
    ((k.ε ^ 3)⁻¹ * k.upper * (s.budget w * k.ε)) at h
  rw [eq] at h
  have hk := k.radius
  refine h.trans ?_
  calc
    _ = volume.real (Metric.ball (0 : Plane) 1) * k.upper * s.budget w := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu measureReal_nonneg)
      (s.positive w)

variable {T ρ U : ℝ} {b : ℝ → Field D} {k : ℕ → Radial} {u v : ℕ → ℝ → Field D}

theorem motion {k : Radial} {x y : ℝ → Field D} (hρ : 0 < ρ)
    (sol : Classical ρ T b (gradient hD k p) u₀ v₀ x y) :
    Motion ρ T b (potential k p) x y (fun t => ρ⁻¹ • (b t - gradient hD k p (x t)))
      (fun t => gradient hD k p (x t)) := by
  have he : p.energy ((bonds k).operator hD D) = potential k p :=
    funext fun z => (bonds k).energy hD D p z
  rw [← he]
  exact p.trajectory ((bonds k).operator hD D) hρ sol

include s w

-- claim: P18-t4-1@2
/-- Revised Theorem 4.1. The bound holds for every sequence of positive
horizons, in particular the decreasing dyadic sequence. -/
theorem energyBound (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hu : ∀ n, (k n).upper ≤ U)
    (sol : ∀ n, Classical ρ T b (gradient hD (k n) p) u₀ v₀ (u n) (v n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ t ∈ Icc 0 T,
      total ρ (potential (k n) p) (u n) (v n) t ≤ C := by
  apply uniform_energy (C := volume.real (Metric.ball (0 : Plane) 1) * U * s.budget w +
    ρ / 2 * ‖v₀‖ ^ 2) hρ hb (fun n => motion hD hρ (sol n))
  intro n
  rw [total, (sol n).1, (sol n).2.1, potential, ← (bonds (k n)).energy hD D p]
  exact add_le_add_left (initial hD w s (k n) (hu n)) _

#print axioms energyBound

-- claim: P18-t4-2@2
/-- Revised Theorem 4.2. The scalar time modulus is independent of
the horizon and of the index of the motion. -/
theorem timeBound (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hu : ∀ n, (k n).upper ≤ U)
    (sol : ∀ n, Classical ρ T b (gradient hD (k n) p) u₀ v₀ (u n) (v n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      ‖u n r - u n t‖ ≤ K * |r - t| := by
  obtain ⟨_, _, bound⟩ := energyBound hD w s hρ hb hu sol
  exact uniform_time hρ (fun n => motion hD hρ (sol n)) bound

#print axioms timeBound

-- claim: P18-t4-3@2
/-- Revised Theorem 4.3. A strong limit of displacements is taken
as in Theorem 3.1. The weak limit in the Bochner space is identified
by testing against paths vanishing at both endpoints. -/
theorem weakLimit (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hu : ∀ n, (k n).upper ≤ U)
    (sol : ∀ n, Classical ρ T b (gradient hD (k n) p) u₀ v₀ (u n) (v n)) (hT : 0 ≤ T)
    (r : ℕ → ℕ) (hr : StrictMono r)
    (x : ℝ → Field D) (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => u (r n) t) atTop (𝓝 (x t))) :
    ∃ (z : Path T (Field D)) (φ : ℕ → ℕ), StrictMono φ ∧ StrictMono (r ∘ φ) ∧
      (∀ f : Path T (Field D),
        Tendsto (fun n => ∫ t in Icc (0 : ℝ) T, ⟪v (r (φ n)) t, f t⟫)
          atTop (𝓝 (∫ t in Icc (0 : ℝ) T, ⟪z t, f t⟫))) ∧
      ∀ ψ dψ : ℝ → Field D, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t, ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪x t, dψ t⟫) := by
  obtain ⟨_, _, bound⟩ := energyBound hD w s hρ hb hu sol
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Field D) := inferInstance
  have hm (n : ℕ) := motion hD hρ (sol (r n))
  obtain ⟨z, φ, hφ, hw, hd⟩ := derivative_limit hρ hT hm
    (fun n => bound (r n)) (fun n => (sol (r n)).1) hx
  refine ⟨z, φ, hφ, hr.comp hφ, ?_, hd⟩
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

end NonLocalLib.Application.P18.Antiplane

end
