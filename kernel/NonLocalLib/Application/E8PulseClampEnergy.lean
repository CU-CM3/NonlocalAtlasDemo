module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseClamp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Truncation decreases the actual jump energy
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

def trim (k : ℕ) (u : H) : H := (clip_one k).compLp (clip_zero k) u

theorem trim_ae (k : ℕ) (u : H) :
    ∀ᵐ t ∂(volume : Measure ℝ), trim k u t = clip k (u t) :=
  (clip_one k).coeFn_compLp (clip_zero k) u

theorem lower (k : ℕ) {u : H} (hu : u ∈ V α c) (hc : 0 < c) :
    trim k u ∈ V α c ∧
      energy (kernel α c) (trim k u) ≤ energy (kernel α c) u := by
  have hn (w : H) (z : ℝ × ℝ) : 0 ≤ integrand (kernel α c) w z :=
    mul_nonneg (sq_nonneg _) (nonneg α hc _)
  have he : integrand (kernel α c) (trim k u) ≤ᵐ[volume.prod volume]
      integrand (kernel α c) u := by
    filter_upwards [JumpSpace.endpoints (trim_ae k u)] with z hz
    simp only [integrand,hz.1,hz.2]
    apply mul_le_mul_of_nonneg_right _ (nonneg _ hc z)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (clip_lip k (u z.1) (u z.2)) 2
  have hm := (Lp.stronglyMeasurable (trim k u)).measurable
  have hi : Integrable (integrand (kernel α c) (trim k u)) (volume.prod volume) := by
    have h := (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).pow_const (2:ℕ)).mul
      (measurable α c)
    apply hu.2.mono' h.aestronglyMeasurable
    filter_upwards [he] with z h'
    exact (Real.norm_of_nonneg (hn (trim k u) z)).trans_le h'
  refine ⟨⟨?_,hi⟩,integral_mono_ae hi hu.2 he⟩
  filter_upwards [hu.1,trim_ae k u] with x hx ha h
  rw [ha,hx h,clip_zero]

omit [CompleteSpace X] in
theorem Realizes.clamp (hj : Realizes α c J) (k : ℕ) (x : X) :
    ∃ z, J z = trim k (J x) ∧ ‖z‖^2 ≤ ‖x‖^2 := by
  obtain ⟨hz,h⟩ := lower k (hj.mem x) hj.weight
  obtain ⟨z,he⟩ := (hj.space _).mp hz
  exact ⟨z,he,by rw [hj.norm,hj.norm,he]; exact h⟩

end NonLocalLib.Application.E8.Pulse
