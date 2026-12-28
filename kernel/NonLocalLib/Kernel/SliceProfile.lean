module

public import NonLocalLib.Kernel.SliceLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A cohesive profile only on nonnegative arguments and the original bond quotient -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

/-- The only values of the profile sampled by the energy are nonnegative. -/
def extend (f : ℝ → ℝ) (t : ℝ) := f (max 0 t)

theorem extended (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a))
    (ht : Tendsto f atTop (𝓝 b)) : Potential (extend f) a b := by
  have h₁ : Continuous (extend f) := hf.comp_continuous (continuous_const.max continuous_id)
    (fun _ => le_max_left _ _)
  have hm : (Set.Ici (0:ℝ)).EqOn (extend f) f :=
    fun x hx => congrArg f (max_eq_right hx)
  have h₂ : ConcaveOn ℝ (Set.Ici 0) (extend f) := by
    refine ⟨hc.1,fun x hx y hy p q hp hq he => ?_⟩
    rw [hm hx,hm hy,hm (hc.1 hx hy hp hq he)]
    exact hc.2 hx hy hp hq he
  refine cohesive h₂ h₁.measurable h₁.continuousWithinAt ha ?_ ?_
  · exact hr.congr' ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).mono
      fun _ h => congrArg (· / _) (hm h.le).symm)
  · exact ht.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ h => (hm h).symm)

theorem action_extend (hh : 0 < h) (D : Set ℝ) (v f : ℝ → ℝ) :
    action D (extend f) h v = action D f h v := by
  apply integral_congr_ae
  filter_upwards with x
  rw [rate,rate,extend,max_eq_right (by positivity)]

theorem rate_original (hh : 0 < h) (x : ℝ) :
    rate f h v x = (1 / h) * f (h * ((v (x+h)-v x)/h)^2) := by
  have he : h * ((v (x+h)-v x)/h)^2 = (v (x+h)-v x)^2 / h := by field_simp
  rw [rate,he,one_div,div_eq_inv_mul]

theorem sharp_lower (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hD : IsOpen D) [IsFiniteMeasure (volume.restrict D)]
    (hs : ∀ n, 0 < s n) (hts : Tendsto s atTop (𝓝 0))
    (hz : ∀ n, AEMeasurable (z n) volume)
    (hu : MemLp u 2 (volume.restrict D))
    (hv : Tendsto (fun n => eLpNorm (z n-u) 2 (volume.restrict D)) atTop (𝓝 0))
    (hw : ∃ M : ℝ, 0 ≤ M ∧ Uniform D f s z M) :
    FiniteSBV D u ∧ MemLp u ∞ (volume.restrict D) ∧
    griffith D a b u ≤ ENNReal.ofReal (liminf (fun n => action D f (s n) (z n)) atTop) := by
  obtain ⟨M,hM,hw⟩ := hw
  have hw' : Uniform D (extend f) s z M := by
    intro n
    rw [action_extend (hs n)]
    exact hw n
  have h := finite_lower (extended hc hf ha hr ht) hD hs hts hz hu hv hM hw'
  unfold lowerLimit at h
  simp_rw [fun n => action_extend (hs n)] at h
  exact h

#print axioms extended
#print axioms action_extend
#print axioms rate_original
#print axioms sharp_lower
end NonLocalLib.Kernel.SliceLimit
