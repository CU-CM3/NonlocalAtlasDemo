module

public import NonLocalLib.Application.P18P19Damage
public import NonLocalLib.Application.P18Fracture
public import NonLocalLib.Application.P18Zone
public import NonLocalLib.Kernel.ProcessZone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Application.P18P19.BondFlow
open scoped NNReal ENNReal RealInnerProductSpace
open NonLocalLib.Kernel.ProcessZone

/-!
# P18 · Damage concentration for antiplane trajectories
-/

namespace NonLocalLib.Application.P18.Antiplane

open NonLocalLib.Kernel.Trajectory

variable {D : Set Plane} (hD : MeasurableSet D) {u₀ v₀ : Field D}
    {p : Profile} (w : Envelope p)
    (s : SegmentBound u₀ (fun _ : Plane => (1 : ℝ)))
    {T ρ U m r c : ℝ} {b : ℝ → Field D} {k : ℕ → Radial} {u v : ℕ → ℝ → Field D}

/-- Formula (2.23) in the physical displacement z=y−x. -/
def probability (k : Radial) (m : ℝ) : Measure Plane :=
  (bonds k).m.withDensity (fun z => ENNReal.ofReal (‖z‖ / m))

def fraction (k : ℕ → Radial) (u : ℕ → ℝ → Field D)
    (r m t : ℝ) (n : ℕ) : Plane → ℝ≥0∞ :=
  active (probability (k n) m) ((bonds (k n)).failed (u n t) r)

theorem prob_le (k : Radial) (hm : 0 < m) :
    probability k m ≤ ENNReal.ofReal (k.ε / m) • (bonds k).m := by
  unfold probability
  rw [← withDensity_const]
  apply withDensity_mono
  have hz : ∀ᵐ z ∂(bonds k).m, z ∈ Metric.ball (0 : Plane) k.ε :=
    (withDensity_absolutelyContinuous (volume.restrict (Metric.ball (0 : Plane) k.ε))
      ((radial k).density Plane)).ae_le (ae_restrict_mem measurableSet_ball)
  filter_upwards [hz] with z h
  rw [Metric.mem_ball, dist_zero_right] at h
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h.le hm.le)

include w s

-- claim: P18-t2-3@2
/-- Revised Theorem 2.3 using (2.26) for fully failed neighborhoods.
The mean damage estimate (4.84) follows from the actual bond energy
and the length-weighted radial probability. -/
theorem unstableSets (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hu : ∀ n, (k n).upper ≤ U)
    (sol : ∀ n, Classical ρ T b (gradient hD (k n) p) u₀ v₀ (u n) (v n))
    (hk : ∀ n, (k n).ε = horizon n) (hm : 0 < m)
    (norm : ∀ n, IsProbabilityMeasure (probability (k n) m))
    (hc : 0 < c) (floor : ∀ a : ℝ, r < |a| → c ≤ p.value a) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc 0 T,
      Monotone (centroids (fraction k u r m t) 0) ∧
      (∀ δ : ℝ, 0 < δ → (volume.restrict D) (centroids (fraction k u r m t) 0 δ) ≤
        ENNReal.ofReal (L * δ)) ∧
      ∀ α ∈ Ico (0 : ℝ) 1,
        (volume.restrict D) {x | ∀ δ : ℝ, 0 < δ → x ∈ centroids (fraction k u r m t) α δ} = 0 := by
  obtain ⟨C, pos, bound⟩ := energyBound hD w s hρ hb hu sol
  refine ⟨2 * (C / c / m), by positivity, ?_⟩
  apply concentration (fraction k u r m) (by positivity)
  · intro t _ n
    let := norm n
    exact (measurable_active ((bonds (k n)).measurableFailed hD)).aemeasurable
  intro t ht n
  have he : potential (k n) p (u n t) ≤ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ ρ / 2 * ‖v n t‖ ^ 2)).trans (bound n t ht)
  have hd := (bonds (k n)).damage hD w (div_nonneg (k n).radius.le hm.le)
    (prob_le (k n) hm) hc floor he
  rw [hk, show horizon n / m * (C / c) = C / c / m * horizon n by ring] at hd
  exact hd

#print axioms unstableSets

end NonLocalLib.Application.P18.Antiplane

end
