module
public import NonLocalLib.Kernel.AmbientStress
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaged stress converges to a linearized shrinking chord
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U D : Set (Body d)} {q x ξ : Body d} {δ : ℕ → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w u : Body d → V} {z : ℕ → Body d → V}
variable {μ : Measure (Body d)} (P : Projection (Body d) V)

theorem chain_point (H : Law f p a b) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ (m : ℕ) (ε : ℝ) (w : Body d → V) (y : Pair d),
      0 < m → 0 < ε → radius y.1 ≤ 1 → (m:ℝ)*ε ≤ R →
      clipped (chainAverage m ε (forceAt P p ε w) y - 2*a * chord P (m*ε) w y) ≤
        η * (1+chainAverage m ε (costAt P f ε w) y) := by
  obtain ⟨R,hR,h⟩ := H.chain hη
  refine ⟨R,hR,?_⟩
  intro m ε w y hm he hy ht
  rw [← chain_chord P m ε w y]
  exact h m (ε*radius y.1) (fun i => chord P ε w (step (i*ε) y)) hm
    (mul_pos he (radius_pos _)) (by
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) hy).trans ht)

theorem chain_small [IsFiniteMeasure μ] [IsFiniteMeasure (volume.restrict U)]
    (H : Law f p a b)
    (hd : ∀ n, 0 < δ n) (hw : ∀ n, Measurable (z n))
    (he : Bound P μ f δ z C) (hr : ∀ᵐ ξ ∂μ, radius ξ ≤ 1)
    {mseq : ℕ → ℕ} (hm : ∀ n, 0 < mseq n)
    (ht : Tendsto (fun n => (mseq n:ℝ)*δ n) atTop (𝓝 0)) :
    Small (μ.prod (volume.restrict U))
      (fun n y => chainAverage (mseq n) (δ n) (forceAt P p (δ n) (z n)) y -
        2*a * chord P (mseq n*δ n) (z n) y) := by
  let R := fun n => chainAverage (mseq n) (δ n) (costAt P f (δ n) (z n))
  have hi := fun n => chain_integral (he.integrable n) (hm n) (δ n)
  have hle : μ.prod (volume.restrict U) ≤ μ.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  refine Small.from_cost (R := R) (B := C) (fun n => ?_)
    (fun n => (hi n).1.mono_measure hle) (fun n => ?_) ?_
  · exact ((chain_meas (force_meas P H (hw n) _) _ _).sub
      (measurable_const.mul (chord_meas P (hw n) _))).aestronglyMeasurable
  · refine (integral_mono_measure hle ?_ (hi n).1).trans ((hi n).2.trans_le (he.upper n))
    refine .of_forall fun y => div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
    exact cost_nonneg P H.toPotential (hd n) (z n) _
  intro η hη
  obtain ⟨L,hL,h⟩ := chain_point P H hη
  filter_upwards [ht.eventually (gt_mem_nhds hL)] with n hn
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with y hy
  exact h _ _ _ y (hm n) (hd n) hy (le_of_lt hn)

#print axioms chain_point
#print axioms chain_small

end NonLocalLib.Kernel.BondPassage
