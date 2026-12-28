module

public import NonLocalLib.Application.E7FifthFinite32
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Whole-time bound at fixed mobility floor

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
The entropy is written with the two integrals of Theorem 3.2.
Its lower bound by mass times log μ is independent of time but
not uniform as μ tends to zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

variable {V : ℝ → E → ℝ} {G₀ : ℝ → E → E} {W₀ : ℝ → Waves E}

def printed (μ : ℝ) (u : E → ℝ) :=
  (∫ x, u x * log (u x+μ)) + μ * ∫ x, log (1+u x/μ)

omit [Nontrivial E] in
theorem printed_eq (hm : 0 < μ) (hu : Measurable u) (hi : Integrable u)
    (hr : ∀ x, u x ∈ Icc (0:ℝ) B) : printed μ u = total μ u := by
  have hc : ContinuousOn (fun x => log (x+μ)) (Icc (0:ℝ) B) :=
    (continuousOn_id.add continuousOn_const).log (fun x hx =>
      (add_pos_of_nonneg_of_pos hx.1 hm).ne')
  have hp : Integrable (fun x => u x * log (u x+μ)) := by
    simpa only [mul_comm] using test_int hu hr hc hi
  have hq : Integrable (fun x => log (1+u x/μ)) := by
    refine (hi.div_const μ).mono_nonneg
      (measurable_const.add (hu.div_const _)).log.aestronglyMeasurable ?_ ?_
    · exact Eventually.of_forall fun x =>
        log_nonneg (le_add_of_nonneg_right (div_nonneg (hr x).1 hm.le))
    apply Eventually.of_forall
    intro x
    have he := (mobilities hm (hr x).1).2.2.2.2
    exact (le_div_iff₀' hm).mpr he
  unfold printed total
  rw [← integral_const_mul,← integral_add hp (hq.const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun x => (mobilities hm (hr x).1).1.symm)

theorem Strip.printed_eq (hu : Strip s δ μ T B U V G₀ W₀) (hm : 0 < μ)
    (ht : t ∈ Icc (0:ℝ) T) : printed μ (U t) = total μ (U t) :=
  Entropy.printed_eq hm (hu.path.meas.comp (measurable_const.prodMk measurable_id))
    (hu.path.int _ ht) (hu.path.range t ht)

def Regularized (s δ μ : ℝ) (U V : ℝ → E → ℝ) (G₀ : ℝ → E → E)
    (W₀ : ℝ → Waves E) := ∀ T > (0:ℝ), ∃ B, Strip s δ μ T B U V G₀ W₀

theorem Regularized.whole (hu : Regularized s δ μ U V G₀ W₀) (hs : Orders E s)
    (hd : 0 < δ) (hm : 0 < μ) :
    IntegrableOn (waveTotal s W₀) (Ioi (0:ℝ)) := by
  have hb : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (total μ (U 0) - (∫ x, U 0 x)*log μ) 0 ?_ hb ?_
  · intro n
    obtain ⟨_,h⟩ := hu ((n:ℝ)+1) (by positivity)
    exact (h.separate hs hd hm).2
  apply Eventually.of_forall
  intro n
  obtain ⟨_,h⟩ := hu ((n:ℝ)+1) (by positivity)
  have he (t : ℝ) : ‖waveTotal s W₀ t‖ = waveTotal s W₀ t :=
    Real.norm_of_nonneg (wave_nn _ _)
  simp only [he,intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ n+1)]
  exact h.bound hs hd hm

#print axioms Regularized.whole

end Entropy

end NonLocalLib.Application.E7Fifth
