module

public import NonLocalLib.Application.E7FifthWork32
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The exact finite-time energy identity

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
The identity is for smooth full-pressure regularizations. On a
fixed strip we also obtain the bound uniform in its duration when
μ stays fixed and the initial data are unchanged.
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

def total (μ : ℝ) (u : E → ℝ) := ∫ x, entropy μ (u x)

theorem Strip.energy (hu : Strip s δ μ T B U V G₀ W₀) (hs : Orders E s)
    (hd : 0 < δ) (hm : 0 < μ) :
    δ * (∫ t, localTotal μ U G₀ t ∂clock T) +
      (∫ t, waveTotal s W₀ t ∂clock T) + total μ (U T) = total μ (U 0) := by
  obtain ⟨hl,hw⟩ := hu.separate hs hd hm
  have he := integral_congr_ae (hu.combined hs hm)
  rw [integral_neg,integral_add (hl.const_mul _) hw,integral_const_mul,
    hu.path.change (regular B hm)] at he
  unfold total
  linarith only [he]

theorem lower (hm : 0 < μ) (x : ℝ) (hx : 0 ≤ x) :
    x * log μ ≤ entropy μ x := by
  have he := mobilities hm hx
  rw [he.1]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (Real.log_le_log hm (le_add_of_nonneg_left hx)) hx) he.2.2.2.1

theorem Strip.bound (hu : Strip s δ μ T B U V G₀ W₀) (hs : Orders E s)
    (hd : 0 < δ) (hm : 0 < μ) :
    (∫ t, waveTotal s W₀ t ∂clock T) ≤ total μ (U 0) - (∫ x, U 0 x) * log μ := by
  have hs' : (∫ x, U 0 x) * log μ ≤ total μ (U T) := by
    rw [← hu.mass,← integral_mul_const]
    have ht : T ∈ Icc (0:ℝ) T := ⟨hu.path.length.le,le_rfl⟩
    exact integral_mono ((hu.path.int T ht).mul_const _)
      (hu.path.endpoint (regular B hm) ht) (fun x => lower hm _ (hu.path.range _ ht x).1)
  have hn : 0 ≤ ∫ t, localTotal μ U G₀ t ∂clock T := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact integral_nonneg (hu.local_nn hm ht)
  linarith only [hu.energy hs hd hm,hs',mul_nonneg hd.le hn]

theorem Strip.gradient_int (hu : Strip s δ μ T B U V G₀ W₀) (hm : 0 < μ) (hs : Orders E s)
    (hd : 0 < δ) :
    Integrable (localDensity μ U G₀) ((clock T).prod volume) := by
  refine (integrable_prod_iff hu.local_meas.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [hu.smooth] with t ht
    obtain ⟨_,_,_,h⟩ := ht
    have hh := test_int h.meas h.range (regular B hm).cont h.gradInt
    apply hh.congr
    apply Eventually.of_forall
    intro x
    simp only [localDensity,mobility]
    ring
  apply (hu.separate hs hd hm).1.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Real.norm_of_nonneg (hu.local_nn hm ht _),localTotal]

#print axioms Strip.energy
#print axioms Strip.gradient_int

end Entropy

end NonLocalLib.Application.E7Fifth
