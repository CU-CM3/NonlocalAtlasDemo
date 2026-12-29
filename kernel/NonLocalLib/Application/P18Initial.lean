module

public import NonLocalLib.Kernel.SliceUpperGlobal
public import NonLocalLib.Application.P18Translations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Initial energy control including the convex body's outgoing bonds -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18Translations
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.FractureScale

open scoped ENNReal RealInnerProductSpace

variable {U : Set (Body 2)}
variable {f J : ℝ → ℝ} {a b K : ℝ}


open NonLocalLib.Kernel.Trajectory
variable {ρ T : ℝ} {load : ℝ → SliceField U ℝ} {q : Body 2}
    {u v A₀ g : ℕ → ℝ → SliceField U ℝ} {δ : ℕ → ℝ}

-- claim: P18-t3-1@2
/-- From the one-dimensional consequences of the initial SBV
condition, including finite integrated interior line cost, derive
the required bound at every horizon. Outgoing bonds are included.
The passage from planar SBV data to initial lines and the reverse
geometric reconstruction at later times are still separate. -/
theorem from_initial_slices
    (hq : ‖q‖ = 1) (hK : 0 ≤ K) (hj : Measurable J)
    (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ∈ Icc 0 K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hm : ∀ n, Motion ρ T load (stored U J f (δ n)) (u n) (v n) (A₀ n) (g n))
    (hu : ∀ n, u n 0 = u 0 0) (hv : ∀ n, v n 0 = v 0 0)
    (hconv : Convex ℝ U)
    (hinit : (transverse 2).sliceInput (bondMeasure 2 1 J) (direction q)
      U a b (zeroOutside (u 0 0)))
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖u n t y‖ ≤ M) :
    ∃ (x : ℝ → SliceField U ℝ) (φ : ℕ → ℕ) (R : ℝ),
    StrictMono φ ∧ ContinuousOn x (Icc 0 T) ∧
    TendstoUniformlyOn (u ∘ φ) x atTop (Icc 0 T) ∧ 0 < R ∧
    ∀ t ∈ Icc 0 T,
    let e := direction q
    let ν := lineMeasure (bondMeasure 2 1 J) e
    (∀ᵐ p ∂ν, FiniteSBV (windowSet U e p) ((transverse 2).sectionAt e (x t) p) ∧
      MemLp ((transverse 2).sectionAt e (x t) p) ∞ (volume.restrict (windowSet U e p))) ∧
    UpperBound ν (fun p => griffith (windowSet U e p) a b ((transverse 2).sectionAt e (x t) p))
      (ENNReal.ofReal R) := by
  obtain ⟨B,hB,hcost⟩ := (transverse 2).convex_budget hq zero_le_one hK hj
    (fun t h => (hJ t h).2) hc hf ha hr ht hU hconv hb (zero_meas hU _) hinit
  have h₀ (n : ℕ) : stored U J f (δ n) (u 0 0) ≤ B := by
    rw [← ENNReal.ofReal_le_ofReal_iff hB,actual_energy hb hc hf ha hr ht hJ (hd n)]
    exact hcost _ (hd n)
  exact compact_evolution hq hK hj hJ hc hf ha hr ht hU hb hd hdl hρ hload hm hu hv h₀ hbound

#print axioms from_initial_slices
end NonLocalLib.Application.P18Translations
