module

public import NonLocalLib.Kernel.Fractional
public import NonLocalLib.Kernel.LocalPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring

/-!
# C13 · Local fractional integration by parts

Bellido, Cueto and Mora-Corral, Ann. I. H. Poincaré AN 37 (2020),
pp. 965–966. The increment convention is z = y − x. The local
seminorm in (19) integrates z over the whole Euclidean space.
-/

@[expose] public section

open NonLocalLib.Kernel NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Translation
open MeasureTheory Function
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Application.C13

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {s c : ℝ} {u : Space n → ℝ}

/-- In (19) only the first coordinate is restricted to a compact set. -/
def localJumps (s : ℝ) (u : Space n → ℝ) : Prop :=
  ∀ Ω : Set (Space n), IsCompact Ω →
    Integrable (jump s u) ((volume.restrict Ω).prod volume)

theorem localSlopes (hc : 0 ≤ c) (hs : 0 < s)
    (hu : StronglyMeasurable u) (hj : localJumps s u)
    (Ω : Set (Space n)) (hΩ : IsCompact Ω) :
    Integrable (uncurry (slope (kernel c s) u)) ((volume.restrict Ω).prod volume) := by
  apply integrable_slope hu (measurable_kernel c s)
  apply ((hj Ω hΩ).const_mul c).congr
  filter_upwards with p
  rw [norm_kernel hc hs, jump]
  ring

-- claim: C13-t3-6@1
/-- Theorem 3.6, pp. 965–966. From local L¹ and (19) in increment
coordinates, the fractional gradient is locally integrable and the two
global pairings against every compactly supported C¹ test are absolutely
integrable and opposite. Uses a strongly measurable representative and
any common nonnegative prefactor. The divergence uses the difference
formula. Identifying it with the principal value in Lemma 3.5 and fixing
the paper's normalization separately are outside this statement. -/
theorem localAdjoint [NeZero n] (hc : 0 ≤ c) (hs : 0 < s) (hs' : s < 1)
    (hu : StronglyMeasurable u) (hi : LocallyIntegrable u volume)
    (hj : localJumps s u) :
    LocallyIntegrable (gradient volume (kernel c s) u) volume ∧
    ∀ φ : Space n → Space n, ContDiff ℝ 1 φ → HasCompactSupport φ →
      Integrable (fun x => ⟪φ x, gradient volume (kernel c s) u x⟫) volume ∧
      Integrable (fun x => u x * divergence volume (kernel c s) φ x) volume ∧
      (∫ x, ⟪φ x, gradient volume (kernel c s) u x⟫) =
        -(∫ x, u x * divergence volume (kernel c s) φ x) := by
  have hsl := localSlopes hc hs hu hj
  refine ⟨locallyIntegrable_iff.mpr (fun Ω hΩ => integrable_gradient (hsl Ω hΩ)), ?_⟩
  intro φ hφ hcomp
  obtain ⟨B, hb⟩ := hcomp.exists_bound_of_continuous hφ.continuous
  obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcomp hφ one_ne_zero
  have hΩ : IsCompact (tsupport φ) := hcomp
  obtain ⟨ha, hg, he⟩ := Translation.local_parts hΩ.measurableSet
    (hi.integrableOn_isCompact hΩ) hφ.continuous.stronglyMeasurable
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx) hb (measurable_kernel c s)
    (odd c s) (majorant_integrable hs hs' c L B) (majorizes hc hs hl hb) (hsl _ hΩ)
  exact ⟨hg, ha, by rw [he, neg_neg]⟩

#print axioms localAdjoint

end NonLocalLib.Application.C13
