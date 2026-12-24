module

public import NonLocalLib.Application.T2Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# T2 · Stability and time regularity of strong solutions

Du, Huang and LeFloch, arXiv:1611.08726v1, Theorem 4.10(a),(c),(d),
p. 19. The explicit variation seminorm is the uniform bound on spatial
translations in L¹ divided by the translation length.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Flow
open MeasureTheory Set Filter Topology Function Entropy

variable {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℝ → ℝ} {L T a b s t : ℝ}
  {U V : Field} {u v : ℝ → ℝ}

lemma time_lipschitz (f : Flux g L) (p : Solution μ g T 0 U) (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 t) {C : ℝ} (hc : variationBound U 0 C)
    (moment : Integrable (fun x : ℝ => |x|) μ) :
    (∫ x, |U t x - U s x|) ≤ (2 * L * C * ∫ h, |h| ∂μ) * (t-s) := by
  let M := 2 * L * C * ∫ h, |h| ∂μ
  let d := fun r => (∫ x, |U r x - U s x|) - M * (r-s)
  have st : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have cd : ContinuousOn d (Icc s t) :=
    ((distance_continuous p st).mono (Icc_subset_Icc hs.1 ht.2)).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  suffices h : d t ≤ d s by
    have hs0 : d s = 0 := by simp [d]
    rw [hs0] at h
    exact sub_nonpos.mp h
  apply backwards hs.2 cd
  intro r hr ε he
  have rt : r ∈ Ioc 0 T := ⟨lt_of_le_of_lt hs.1 hr.1, hr.2.trans ht.2⟩
  filter_upwards [Icc_mem_nhdsLT hr.1, self_mem_nhdsWithin, (tendsto_order.mp (p.equation r rt)).2 ε he]
    with z hz zr near
  have hz' : 0 < r-z := sub_pos.mpr (show z < r from zr)
  have err := (div_lt_iff₀ hz').mp near
  have bound : (∫ x, |rate μ g (U r) x|) ≤ M := rate_size f p rt hc moment
  have scale := mul_le_mul_of_nonneg_left bound hz'.le
  unfold d
  linarith [distance_step p st rt hz]

-- claim: T2-result-6@2
/-- For the same strong equation, order and initial constant bounds
propagate. A translation bound at time zero persists and controls the
L¹ Lipschitz constant by the first absolute moment alone. No comparison
with a different horizon or existence statement is included. -/
theorem strong_regularity (f : Flux g L) (p : Solution μ g T 0 U)
    (q : Solution μ g T 0 V) (ht : t ∈ Icc 0 T)
    (moment : Integrable (fun x : ℝ => |x|) μ) :
    (U 0 ≤ᵐ[volume] V 0 → U t ≤ᵐ[volume] V t) ∧
    (∀ l r : ℝ, l ≤ 0 → 0 ≤ r →
      (∀ᵐ x, U 0 x ∈ Icc l r) → ∀ᵐ x, U t x ∈ Icc l r) ∧
    (∀ C : ℝ, variationBound U 0 C →
      variationBound U t C ∧ ∀ s ∈ Icc 0 t,
        (∫ x, |U t x - U s x|) ≤ (2 * L * C * ∫ h, |h| ∂μ) * (t-s)) := by
  refine ⟨order_preserving f p q le_rfl ht, ?_,
    fun _ hc => ⟨variation f p ht hc, fun _ hs => time_lipschitz f p ht hs hc moment⟩⟩
  intro l r hl hr h
  have lo := order_preserving f (constant μ g T l) p hl ht (h.mono fun _ e => e.1)
  have hi := order_preserving f p (constant μ g T r) hr ht (h.mono fun _ e => e.2)
  filter_upwards [lo, hi] with x hx hy
  exact ⟨hx, hy⟩

#print axioms strong_regularity
end NonLocalLib.Application.T2.Flow
