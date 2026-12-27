module

public import NonLocalLib.Application.F5ScaleReflection
public import NonLocalLib.Application.F5ScaleSeparation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cancellation outside a strip with no choice of orientation across scales
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


def Paired (E : Set X) (q e : X) (R d : ℝ) :=
  ∀ z : X, ‖z‖ < R → d < |⟪e,z⟫| → 0 ≤ symm E q z

theorem upper_opposite (hc : Clean E) (h : Below E q e R ⟪e,q⟫ d) :
    Paired E q e R d := by
  have hit (z : X) (hz : ‖z‖ < R) (hl : ⟪e,z⟫ < -d) : 0 ≤ symm E q z := by
    apply symm_hit
    by_contra he
    have hh := h.1 (q+z) (hc.2 he) (by simpa [dist_eq_norm] using hz)
    rw [inner_add_right] at hh
    linarith only [hh,hl]
  intro z hz h'
  rcases lt_abs.mp h' with ht|ht
  · rw [← symm_neg]
    exact hit (-z) (by simpa) (by rw [inner_neg_right]; linarith)
  exact hit z hz (by linarith)

theorem outside (hu : ‖e‖=1) (hd : R ≤ d) : Paired E q e R d := by
  intro z hz he
  have h := abs_real_inner_le_norm e z
  rw [hu,one_mul] at h
  exact (he.not_ge (h.trans (hz.le.trans hd))).elim

theorem paired (sep : Separation n s δ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ho : MeasurableSet Ω) (he : MeasurableSet E) (hm : Minimal s Ω E)
    (hc : Clean E) (hq : q ∈ edge E) (hu : ‖e‖=1) (hr : 0 < R) (hd : 0 < d)
    (h : d < R → ball q R ⊆ Ω ∧ Flat E q e R ⟪e,q⟫ (δ*d)) :
    Paired E q e R d := by
  rcases le_or_gt R d with hl|hl
  · exact outside hu hl
  obtain ⟨hi,hf⟩ := h hl
  have ha := sep ho he hm hq hi hu hr (mul_pos hδ hd) (mul_lt_mul_of_pos_left hl hδ) hf
  have hw := mul_le_of_le_one_left hd.le hδ'
  intro z hz ht
  rcases ha with h₁|h₁
  · exact upper_opposite hc h₁ z hz (hw.trans_lt ht)
  have h₂ : Below E q (-e) R ⟪-e,q⟫ (δ*d) := by
    rw [inner_neg_left]
    simpa using h₁.flip
  exact upper_opposite hc h₂ z hz (by rw [inner_neg_left,abs_neg]; exact hw.trans_lt ht)

end NonLocalLib.Application.F5.FlatScale
