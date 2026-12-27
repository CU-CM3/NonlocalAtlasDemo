module

public import NonLocalLib.Application.F5ScaleSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single relative threshold for all translated thin strips
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


theorem far_point (he : MeasurableSet E) (hx : |⟪e,x⟫-c| ≤ d)
    (hv : (vol).real (zone x e r (2*d)) < (vol).real (E ∩ ball x r)) :
    ∃ p ∈ Blowup.phase E, dist p x < r ∧ d < |⟪e,p⟫-c| := by
  by_contra! h
  apply hv.not_ge
  apply ENNReal.toReal_mono (zone_finite _ _ _ _)
  apply measure_mono_ae
  filter_upwards [on_support he] with p hp
  intro h₁
  refine ⟨h₁.2,?_⟩
  change |⟪e,p-x⟫| ≤ 2*d
  rw [inner_sub_right,abs_le]
  obtain ⟨h₂,h₃⟩ := abs_le.mp (h p (hp h₁.1) h₁.2)
  obtain ⟨h₄,h₅⟩ := abs_le.mp hx
  constructor <;> linarith

def Separation (n : ℕ) (s δ : ℝ) :=
  ∀ {Ω E : Set (Space n)}, MeasurableSet Ω → MeasurableSet E → Minimal s Ω E →
    ∀ {x e : Space n} {r c d : ℝ}, x ∈ edge E → ball x r ⊆ Ω → ‖e‖=1 → 0 < r →
    0 < d → d < δ*r → Flat E x e r c d → Below E x e r c d ∨ Below Eᶜ x e r c d

theorem separation [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ Separation n s δ := by
  obtain ⟨a,ha,h⟩ := density n hs hs'
  have hK := pack_nonneg n
  let D := 2*(packConstant n+1)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨min 1 (a/D),by positivity,min_le_left _ _,?_⟩
  intro Ω E ho he hm x e r c d hx hi hu hr h₁ h₂ hf
  have ht : packConstant n * (2*d/r) < a := by
    have hp := (div_lt_iff₀ hr).mpr
      (h₂.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le))
    have h₃ := (lt_div_iff₀ hd).mp hp
    rw [mul_div_assoc]
    unfold D at h₃
    linarith only [h₃,div_pos h₁ hr]
  have hv := (volume_zone x hu hr (by positivity : 0 < 2*d)).trans_lt
    (mul_lt_mul_of_pos_left ht (by positivity))
  rw [mul_comm _ a] at hv
  have hm' := (h Ω E he x hx r hr).2 ho hm
  have hx' := hf x hx (by simpa using hr)
  obtain ⟨p,hp,hp',lp⟩ := far_point he hx' (hv.trans_le (hm'.1 (inter_subset_right.trans hi)))
  obtain ⟨q,hq,hq',lq⟩ := far_point he.compl hx' (hv.trans_le (hm'.2 (inter_subset_right.trans hi)))
  exact orient he hf hp hq hp' hq' lp lq

end NonLocalLib.Application.F5.FlatScale
