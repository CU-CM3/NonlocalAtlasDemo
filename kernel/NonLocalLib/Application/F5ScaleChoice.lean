module

public import NonLocalLib.Application.F5ScaleExclude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two ends cannot both be reached in the smaller ball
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

variable {L B : ℝ}


def OneSide (E : Set X) (x e : X) (r c d ρ : ℝ) :=
  (∀ z ∈ edge E, dist z x < ρ*r → ⟪e,z⟫ ≤ c+d-ρ^2*d) ∨
  (∀ z ∈ edge E, dist z x < ρ*r → c-d+ρ^2*d ≤ ⟪e,z⟫)

theorem OneSide.same (h : OneSide E x e r c d ρ) (eq : edge E = edge F) :
    OneSide F x e r c d ρ := by
  simpa only [OneSide,eq] using h

variable [NeZero n]

theorem squeeze (P : Tuning n s α L δ ρ) (hs : 0 < s) (hs' : s < 1) (ha : α < s)
    (ho : MeasurableSet Ω) (he : MeasurableSet E) (hm : Minimal s Ω E) (hc : Clean E)
    (hΩ : ball x r ⊆ Ω) (h : Below E x e r c d) (hu : ‖e‖=1)
    (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ ρ*r) (hx : |⟪e,x⟫-c| ≤ d)
    (past : History Ω E x α L r d) : OneSide E x e r c d ρ := by
  unfold OneSide
  by_contra! hh
  obtain ⟨⟨y,hy,hy',hy₀⟩,⟨z,hz,hz',hz₀⟩⟩ := hh
  have h₁ := mass_at_bottom P hs hs' ha ho he hm hc hΩ h hu hr hd hd' past hz hz' hz₀
  have h₂ := mass_at_bottom P hs hs' ha ho he.compl (other hm) hc.other hΩ h.flip
    (by rwa [norm_neg]) hr hd hd' past.other (show y ∈ edge Eᶜ by rwa [edge_other]) hy'
    (by rw [inner_neg_left]; linarith)
  rw [center_neg] at h₂
  have hsum : (vol).real (centerBand x e r c d ρ ∩ E) +
      (vol).real (centerBand x e r c d ρ ∩ Eᶜ) = (vol).real (centerBand x e r c d ρ) :=
    measureReal_inter_add_sdiff he (center_finite _ _ _ _ _ _)
  have h₃ := exceeds P hu hx hr hd hd'
  rw [← hsum,add_mul] at h₃
  linarith only [h₁,h₂,h₃]

theorem clean_step (P : Tuning n s α L δ ρ) (hs : 0 < s) (hs' : s < 1) (ha : α < s)
    (ho : MeasurableSet Ω) (he : MeasurableSet E) (hm : Minimal s Ω E) (hc : Clean E)
    (hΩ : ball x r ⊆ Ω) (hu : ‖e‖=1) (hx : x ∈ edge E) (hr : 0 < r)
    (hd : 0 < d) (hd' : d ≤ ρ*r) (ht : d < δ*r)
    (past : History Ω E x α L r d) (h : Flat E x e r c d) : OneSide E x e r c d ρ := by
  have hx' := h x hx (by simpa using hr)
  rcases P.sep ho he hm hx hΩ hu hr hd ht h with h₁|h₂
  · exact squeeze P hs hs' ha ho he hm hc hΩ h₁ hu hr hd hd' hx' past
  exact (squeeze P hs hs' ha ho he.compl (other hm) hc.other hΩ h₂ hu hr hd hd'
    hx' past.other).same (edge_other E)

theorem translated_step (P : Tuning n s α L δ ρ) (hs : 0 < s) (hs' : s < 1) (ha : α < s)
    (ho : MeasurableSet Ω) (he : MeasurableSet E) (hm : Minimal s Ω E)
    (hΩ : ball x r ⊆ Ω) (hu : ‖e‖=1) (hx : x ∈ edge E) (hr : 0 < r)
    (hd : 0 < d) (hd' : d ≤ ρ*r) (ht : d < δ*r)
    (past : History Ω E x α L r d) (h : Flat E x e r c d) : OneSide E x e r c d ρ := by
  obtain ⟨F,hf,eq,hc⟩ := choose_clean he
  have ee := edge_common eq
  have h' : Flat F x e r c d := by simpa only [Flat,ee] using h
  exact (clean_step P hs hs' ha ho hf (min_eq ho he hm eq) hc hΩ hu
    (ee ▸ hx) hr hd hd' ht (past.same ee) h').same ee.symm

#print axioms translated_step

end NonLocalLib.Application.F5.FlatScale
