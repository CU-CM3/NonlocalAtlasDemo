module

public import NonLocalLib.Application.E5ParabolicRetention
public import NonLocalLib.Application.E5ParabolicRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A normalized increase of the pressure bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open NonLocalLib.Kernel ImplicitFlow
open E6EulerSpatial E6EulerWeakStep
open E6Continue.Linear E6StepMoment
open E6MildTests E6Conservation E12Energy E5Tests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {x y z : E}
    {a b e j s t h k d c p m w l A B C D L M K H α β δ κ θ ε q r R : ℝ}
    {u v f g φ ψ : E → ℝ}
local notation "dim" => finrank ℝ E
local notation "α₁" => exponent E 1
local notation "bond" => jumps μ 1 c
variable {G P T : Energy (jumps μ 1 c)} {D₁ W₀ W₁ : E → ℝ}

variable {U V : ℕ → E → ℝ} {n i l₀ : ℕ} {τ : ℝ}

variable (hc : Plan μ c K p q B κ ε)

variable (hw : Cutoff μ c K R z φ) (hr : 0 < R) (hh : 0 < h)
    (hA : 0 < A) (hb : A ≤ b) (hs : Side b A e j)
    (hu : Track μ p c h U V)
    (hV : ∀ i ≤ n, Band μ z R b A ε (V i))
    (hW : B * (R^finrank ℝ E*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j (U 0)) φ)

namespace Plan
include hc hw hr hh hA hb hs

theorem raise (ht : Track μ p c h U V) (hn : Band μ z R b A ε (V (i+1)))
    (hψ : Window μ 1 c K (R/2) z ψ) (h₀ : 0 ≤ s) (hle : s ≤ t) (h₁ : t ≤ ε)
    (hd : t-s = ε*h/span p b κ R)
    (hI : B/2*(R^dim*gauge p b A) ≤ E5Tests.dual μ (gap (e^p) j (U (i+1))) φ)
    (hi : ∀ᵐ x ∂μ, x ∈ ball z R → A*s^q*φ x ≤ gap e j (V i) x) :
    ∀ᵐ x ∂μ, x ∈ ball z R → A*t^q*φ x ≤ gap e j (V (i+1)) x := by
  have ht₀ := h₀.trans hle
  have hp := hc.exponents
  have hk := hc.length
  have hε := hc.gain
  have hb' := hA.trans_le hb
  have ht' := h₁.trans hc.small
  have hV := ht.profile (i+1)
  have hw' : Touch μ c K R z (A*t^q) φ ψ (gap e j (V (i+1))) :=
    ⟨hw,hψ,by positivity,hr,(hn.gaps hs).mono fun _ h hh' => (h hh').1⟩
  have hl : A*t^q ≤ ε*A := by
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left
      ((power_unit hp.2.1 ⟨ht₀,by linarith⟩).trans h₁) hA.le
  refine hw'.advance hh hc.jump (hV.pressure_bound.gap _ _) (ht.step i e j)
    ((ht.profile i).state.gap _ _) (hV.state.gap _ _) ?_
    (hc.margin hw hr hV hn hs hA hb hl hI)
  filter_upwards [hi,hV.graph,(ht.profile i).graph] with x hx hx' hx''
  intro hy hδ
  have hx₀ := hx (ball_subset_ball (by linarith : R/2 ≤ R) hy)
  rw [gap,gap,hx'.2,hx''.2]
  apply (hs.between hp hA hb (hw.range x) h₀ hle ht' hx''.1 hx'.1 hx₀
    (sub_pos.mp hδ).le).trans_eq
  rw [hd]
  unfold span gauge
  field_simp

end Plan

end NonLocalLib.Application.E5Parabolic
