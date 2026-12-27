module

public import NonLocalLib.Application.E3ExcessNear
public import NonLocalLib.Application.E3ExcessDistant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Restore the actual ball mean after an arbitrary translation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

variable {Φ : ℝ → ℝ}
open E3Signed

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

theorem Control.center (h : Control μ p σ (delta u c) o R H) (hp : 1 < p)
    (hR : 0 < R) (hH : 0 < H) (hu : Space (μ.restrict (ball o R)) p (dim E+σ) u)
    (ht : Remote μ p (dim E+σ) u) (hg : Integrable (gain p (dim E+σ)) μ)
    (hK : 0 < K) (hk : Price μ p σ K) :
    globalValue μ p σ u o R ≤ 2*(K*H) := by
  let _ := finite_ball μ o R
  have hv := translated_space hp hu c
  have h₀ := (mean_shift (space_integrable hu hp) hR c).trans (h.first hp hR hH hv)
  have ht' : Remote μ p (dim E+σ) (delta u c) := ht.shift hu.measurable hp hg c
  have hb : Control μ p σ (delta (delta u c) (ballMean μ u o R-c)) o R (K*H) :=
    ⟨h.local_shift hp hH hv hK hk h₀,h.tail_shift hp hR hH ht' hg hK hk h₀⟩
  rw [show delta (delta u c) (ballMean μ u o R-c) = delta u (ballMean μ u o R) by
    funext x;simp only [delta,sub_sub_sub_cancel_right]] at hb
  exact hb.to_global hp hR (mul_pos hK hH).le

theorem scaled (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hi : ball o R ⊆ Ω) (hr : 0 < r) (hr' : r ≤ R) (hD : 0 < D)
    (hle : R ≤ D*r) (hH : 0 < H) (h : Control μ p σ (delta u c) o R H)
    (hK : 0 < K) (hk : Loss μ p D K) (hC : 0 < C) (hc : Price μ p σ C) :
    globalValue μ p σ u o r ≤ 2*(C*(K*H)) := by
  have hg : Integrable (gain p (dim E+σ)) μ :=
    gain_int μ (lt_add_of_pos_right _ hs) (add_lt_add_right hs' _)
  have hv := hu.shift hp hg c
  have h' := h.shrink hp hs hr hr' hD hle hH (hv.inside o R hi) hv.tail hK hk
  exact h'.center hp hr (mul_pos hK hH)
    (hu.inside o r ((ball_subset_ball hr').trans hi)) hu.tail hg hC hc

end NonLocalLib.Application.E3.Excess
