module

public import NonLocalLib.Application.F5LimitOuter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two curvature errors after division by the slab thickness
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {u : Space n → ℝ}
variable {A : ℕ → Set (Space n)} {v : ℕ → Space n} {k : ℕ → ℕ}
variable {G : ℕ → Set (Space n)} {P Q Z : ℕ → Space n}

variable [NeZero n]

theorem Family.bounds (h : Family s α A v k e u)
    (sep : Separation n s δ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hg : ∀ᶠ j in atTop, Oriented (A j) (G j) (v j) s D (C*amplitude α (k j)) (k j))
    (hq : Tendsto Q atTop (𝓝 x))
    (hp : ∀ᶠ j in atTop, Best (A j) (v j) α (k j) x w B r (Q j))
    (hB : 0 < B) (hr : 0 < r) (hd : ‖x‖+r < D)
    (ht : 0 < t) (ht' : t ≤ r/4) (hR : 1 ≤ R) :
    ∀ᶠ j in atTop,
      -(nearC n s B * t^(1-s) + outerC n s α δ (‖x‖+1) * R^(α-s)) ≤
        (truncated s t (G j) (Q j) - truncated s R (G j) (Q j)) / amplitude α (k j) := by
  have hm := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp h.indices
  have hs := (((h.small.const_mul 2).mul_const B).mul_const r).eventually
    (eventually_lt_nhds (by norm_num : (2*0*B)*r < 1/8))
  have hu := hq.norm.eventually (eventually_lt_nhds (by linarith : ‖x‖ < ‖x‖+1))
  filter_upwards [hg,hp,h.touches hg hq hp hB hr hd,hs,hu,
    hm.eventually (eventually_ge_atTop (‖x‖+1))] with j hj hb hv hl hx hk
  obtain ⟨f,hf⟩ := hv
  have h₁ := hj.outside h.positive h.exp_pos h.exp_lt sep hδ hδ' (h.scaled j)
    hb.1.1 hx.le hR
  have h₂ := hj.near h.positive h.below hB hr ht ht' (hx.trans_le hk) hl.le hf
  rw [le_div_iff₀ (amp_pos _ _)]
  linarith

theorem transmit {a b κ : ℝ} {v d : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 1)) (hl : Tendsto d atTop (𝓝 (2*b)))
    (hh : ∀ᶠ j in atTop, v j * (κ * (2*a)) ≤ d j) : κ*a ≤ b := by
  have m := le_of_tendsto_of_tendsto (hv.mul_const (κ*(2*a))) hl hh
  linarith

end NonLocalLib.Application.F5.Passage
