module

public import NonLocalLib.Application.F5LimitFamily
public import NonLocalLib.Application.F5LimitSegments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the lower phase on any fixed ball after dilation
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

structure Oriented (E F : Set X) (w : X) (s D d : ℝ) (j : ℕ) : Prop where
  measurable : MeasurableSet F
  clean : Clean F
  same : edge E = edge F
  minimal : Minimal s (ball 0 (2^j)) F
  side : Below F 0 w D 0 d
  unit : ‖w‖ = 1

theorem Oriented.reverse (h : Oriented E F w s D d j) :
    Oriented E Fᶜ (-w) s D d j :=
  ⟨h.measurable.compl,h.clean.other,h.same.trans (edge_other F).symm,
    other h.minimal,by simpa using h.side.flip,by simpa using h.unit⟩

theorem orient_one (P : Separation n s δ) (h : Rescaled E s α j)
    (hw : ‖w‖=1) (hr : 0 < D) (hd : 0 < d) (hd' : d < δ*D)
    (hΩ : D ≤ 2^j) (hu : Flat E 0 w D 0 d) :
    ∃ F, Oriented E F w s D d j := by
  obtain ⟨F,hf,eq,hc⟩ := choose_clean h.measurable
  have ee := edge_common eq
  have ht := min_eq measurableSet_ball h.measurable h.min eq
  have h₀ := h.atZero
  rw [ee] at h₀
  have fl : Flat F 0 w D 0 d := by simpa only [Flat,ee] using hu
  rcases P measurableSet_ball hf ht h₀ (ball_subset_ball hΩ) hw hr hd hd' fl with hk | hk
  · exact ⟨F,hf,hc,ee,ht,hk,hw⟩
  exact ⟨Fᶜ,hf.compl,hc.other,ee.trans (edge_other F).symm,other ht,hk,hw⟩

theorem sequence_choice {Y : Type*} [Nonempty Y] {P : ℕ → Y → Prop}
    (h : ∀ᶠ j in atTop, ∃ y, P j y) : ∃ z : ℕ → Y, ∀ᶠ j in atTop, P j (z j) := by
  refine ⟨fun j => if h : ∃ y, P j y then h.choose else Classical.ofNonempty,?_⟩
  filter_upwards [h] with j hj
  rw [dite_eq_left hj]
  exact hj.choose_spec

variable [NeZero n]

theorem Family.orient (h : Family s α A v k e u) (hd : 0 < D) :
    ∃ C > (0:ℝ), ∃ G : ℕ → Set X, ∀ᶠ j in atTop,
      Oriented (A j) (G j) (v j) s D (C*amplitude α (k j)) (k j) := by
  obtain ⟨δ,hδ,_,P⟩ := separation (n:=n) h.positive h.below
  obtain ⟨l,hl,_⟩ := choose_radius D
  let K := (1+tilt α) * ((2:ℝ)^l)^(1+α)
  have hp := tilt_pos h.exp_pos
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,sequence_choice (P:=fun j F =>
    Oriented (A j) F (v j) s D (K*amplitude α (k j)) (k j)) ?_⟩
  have hv := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp h.indices
  have hm := (h.small.const_mul K).eventually
    (eventually_lt_nhds (show K*0 < δ*D by rw [mul_zero]; positivity))
  filter_upwards [hm,hv.eventually (eventually_ge_atTop D),bound_dyadic h.positive h.below
    h.exp_pos h.indices h.scaled h.slabs l] with j hj hr hu
  refine orient_one P (h.scaled j) (h.unit j) hd (mul_pos hK (amp_pos _ _)) hj hr ?_
  intro x hx hdist
  rw [dist_zero_right] at hdist
  have h' := hu x hx (by linarith)
  rw [height,abs_div,abs_of_pos (amp_pos _ _),div_le_iff₀ (amp_pos _ _)] at h'
  rw [sub_zero]
  exact h'

end NonLocalLib.Application.F5.Passage
