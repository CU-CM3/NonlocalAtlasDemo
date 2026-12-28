module

public import NonLocalLib.Application.H5PathStartProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Full age composition and support along sample paths

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1709–1710 and 1721.
DOI 10.1214/13-AOP905.
The Markov test with f = 1 proves attainability of the conditional
normalization. Formula (3.2) itself sets the answer to zero when
the conditioning tail vanishes at a positive age.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}

open Classical
variable {J : X × ℝ → Flow X}
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

theorem JumpStarts.compose (h : JumpStarts L J du K) (hc : Canonical A L)
    (has : a ≤ s) (hst : s ≤ t)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ z, |Function.uncurry f z| ≤ C)
    (x : X) (hv : 0 ≤ v) :
    advance K L a s (advance K L s t f) x v = advance K L a t f x v := by
  apply age_compose f has hst hv (fun _ hp => h.marks.finite _ _ hp)
  · intro hp
    refine reward_integrable (K:=fun y => K (y,a-v)) (C:=C) ?_ ?_ (h.marks.finite _ _ hp) _
    · exact (hc.measurable_start h.meas hf true).comp
        ((measurable_fst.prodMk (measurable_const.sub measurable_snd)).prodMk measurable_const)
    exact fun u _ y => hc.bound hb true (t-u) t y
  exact fun _ ha x => h.restart hc hst hf hb ha x

omit [ProperSpace X] [BorelSpace X] in
theorem JumpStarts.ones (h : JumpStarts L J du K) (hc : Canonical A L)
    (hst : s ≤ t) (x : X) (hv : 0 ≤ v) :
    advance K L s t (fun _ _ => 1) x v = 1 ↔
      v = 0 ∨ 0 < K (x,s-v) (tail v) :=
  age_preserves_one_iff hst hv (fun hp => h.marks.finite _ _ hp)
    (fun _ _ _ => hc.one _ _ _ _)

theorem JumpStarts.normalized (h : JumpStarts L J du K) (hc : Canonical A L)
    (hz : z.2 ≤ s) (hst : s ≤ t) :
    ∀ᵐ p ∂L z, Function.uncurry (advance K L s t (fun _ _ => 1)) (pair true s p) = 1 := by
  have := (hc.laws z).prob
  have hs := (h.usual z).epoch_stops (h.adapted z) (hc.regular z) s
  have hm : early (J z) (epoch s) ≤ (Subtype.instMeasurableSpace : Info X) :=
    fun B hB => ((h.usual z).before_stop hs B hB).1
  have he := h.condition hc hz hst (f:=fun _ _ => 1) (C:=1)
    (show Measurable (fun _ : X × ℝ => (1:ℝ)) from measurable_const)
    (by intro x; simp [Function.uncurry])
  have hi : lags true t (fun _ _ => (1:ℝ)) (X:=X) = fun _ => 1 := rfl
  rw [hi,condExp_const hm] at he
  exact he.symm

theorem JumpStarts.support (h : JumpStarts L J du K) (hc : Canonical A L)
    (hz : z.2 ≤ s) :
    ∀ᵐ p ∂L z, (pair true s p).2 = 0 ∨
      0 < K (tip true s p) (tail (pair true s p).2) := by
  filter_upwards [h.normalized hc hz le_rfl,hc.regular z,(hc.laws z).initial] with p h₀ hp hi
  have hv : 0 ≤ (pair true s p).2 := sub_nonneg.mpr
    (hp.last_le ((congrArg Prod.snd hi).le.trans hz))
  have he := (h.ones hc (s:=s) le_rfl (pair true s p).1 hv).mp h₀
  have ht : ((pair true s p).1,s-(pair true s p).2) = tip true s p := by
    simp [pair]
  rw [ht] at he
  exact he

#print axioms JumpStarts.compose
#print axioms JumpStarts.support

end NonLocalLib.Application.H5Path
