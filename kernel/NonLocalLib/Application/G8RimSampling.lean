module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8RimWindows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · Concentration in the cap and the inward disk
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

open G7Sampling Real

def target (h : ℝ) (j : Bool) := if j then cap h else inward h

theorem target_meas (h : ℝ) (j : Bool) : MeasurableSet (target h j) := by
  unfold target; split <;> exact measurableSet_ball

def hits {n : ℕ} (z : Fin n → Plane) (S : Set Plane) := Finset.univ.filter (fun k => z k ∈ S)

def scale (h : ℝ) := radius h^2/4

def loss (n : ℕ) (h : ℝ) := 4*n*exp (2-n*scale h^2)

def Enough {n : ℕ} (h : ℝ) (z : Fin n → Plane) :=
  (∃ i, z i ∈ cap h) ∧ (n:ℝ)*h^2/128 ≤ (hits z (inward h)).card

theorem likely {h : ℝ} (hh : 0 < h) (ht : h ≤ 1) (n : ℕ) :
    ∃ S : Set (Fin (n+1) → Plane), MeasurableSet S ∧
      1-loss (n+1) h ≤ (sample μ (n+1)).real S ∧ ∀ z ∈ S, Enough h z := by
  let a := scale h
  obtain ⟨hp,_,hr⟩ := radii hh ht
  have ha : 0 < a := by unfold a scale; positivity
  have hl : a ≤ 1 := by unfold a scale; nlinarith
  let g : Bool → Plane → Plane → ℝ := fun j _ => (target h j).indicator 1
  have hm (j : Bool) : Measurable (Function.uncurry (g j)) :=
    (measurable_const.indicator (target_meas h j)).comp measurable_snd
  have hb (j : Bool) (x y : Plane) : |g j x y| ≤ 1 := by
    simp [g,indicator]; split <;> norm_num
  have hv (j : Bool) (x : Plane) : ∫ y, g j x y^2 ∂μ ≤ 1^2*1*1 := by
    have hc (y : Plane) : g j x y^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa using hb j x y)
    simpa using integral_mono_of_nonneg (μ:=μ) (ae_of_all _ fun y => sq_nonneg (g j x y))
      (integrable_const ((1:ℝ)^2)) (ae_of_all _ hc)
  obtain ⟨S,hs,he,hg⟩ := concentration (μ:=μ) g hm hb ha hl one_pos one_pos
    zero_le_one hv n
  refine ⟨S,hs,?_,fun z hz => ?_⟩
  · unfold loss
    simp only [Fintype.card_bool,Nat.cast_ofNat,a,Nat.cast_add,Nat.cast_one,mul_one] at he ⊢
    linarith only [he]
  have hcount (j : Bool) :
      (n+1:ℕ)*μ.real (target h j)-((n:ℝ)+1)*2*a ≤ ((hits z (target h j)).card:ℝ) := by
    have hq := hg z hz 0 j
    rw [deviation] at hq
    dsimp only [g] at hq
    rw [integral_indicator_one (target_meas h j)] at hq
    have he' : (∑ i, (target h j).indicator (1:Plane → ℝ) (z i)) =
        ((hits z (target h j)).card:ℝ) := by
      simp only [hits,indicator,Pi.one_apply,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
        mul_one]
    rw [he'] at hq
    push_cast at hq ⊢
    linarith [(abs_le.mp hq).1]
  have hm' := hcount true
  have hn' := hcount false
  simp only [target,ite_true,Bool.false_eq_true,ite_false,cap_mass hh ht,
    inward_mass hh ht,Nat.cast_add,Nat.cast_one,a,scale] at hm' hn'
  have hv' : 0 < ((n:ℝ)+1)*radius h^2 := by positivity
  constructor
  · have hh' : 0 < ((hits z (cap h)).card:ℝ) := by linarith
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by exact_mod_cast hh' : 0 < (hits z (cap h)).card)
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  push_cast
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hr 2)
    (show 0 ≤ (n:ℝ)+1 by positivity)
  linarith

end NonLocalLib.Application.G8.Rim
