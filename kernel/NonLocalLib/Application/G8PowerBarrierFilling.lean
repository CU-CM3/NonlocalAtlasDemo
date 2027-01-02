module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierBridge
public import NonLocalLib.Application.G8PowerBarrierPacking
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · exponential coverage of the sampling region
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable {Ω : Set (Vec d)} {M a : ℝ} {μ : Measure (Vec d)}

variable {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {Z : ℕ → X → Vec d}

omit [IsProbabilityMeasure P] in
theorem empty_tail (S : Sample P μ Z) (hs : a*h^d ≤ μ.real (ball x (h/8))) (n : ℕ) :
    P.real (voidAt Z n (ball x (h/8))) ≤ Real.exp (-(a*n*h^d)) := by
  rw [S.probability n measurableSet_ball]
  have hb : μ.real (ball x (h/8)) ≤ 1 :=
    (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have he := (Real.one_sub_le_exp_neg (μ.real (ball x (h/8)))).trans
    (Real.exp_le_exp.mpr (neg_le_neg hs))
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hb) he n).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

theorem uncovered_bound (S : Sample P μ Z) (ho : IsOpen Ω) (hu : μ Ωᶜ = 0)
    (ha : 0 < a) (hm : Thick μ Ω a h) (hh : 0 < h) (hn : 1 ≤ n*h^d) :
    P.real {ω | ¬ Covered Ω (fun j => Z j ω) n h} ≤ n/a*Real.exp (-(a*n*h^d)) := by
  obtain ⟨t,ht,hcard,hcov⟩ := net ha hm hh hn
  let bad (i : Fin n) := Z i ⁻¹' Ωᶜ
  let U := ⋃ i ∈ (Finset.univ : Finset (Fin n)), bad i
  let W (x : Vec d) := voidAt Z n (ball x (h/8))
  have hU : P.real U ≤ 0 := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply Finset.sum_nonpos
    intro j _
    rw [Measure.real_def,show P (bad j) = μ Ωᶜ from
      (S.laws j).measure_preimage ho.measurableSet.compl.nullMeasurableSet,hu,ENNReal.toReal_zero]
  have hW : P.real (⋃ x ∈ t, W x) ≤ n/a*Real.exp (-(a*n*h^d)) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum (s := t) (fun x hx => empty_tail S (hm x (ht.1 x hx)) n)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have he : {ω | ¬ Covered Ω (fun j => Z j ω) n h} ⊆ U ∪ ⋃ x ∈ t, W x := by
    intro ω hω
    by_cases hx : ω ∈ U
    · exact .inl hx
    right
    by_contra hw
    apply hω
    constructor
    · intro i
      by_contra hi
      exact hx (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩)
    intro x hx'
    obtain ⟨y,hy,hd⟩ := hcov x hx'
    by_contra! hz
    apply hw
    refine mem_iUnion₂.mpr ⟨y,hy,mem_iInter₂.mpr ?_⟩
    intro j hj hq
    have hb : dist (Z j ω) y < h/8 := mem_ball.mp hq
    have hge : h/2 ≤ dist x (Z j ω) := hz ⟨j,Finset.mem_range.mp hj⟩
    linarith only [hd,hb,hge,hh,dist_triangle x y (Z j ω),dist_comm y (Z j ω)]
  exact (measureReal_mono he (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hU hW).trans_eq (zero_add _)))

end NonLocalLib.Application.G8.PowerBarrier
