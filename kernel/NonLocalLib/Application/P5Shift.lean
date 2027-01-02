module

public import NonLocalLib.Application.P5SignedForm
public import NonLocalLib.Application.P5State
public import NonLocalLib.Application.P5SignedLimit
public import NonLocalLib.Kernel.CompactPairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · Compactness of the signed part on the constrained graph

In the regular branch use the actual zero of the signed integral and
the full collar. The leading kernel need not be integrable for this
argument. In the singular branch the displacement map is compact.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

open SignedEquilibrium BoundedAverage

variable {a : ℝ → ℝ}

def Collar (Ω U : Set (V d)) (a : ℝ → ℝ) :=
  ∃ D : ℝ, 0 < D ∧ (∀ r, D ≤ r → a r = 0) ∧
    (∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω) ∧
    (∫ z in ball (0:V d) D, a ‖z‖) = 0

def shift (J : State Ω U ρ →L[ℝ] H Ω) (B : H Ω →L[ℝ] H Ω →L[ℝ] ℝ) :
    H Ω →L[ℝ] State Ω U ρ →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ J).comp B

theorem confined_J (v : State Ω U ρ) : Confined U (J Ω U ρ v) :=
  (stays (ρ:=ρ) (Ω:=Ω) (U:=U) v).confined

theorem Region.zero_compact (h : Region Ω U ρ) (ha : Signed d a) (hc : Collar Ω U a)
    {D : State Ω U ρ →L[ℝ] State Ω U ρ →L[ℝ] ℝ}
    (he : ∀ u v, D u v = negativeF a (J Ω U ρ u) (J Ω U ρ v)) :
    IsCompactOperator D := by
  obtain ⟨R,_,hs,hd,hz⟩ := hc
  have hm : signedMass d a R = 0 := by rw [signedMass,hz,mul_zero]
  have : IsFiniteMeasure (fieldMeasure Ω) := isFiniteMeasure_restrict.mpr h.bounded.measure_lt_top.ne
  apply compact_of_vanishes
  intro u v M N hu hw hv
  let j := J Ω U ρ
  have hn (n : ℕ) : ‖j (u n)‖ ≤ ‖j‖ * M :=
    (j.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _))
  have hp (n : ℕ) : ‖j (v n)‖ ≤ ‖j‖ * N :=
    (j.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))
  have hw' : WeakZero (fun n => j (u n)) := by
    intro y
    have w' (x) : Tendsto (fun n => ⟪u n,x⟫) atTop (𝓝 ⟪(0:State Ω U ρ),x⟫) := by
      rw [inner_zero_left]
      exact hw x
    have ht := weak_test w' ((innerSL ℝ y).comp j)
    change Tendsto (fun n => ⟪y,j (u n)⟫) atTop (𝓝 ⟪y,j 0⟫) at ht
    simpa only [real_inner_comm y,map_zero,inner_zero_right] using ht
  have ht := ((signed_limit ha.measurable ha.integrable hn hw' hp).const_mul 2).neg
  rw [mul_zero,neg_zero] at ht
  apply ht.congr
  intro n
  rw [he,ha.symm,negativeF,(confined_J (v n)).split h.domain.measurableSet hd
    ha.measurable ha.integrable hs,hm,zero_mul,sub_zero]

theorem Region.shift_exists (h : Region Ω U ρ) (ha : Signed d a) :
    ∃ G : H Ω →L[ℝ] State Ω U ρ →L[ℝ] ℝ,
      (∀ z v, G z v = negativeF a z (J Ω U ρ v)) ∧
      (Singular d ρ ∨ Collar Ω U a → IsCompactOperator (G.comp (J Ω U ρ))) := by
  obtain ⟨B,hB⟩ := ha.form Ω
  let j := J Ω U ρ
  refine ⟨shift j B,fun _ _ => hB _ _,?_⟩
  rintro (hr|hc)
  · exact (compact_through (h.compactJ hr)).clm_comp ((ContinuousLinearMap.precomp ℝ j).comp B)
  exact h.zero_compact ha hc (fun _ _ => hB _ _)

end NonLocalLib.Application.P5
