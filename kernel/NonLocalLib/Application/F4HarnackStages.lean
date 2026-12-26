module

public import NonLocalLib.Application.F4HarnackGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, uniform thresholds for iterative growth

A fixed geometric growth of the candidate height dominates both the
reciprocal-radius cost and the shrinking high-set volume. The radii
sum to an allowable interior travel distance.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {θ ε F K q J : ℝ}

def startRadius (q : ℝ) := (1-q)/8
def radius (q : ℝ) (k : ℕ) := startRadius q * q^k
def target (θ J : ℝ) (k : ℕ) := J*(1+θ/8)^k

structure Start (n : ℕ) (θ ε F K q J : ℝ) : Prop where
  range : q ∈ Ioo 0 1
  tall : 2 ≤ J
  fast : 1 ≤ (1+θ/8)*q^(n+2)
  fastPower : 1 ≤ (1+θ/8)^ε*q^n
  source : F ≤ θ/8*J*startRadius q^(n+2)
  measure : K*3^ε ≤ J^ε*startRadius q^n*V n/4

theorem start_exists (n : ℕ) (hθ : 0 < θ) (hε : 0 < ε)
    (hK : 0 < K) (F : ℝ) : ∃ q J, Start n θ ε F K q J := by
  have hp : 1 < 1+θ/8 := by linarith
  have h₀ : ∀ᶠ q : ℝ in 𝓝[<] 1, q ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have h₁ : ∀ᶠ q : ℝ in 𝓝[<] 1, 1 < (1+θ/8)*q^(n+2) :=
    (show Continuous (fun q : ℝ => (1+θ/8)*q^(n+2)) by fun_prop).continuousAt.continuousWithinAt
      |>.eventually (lt_mem_nhds (by simpa using hp))
  have h₂ : ∀ᶠ q : ℝ in 𝓝[<] 1, 1 < (1+θ/8)^ε*q^n :=
    (show Continuous (fun q : ℝ => (1+θ/8)^ε*q^n) by fun_prop).continuousAt.continuousWithinAt
      |>.eventually (lt_mem_nhds (by simpa using Real.one_lt_rpow hp hε))
  obtain ⟨q,hq,hq₁,hq₂⟩ := (h₀.and (h₁.and h₂)).exists
  have hr : 0 < startRadius q := div_pos (sub_pos.mpr hq.2) (by norm_num)
  have hv := V_pos n
  let c := θ/8*startRadius q^(n+2)
  let d := startRadius q^n*V n/4
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  let M := K*3^ε/d
  have hM : 0 < M := by unfold M; positivity
  let J := max 2 (max (F/c) (M^ε⁻¹))
  have hJ : 2 ≤ J := le_max_left _ _
  have hJ' : F/c ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hJ'' : M^ε⁻¹ ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨q,J,hq,hJ,hq₁.le,hq₂.le,?_,?_⟩
  · have h := (div_le_iff₀ hc).mp hJ'
    unfold c at h
    linarith
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) hJ'' hε.le
  rw [← Real.rpow_mul hM.le,inv_mul_cancel₀ hε.ne',Real.rpow_one] at hh
  have h := (div_le_iff₀ hd).mp hh
  unfold d at h
  linarith

theorem Start.stages (h : Start n θ ε F K q J) (hθ : 0 < θ) (k : ℕ) :
    radius q k ∈ Ioc 0 (1/8) ∧
    2 ≤ target θ J k ∧
    F ≤ θ/8*target θ J k*(radius q k)^(n+2) ∧
    K*3^ε ≤ (target θ J k)^ε*(radius q k)^n*V n/4 := by
  have hq := h.range.1
  have hq' := h.range.2
  have hJ : 0 < J := by linarith [h.tall]
  have hp : 1 < 1+θ/8 := by linarith
  have hp' : 0 < 1+θ/8 := by positivity
  have hr : 0 < startRadius q := div_pos (sub_pos.mpr hq') (by norm_num)
  have hv := V_pos n
  refine ⟨⟨mul_pos hr (pow_pos hq _),?_⟩,?_,?_,?_⟩
  · exact (mul_le_of_le_one_right hr.le (pow_le_one₀ hq.le hq'.le)).trans
      (by unfold startRadius; linarith)
  · exact h.tall.trans (le_mul_of_one_le_right hJ.le (one_le_pow₀ hp.le))
  · refine h.source.trans ?_
    have hh := le_mul_of_one_le_right (show 0 ≤ θ/8*J*startRadius q^(n+2) by positivity)
      (show 1 ≤ ((1+θ/8)*q^(n+2))^k from one_le_pow₀ h.fast)
    rw [mul_pow,pow_right_comm q (n+2) k] at hh
    rw [target,radius,mul_pow]
    linarith
  refine h.measure.trans ?_
  have hh := le_mul_of_one_le_right (show 0 ≤ J^ε*startRadius q^n*V n/4 by positivity)
    (show 1 ≤ ((1+θ/8)^ε*q^n)^k from one_le_pow₀ h.fastPower)
  rw [mul_pow,pow_right_comm q n k,← Real.rpow_mul_natCast hp'.le,mul_comm ε,
    Real.rpow_natCast_mul hp'.le] at hh
  rw [target,radius,Real.mul_rpow hJ.le (pow_nonneg hp'.le _),mul_pow]
  linarith

theorem stage_measure (hε : 0 < ε) (hA : 0 < A) (hN : 0 < J)
    (hc : 0 ≤ C) (h0 : 0 ≤ t) (hC : t+C ≤ A)
    (hK : 0 < K)
    (hh : K*3^ε ≤ J^ε*r^n*V n/4) :
    K*1^n*(t+C*1^σ)^ε*(J*A/3)^(-ε) ≤ r^n*V n/4 := by
  rw [one_pow,mul_one,Real.one_rpow,mul_one,Real.rpow_neg (by positivity : 0 ≤ J*A/3),
    ← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  rw [Real.div_rpow (by positivity : 0 ≤ J*A) (by norm_num : (0:ℝ) ≤ 3),
    Real.mul_rpow hN.le hA.le,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he := Real.rpow_le_rpow (add_nonneg h0 hc) hC hε.le
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ A^ε by positivity),
    mul_le_mul_of_nonneg_left he (show 0 ≤ K*3^ε by positivity)]

#print axioms Start.stages
#print axioms stage_measure

end NonLocalLib.Application.F4.Weak
