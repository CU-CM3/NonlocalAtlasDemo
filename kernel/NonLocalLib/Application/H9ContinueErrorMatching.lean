module

public import NonLocalLib.Application.H9ContinueErrorBelow
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The velocity-independent constant and the first forcing term coincide
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

variable {u₀ b : ℕ → ℂ}

def startingPart (k : ℕ) (u₀ : ℕ → ℂ) (z : ℂ) :=
  ∑ i ∈ range (k-1), z^i * u₀ (i+1)

def driftPart (k : ℕ) (z : ℂ) :=
  ∑ i ∈ range (k-1), (1-z)^i / ((i:ℂ)+2)

theorem starting_below (k : ℕ) (u₀ : ℕ → ℂ) : below (k-1) (startingPart k u₀) :=
  below.sum (A := fun i z => z^i * u₀ (i+1)) (range (k-1))
    (fun _ hi => below.monomial (mem_range.mp hi) _)

theorem drift_below (k : ℕ) : below (k-1) (driftPart k) :=
  ⟨fun i => ((i:ℂ)+2)⁻¹,fun z => by simp only [driftPart,div_eq_inv_mul]⟩

theorem correction_starting (k : ℕ) (u₀ : ℕ → ℂ) (z : ℂ) :
    correction k u₀ z = z * startingPart k u₀ z := by
  rw [correction,prefixSum,sum_range_succ',startingPart,Finset.mul_sum]
  simp only [smul_eq_mul,noInitial,Nat.succ_ne_zero,ite_false,ite_true,mul_zero,add_zero,
    pow_succ',mul_assoc]

theorem factor_drift (hk : 1 ≤ k) (z : ℂ) :
    factor k z = 1 + (1-z) * driftPart k z := by
  unfold factor driftPart
  conv_lhs => rw [← Nat.sub_add_cancel hk,sum_range_succ']
  rw [Finset.mul_sum,add_comm]
  simp only [Nat.cast_add,Nat.cast_one,pow_zero,Nat.cast_zero,zero_add,div_one]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ',← mul_div_assoc,show (j:ℂ)+1+1=j+2 by ring]

theorem moment_one (hz : z ≠ 1) : moment 1 z = z / (1-z)^2 := by
  have hd := ((hasDerivAt_id' z).const_sub (1:ℂ)).inv (sub_ne_zero.mpr hz.symm)
  rw [show moment 1 z = z * deriv (moment 0) z from rfl]
  have he : moment 0 = (fun z : ℂ => 1-z)⁻¹ := by funext x; simp [moment]
  rw [he,hd.deriv]
  ring

theorem forcing_difference (hk : 1 ≤ k) (u₀ b : ℕ → ℂ) (hz : z ≠ 1) :
    waveMoment k 1 b z - correctedConstant k u₀ z =
    z * (driftPart k z + startingPart k b z - startingPart k u₀ z) := by
  rw [waveMoment,correctedConstant,correction_starting,correction_starting,
    bdf_factor,factor_drift hk,moment_one hz]
  simp only [Nat.factorial_one,Nat.cast_one,div_one]
  field_simp [sub_ne_zero.mpr hz.symm]
  ring

theorem atOne.sub {H L : ℂ → ℂ} (h : atOne n H) (g : atOne n L) :
    atOne n (fun z => H z - L z) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h,g] with z hz hg
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hz hg)

theorem forcing_match (hk : 1 ≤ k) (h₃₀ : atOne k (fun z => mu k u₀ z - 1))
    (h₃₂ : atOne k (defect k 1 (waveMoment k 1 b))) :
    EqOn (waveMoment k 1 b) (correctedConstant k u₀) {(1:ℂ)}ᶜ := by
  let P := fun z => driftPart k z + startingPart k b z - startingPart k u₀ z
  have hp : below (k-1) P := ((drift_below _).add (starting_below _ _)).sub (starting_below _ _)
  have he := h₃₂.sub (show atOne k (defect k 1 (correctedConstant k u₀)) by
    rw [corrected_defect]; exact h₃₀)
  have hd : atOne (k-1) (fun z => (factor k z*z) * P z) := by
    have hh : atOne (k-1+1) ((fun z => defect k 1 (waveMoment k 1 b) z -
      defect k 1 (correctedConstant k u₀) z)) := by rw [Nat.sub_add_cancel hk]; exact he
    apply hh.cancel
    intro z hz
    unfold defect P
    rw [pow_one,sub_sub_sub_cancel_right,← mul_sub,forcing_difference hk u₀ b hz,bdf_factor]
    ring
  have h := hp.vanish ((factor_continuous k).mul continuous_id)
    (by simp [factor_one hk]) hd
  intro z hz
  rw [← sub_eq_zero,forcing_difference hk u₀ b hz,show driftPart k z + startingPart k b z - startingPart k u₀ z = 0 from h z,mul_zero]

#print axioms forcing_match

end NonLocalLib.Application.H9Continue
