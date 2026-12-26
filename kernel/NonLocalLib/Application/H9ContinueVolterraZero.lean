module

public import NonLocalLib.Application.H9ContinueVolterraGamma
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Annihilation of the fifth primitive of a homogeneous trajectory
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

variable [CompleteSpace E] {u : ℝ → E}

theorem homogeneous_zero_convolution (h : Stable k α cfl β θ) (hm : sectorial M)
    (ht : 0 < t) (hu : ContinuousOn u (Icc 0 t))
    (he : ∀ r ∈ Ioc 0 t, graph M (fracI α u r) (u r)) :
    duhamel (gammaKernel E (1+α+α)) u t = 0 := by
  have hi : IntegrableOn u (Ioo 0 t) := hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hc := impulse_cont h hm (show 1 ≤ (1:ℕ) from le_rfl)
  have hh := duhamel_frac hc hu h.pos ht
  have hp := lt_add_of_pos_right (1:ℝ) h.pos
  rw [← frac_gammaKernel h hp h.pos,← duhamel_frac (gammaKernel_cont h hp) hu h.pos ht]
  rw [duhamel,duhamel] at hh
  rw [← sub_eq_zero,← integral_sub (duhamel_frac_int hc hu h.pos ht)
    (duhamel_inner_int hc hi h.pos ht)] at hh
  refine Eq.trans ?_ hh
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hx := graph.left_impulse h hm (he r ⟨hr.1,hr.2.le⟩) (show 1 ≤ (1:ℕ) from le_rfl) (t-r)
  rw [Nat.cast_one] at hx
  exact hx.symm

theorem homogeneous_zero_tail (h : Stable k α cfl β θ) (hm : sectorial M)
    (ha : α < 2) (ht : 0 < t) (hu : ContinuousOn u (Icc 0 t))
    (he : ∀ r ∈ Ioc 0 t, graph M (fracI α u r) (u r)) :
    taylorTail u 5 t = 0 := by
  have hi : IntegrableOn u (Ioo 0 t) := hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp : 1 < 1+α+α := by linarith [h.pos]
  have hq : 0 < 4-α-α := by linarith
  have hx := gamma_duhamel h hp hq hi ht
  have hz : fracI (4-α-α) (duhamel (gammaKernel E (1+α+α)) u) t = 0 := by
    rw [fracI]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun s hs => ?_)
    have ht' := sub_pos.mpr hs.2
    have hle := sub_le_self t hs.1.le
    have hr := homogeneous_zero_convolution h hm ht'
      (hu.mono (Icc_subset_Icc le_rfl hle)) (fun _ hx => he _ (Ioc_subset_Ioc le_rfl hle hx))
    rw [hr,smul_zero]
  rw [hx,show 1+α+α+(4-α-α) = ((4:ℕ):ℝ)+1 by norm_num] at hz
  refine Eq.trans ?_ hz
  rw [taylor_integral u 4]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only [gammaKernel]
  rw [divided_gamma 4 (sub_pos.mpr hs.2)]
  rfl

#print axioms homogeneous_zero_tail

end NonLocalLib.Application.H9Continue
