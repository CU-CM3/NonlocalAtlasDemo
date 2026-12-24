module

public import NonLocalLib.Application.N3EnergyClip
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The mixed bilinear form in positive displacements

Tao, Tian and Du (2017), (24). Each positive displacement
contributes once for each orientation. The zero extension
used for tests never introduces an exterior bond.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {δ : ℝ} {k v z η : ℝ → ℝ}

def bond (δ : ℝ) (v η : ℝ → ℝ) (s : ℝ) :=
  ∫ x, increment (body δ) v s x * increment (body δ) η s x

theorem increment_square (hv : Square v) (δ s : ℝ) :
    Square (increment (body δ) v s) :=
  ⟨(hv.meas (body_meas δ)).comp (measurable_const.prodMk measurable_id),
    hv.integrable (body_meas δ) s⟩

theorem bond_even (δ : ℝ) (v η : ℝ → ℝ) (s : ℝ) :
    bond δ v η (-s) = bond δ v η s := by
  have e (w : ℝ → ℝ) (x : ℝ) : increment (body δ) w (-s) (x+s) =
      -increment (body δ) w s x := by
    simp only [increment,add_neg_cancel_right,and_comm]
    split <;> ring
  unfold bond
  conv_lhs => rw [← integral_add_right_eq_self _ s]
  simp_rw [e,neg_mul_neg]

theorem bond_formula (p : Profile ℝ k) (hd : 0 < δ)
    (hv : EnergyField δ k v) (he : EnergyField δ k η) :
    Integrable (bond δ v η) (increments (kernel k δ)) ∧
    (∫ s, bond δ v η s ∂increments (kernel k δ)) = bilinear (body δ) k δ v η := by
  let G := fun s => ReflectedLoad.weight k δ s * bond δ v η s
  have prod : Integrable (fun t => gradient (body δ) k δ v t * gradient (body δ) k δ η t)
      ((volume : Measure ℝ).prod volume) :=
    ((finite_iff_gradient (body_meas δ) p hd hv.square).mp hv.finite).integrable_mul
    ((finite_iff_gradient (body_meas δ) p hd he.square).mp he.finite)
  have i : Integrable G := by
    have h := prod.integral_prod_left
    simp_rw [gradient_product p hd, integral_const_mul,finrank_self,Real.norm_eq_abs] at h
    exact h
  have j : IntegrableOn (fun s => G (0+s) + G (0-s)) (Ioi 0) :=
    ((i.comp_add_left 0).add (i.comp_sub_left 0)).integrableOn
  have e (s : ℝ) (hs : 0 < s) :
      2*(kernel k δ s : ℝ)*bond δ v η s = G (0+s)+G (0-s) := by
    unfold G ReflectedLoad.weight scaled
    rw [kernel_eq p hd hs.le,zero_add,zero_sub,abs_neg,abs_of_pos hs,bond_even]
    norm_num
    ring
  obtain ⟨a,b⟩ := (kernel_radial p hd).transfer (g := bond δ v η) j e
  refine ⟨a,b.trans ((halves i 0).trans ?_)⟩
  rw [bilinear_shift (body_meas δ) p hd hv.square he.square hv.finite he.finite]
  simp only [finrank_self,Real.norm_eq_abs,G,bond,ReflectedLoad.weight]

/-- The test has the same order as the field it clips. -/
theorem bond_sign (hv : Square v) (hz : Square z) {σ : ℝ}
    (he : Square (clipped σ v z)) (δ s : ℝ) :
    0 ≤ σ*bond δ v (clipped σ v z) s + bond δ z (clipped σ v z) s := by
  have i := increment_square he δ s
  have j := (increment_square hv δ s).product i
  have l := (increment_square hz δ s).product i
  unfold bond
  rw [← integral_const_mul,← integral_add (j.const_mul σ) l]
  apply integral_nonneg
  intro x
  simp only [increment]
  split
  · let a := σ*v (x+s) + z (x+s)
    let b := σ*v x + z x
    have h : 0 ≤ (a-b)*(clip a-clip b) := by
      rcases le_total a b with ab|ba
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ab) (sub_nonpos.mpr (clip_mono ab))
      · exact mul_nonneg (sub_nonneg.mpr ba) (sub_nonneg.mpr (clip_mono ba))
    exact h.trans_eq (by unfold a b clipped;ring)
  · simp

#print axioms bond_formula
#print axioms bond_sign

end NonLocalLib.Application.N3.Mixed
