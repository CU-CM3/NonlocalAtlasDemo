module

public import NonLocalLib.Application.S12DualExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# S12 · A mesh-independent pair of scalar norm estimates
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set MeasureTheory Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {h : ι → ℝ} {k l : ι → ℤ}


theorem expansion_lower (hh : ∀ i, 0 < h i)
    (S : Finset (ι → ℤ)) (c : (ι → ℤ) → ℝ) :
    ((576:ℝ)^Fintype.card ι)⁻¹ * (∏ i, h i) * (∑ k ∈ S, c k ^ 2) ≤
      ∫ x, expansion factor h S c x * expansion factor h S c x := by
  let F := expansion factor h S c
  let G := expansion dualFactor h S c
  let B : ℝ := 576^Fintype.card ι
  have hb : B ≠ 0 := by unfold B; positivity
  have m : ∀ {d : ℝ}, 0 < d → ∀ k l : ℤ, (∫ t, dualFactor d t k * factor d t l) =
      if k=l then 1*d else 0 := by
    intro d hd k l
    simpa only [one_mul] using pair_factor hd k l
  have e := expansion_diagonal hh coupled_mixed m S c
  rw [one_pow,one_mul] at e
  have p := expansion_diagonal hh coupled_dual (A:=576) pair_dual S c
  have u := (expansion_integrable hh coupled_mixed S c).const_mul (2*B⁻¹)
  have v := (expansion_integrable hh coupled_dual S c).const_mul (B⁻¹^2)
  have w := expansion_integrable hh coupled_factor S c
  have z := integral_mono (u.sub v) w (fun x => by
    change 2*B⁻¹ * (G x * F x) - B⁻¹^2 * (G x * G x) ≤ F x * F x
    nlinarith only [sq_nonneg (F x - B⁻¹ * G x)])
  simp only [Pi.sub_apply,integral_sub u v,integral_const_mul,e,p] at z
  refine le_trans (le_of_eq ?_) z
  change B⁻¹ * _ * _ = 2*B⁻¹ * _ - B⁻¹^2 * (B * _ * _)
  field_simp
  ring

variable [DecidableEq ι]

theorem rectangle_size (h x : ι → ℝ) :
    (rectangle h x).card = 4^Fintype.card ι := by
  rw [rectangle,Fintype.card_piFinset]
  have a (n : ℤ) : (Finset.Icc (n-1) (n+2)).card = 4 := by
    rw [Int.card_Icc]
    omega
  simp only [a,Finset.prod_const,Finset.card_univ]

theorem expansion_overlap (hh : ∀ i, 0 < h i) (S : Finset (ι → ℤ))
    (c : (ι → ℤ) → ℝ) (x : ι → ℝ) :
    expansion factor h S c x * expansion factor h S c x ≤
      (4:ℝ)^Fintype.card ι * (∑ k ∈ S, (tensorAtom factor h k x * tensorAtom factor h k x) *
        (c k)^2) := by
  let T := S ∩ rectangle h x
  have sub : T ⊆ S := Finset.inter_subset_left
  let y := fun k => tensorAtom factor h k x * c k
  have e : expansion factor h S c x = ∑ k ∈ T, y k := by
    symm
    apply Finset.sum_subset sub
    intro k hk hn
    have r : k ∉ rectangle h x := fun p => hn (Finset.mem_inter.mpr ⟨hk,p⟩)
    change shape h k x * c k = 0
    rw [zero_outside hh r,zero_mul]
  have card : (T.card:ℝ) ≤ 4^Fintype.card ι := by
    exact_mod_cast ((Finset.card_le_card (show T ⊆ rectangle h x from
      Finset.inter_subset_right)).trans_eq (rectangle_size h x))
  have q := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) y
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at q
  rw [e,← sq]
  refine q.trans (mul_le_mul card ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun k _ _ => sq_nonneg (y k))) (le_of_eq ?_)
  exact Finset.sum_congr rfl (fun k _ => by unfold y; ring)

theorem expansion_upper (hh : ∀ i, 0 < h i)
    (S : Finset (ι → ℤ)) (c : (ι → ℤ) → ℝ) :
    (∫ x, expansion factor h S c x * expansion factor h S c x) ≤
      ((4:ℝ)^Fintype.card ι * 400^Fintype.card ι) * (∏ i, h i) * (∑ k ∈ S, c k ^ 2) := by
  have a (k : ι → ℤ) (_ : k ∈ S) :=
    (tensorAtom_integrable hh coupled_factor k k).mul_const ((c k)^2)
  have u := (integrable_finsetSum S a).const_mul ((4:ℝ)^Fintype.card ι)
  have z := integral_mono (expansion_integrable hh coupled_factor S c) u
    (expansion_overlap hh S c)
  rw [integral_const_mul,integral_finsetSum S a] at z
  refine z.trans ?_
  rw [mul_assoc ((4:ℝ)^_), mul_assoc ((4:ℝ)^_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (factor_L2 hh k) (sq_nonneg _)

end NonLocalLib.Application.S12.Interpolation
