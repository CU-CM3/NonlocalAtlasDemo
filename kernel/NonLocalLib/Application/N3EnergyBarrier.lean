module

public import NonLocalLib.Application.N3EnergyRatio
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Barrier comparison with unrestricted ratio supremum

Tao, Tian and Du (2017), p. 290, Lemma 3.9. A strictly
positive lower bound for −LδΦ forces a positive collar
supremum. This allows the comparison to cover even an
unbounded ratio, via its extended nonnegative supremum.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


open scoped ENNReal

variable {δ : ℝ} {Φ f v u G : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem collar_positive (p : Radial k δ) (mono : AntitoneOn k (Ioi 0)) (hd : 0 < δ)
    (hc : ContinuousOn Φ (Icc 0 (1+δ))) (hr : FiniteRows δ k Φ)
    (hp : ∀ x ∈ Icc 0 (1+δ), 0 ≤ Φ x)
    (hg : ∀ x ∈ J, 0 < G x ∧ G x ≤ -action δ k Φ x) :
    0 < sSup (Φ '' Icc 1 (1+δ)) := by
  by_contra! h
  have sub : Icc 1 (1+δ) ⊆ Icc 0 (1+δ) := Icc_subset_Icc zero_le_one le_rfl
  have bdd := (isCompact_Icc.image_of_continuousOn (hc.mono sub)).bddAbove
  have h0 (x : ℝ) (hx : x ∈ Icc 1 (1+δ)) : Φ x ≤ 0 :=
    (le_csSup bdd (mem_image_of_mem _ hx)).trans h
  have le (x : ℝ) (hx : x ∈ J) : action δ k Φ x ≤ 0 := by
    linarith [(hg x hx).1,(hg x hx).2]
  have hz (x : ℝ) (hx : x ∈ Ioc 0 (1+δ)) : Φ x = 0 := by
    apply le_antisymm _ (hp x ⟨hx.1.le,hx.2⟩)
    rcases lt_or_ge x 1 with h1 | h1
    · exact collar_bound p mono hd hc hr le h0 ⟨hx.1,h1⟩
    · exact h0 x ⟨h1,hx.2⟩
  let x : ℝ := 1/2
  have hx : x ∈ J := by unfold x; norm_num
  have h1 : Φ x = 0 := hz x ⟨hx.1,hx.2.le.trans (le_add_of_nonneg_right hd.le)⟩
  have he : action δ k Φ x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff]] with y hy
    change spatial δ k Φ x y = 0
    by_cases hi : y ∈ Icc 0 (1+δ)
    · rw [spatial,indicator_of_mem hi,h1,hz y ⟨lt_of_le_of_ne hi.1 hy.symm,hi.2⟩,sub_zero,mul_zero]
    · rw [spatial,indicator_of_notMem hi]
  linarith [(hg x hx).1,(hg x hx).2]

-- claim: N3-l3-9@1
/-- Lemma 3.9, (24)–(26), including an unbounded ratio.
For physical solutions and a continuous error vanishing on
the right collar, the error supremum is at most the collar
supremum of Φ times the supremum of |Tδ|/G, with G > 0 and
−LδΦ ≥ G. The finite, real-valued form is barrier_ratio. -/
theorem barrier_comparison (p : Radial k δ) (mono : AntitoneOn k (Ioi 0)) (hd : 0 < δ)
    (eq : MixedEquation δ k v f J) (hu : FiniteRows δ k u)
    (cont : ContinuousOn (fun x => v x-u x) (Icc 0 (1+δ)))
    (zero : ∀ x ∈ Icc 1 (1+δ), v x = u x)
    (hc : ContinuousOn Φ (Icc 0 (1+δ))) (hr : FiniteRows δ k Φ)
    (hp : ∀ x ∈ Icc 0 (1+δ), 0 ≤ Φ x)
    (hg : ∀ x ∈ J, 0 < G x ∧ G x ≤ -action δ k Φ x) :
    ENNReal.ofReal (sSup ((fun x => |v x-u x|) '' J)) ≤
      ENNReal.ofReal (sSup (Φ '' Icc 1 (1+δ))) *
        ⨆ x : J, ENNReal.ofReal (|truncation δ k u f x| / G x) := by
  have hΦ := collar_positive p mono hd hc hr hp hg
  let R := fun x : J => ENNReal.ofReal (|truncation δ k u f x| / G x)
  by_cases ht : (⨆ x, R x) = ⊤
  · have h : ENNReal.ofReal (sSup (Φ '' Icc 1 (1+δ))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hΦ).ne'
    change _ ≤ _ * (⨆ x, R x)
    rw [ht,ENNReal.mul_top h]
    exact le_top
  let K := (⨆ x, R x).toReal
  have err : AdmissibleError δ k (fun x => v x-u x) :=
    ⟨cont,fun x hx => (error_equation eq hu x hx).1,fun x hx => sub_eq_zero.mpr (zero x hx)⟩
  have le (x : ℝ) (hx : x ∈ J) : |action δ k (fun y => v y-u y) x| / G x ≤ K := by
    rw [(error_equation eq hu x hx).2]
    have e := ENNReal.toReal_mono ht (le_iSup R ⟨x,hx⟩)
    exact (ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (hg x hx).1.le)).symm.le.trans e
  have h := residual_bound p mono hd err hc hr
    (fun x hx => hp x ⟨hx.1.le,hx.2.le.trans (le_add_of_nonneg_right hd.le)⟩) hg le
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  unfold K
  rw [ENNReal.ofReal_mul hΦ.le, ENNReal.ofReal_toReal ht]

#print axioms barrier_comparison

end NonLocalLib.Application.N3.Mixed
