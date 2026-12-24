module

public import NonLocalLib.Application.N3EnergyMaximum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Barrier comparison and the actual truncation defect

Tao, Tian and Du (2017), Lemma 3.9, p. 290. The sign of
the barrier is for the positive operator (24). The residual
is computed directly from the two physical integrals in
(25), so the argument does not depend on any specific
Taylor polynomial from Lemma 3.8.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {δ K D : ℝ} {e Φ f v u G : ℝ → ℝ} {k : ℝ → ℝ≥0}

structure AdmissibleError (δ : ℝ) (k : ℝ → ℝ≥0) (e : ℝ → ℝ) : Prop where
  continuous : ContinuousOn e (Icc 0 (1+δ))
  rows : FiniteRows δ k e
  zero : ∀ x ∈ Icc 1 (1+δ), e x = 0

theorem compare_error (p : Radial k δ) (mono : AntitoneOn k (Ioi 0))
    (hd : 0 < δ) (err : AdmissibleError δ k e)
    (hc : ContinuousOn Φ (Icc 0 (1+δ))) (hr : FiniteRows δ k Φ)
    (hp : ∀ x ∈ J, 0 ≤ Φ x)
    (hD : ∀ y ∈ Icc 1 (1+δ), Φ y ≤ D)
    (hK : 0 ≤ K) (bound : ∀ x ∈ J, |action δ k e x| ≤ K * (-action δ k Φ x)) :
    ∀ x ∈ J, |e x| ≤ D*K := by
  have h (σ : ℝ) (hs : |σ| = 1) (x : ℝ) (hx : x ∈ J) : σ * e x ≤ D*K := by
    let w (y : ℝ) := σ*e y + K*Φ y
    have hw : ContinuousOn w (Icc 0 (1+δ)) :=
      (continuousOn_const.mul err.continuous).add (continuousOn_const.mul hc)
    have hs' (z : ℝ) (hz : z ∈ J) := combine_row σ K (err.rows z hz) (hr z hz)
    have hw' (z : ℝ) (hz : z ∈ J) : action δ k w z ≤ 0 := by
      unfold w
      rw [(hs' z hz).2]
      have h₁ := le_abs_self (σ*action δ k e z)
      rw [abs_mul,hs,one_mul] at h₁
      linarith only [h₁,bound z hz]
    have collar (y : ℝ) (hy : y ∈ Icc 1 (1+δ)) : w y ≤ D*K := by
      rw [show w y = σ*e y + K*Φ y from rfl,err.zero y hy, mul_zero,zero_add,mul_comm D K]
      exact mul_le_mul_of_nonneg_left (hD y hy) hK
    exact (le_add_of_nonneg_right (mul_nonneg hK (hp x hx))).trans
      (collar_bound (w := w) (x := x) p mono hd hw (fun z hz => (hs' z hz).1) hw' collar hx)
  intro x hx
  rw [abs_le]
  constructor <;> linarith only [h 1 (by norm_num) x hx,h (-1) (by norm_num) x hx]

def truncation (δ : ℝ) (k : ℝ → ℝ≥0) (u f : ℝ → ℝ) (x : ℝ) :=
  f x - (∫ y, reflected δ k f x y) - action δ k u x

theorem error_equation (eq : MixedEquation δ k v f J) (hu : FiniteRows δ k u)
    (x : ℝ) (hx : x ∈ J) :
    Integrable (spatial δ k (fun y => v y-u y) x) ∧
    action δ k (fun y => v y-u y) x = truncation δ k u f x := by
  have h := combine_row 1 (-1) (eq.finite x hx) (hu x hx)
  simpa only [one_mul,neg_one_mul, ← sub_eq_add_neg,action,truncation,eq.equation x hx] using h

theorem residual_bound (p : Radial k δ) (mono : AntitoneOn k (Ioi 0)) (hd : 0 < δ)
    (err : AdmissibleError δ k e) (hc : ContinuousOn Φ (Icc 0 (1+δ)))
    (hr : FiniteRows δ k Φ) (hp : ∀ x ∈ J, 0 ≤ Φ x)
    (hg : ∀ x ∈ J, 0 < G x ∧ G x ≤ -action δ k Φ x)
    (hK : ∀ x ∈ J, |action δ k e x| / G x ≤ K) :
    sSup ((fun x => |e x|) '' J) ≤ sSup (Φ '' Icc 1 (1+δ))*K := by
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr (show (0:ℝ) < 1 from zero_lt_one)
  have hK' := (div_nonneg (abs_nonneg _) (hg z hz).1.le).trans (hK z hz)
  have sub : Icc 1 (1+δ) ⊆ Icc 0 (1+δ) := Icc_subset_Icc zero_le_one le_rfl
  have bdd := (isCompact_Icc.image_of_continuousOn (hc.mono sub)).bddAbove
  have h (x : ℝ) (hx : x ∈ J) :
      |action δ k e x| ≤ K * (-action δ k Φ x) :=
    ((div_le_iff₀ (hg x hx).1).mp (hK x hx)).trans
      (mul_le_mul_of_nonneg_left (hg x hx).2 hK')
  apply csSup_le (Set.Nonempty.image _ ⟨z,hz⟩)
  rintro _ ⟨x,hx,rfl⟩
  exact compare_error p mono hd err hc hr hp
    (fun _ hy => le_csSup bdd (mem_image_of_mem _ hy)) hK' h x hx

/-- Lemma 3.9, p. 290. For the ordinary rows of (25) and a
continuous error vanishing on the constraint layer, any
nonnegative continuous barrier with −LδΦ ≥ G > 0 gives the
stated supremum estimate. The ratio is assumed bounded above
so its real supremum is defined. -/
theorem barrier_ratio (p : Radial k δ) (mono : AntitoneOn k (Ioi 0)) (hd : 0 < δ)
    (eq : MixedEquation δ k v f J) (hu : FiniteRows δ k u)
    (cont : ContinuousOn (fun x => v x-u x) (Icc 0 (1+δ)))
    (zero : ∀ x ∈ Icc 1 (1+δ), v x = u x)
    (hc : ContinuousOn Φ (Icc 0 (1+δ))) (hr : FiniteRows δ k Φ)
    (hp : ∀ x ∈ Icc 0 (1+δ), 0 ≤ Φ x)
    (hg : ∀ x ∈ J, 0 < G x ∧ G x ≤ -action δ k Φ x)
    (hb : BddAbove ((fun x => |truncation δ k u f x| / G x) '' J)) :
    sSup ((fun x => |v x-u x|) '' J) ≤
      sSup (Φ '' Icc 1 (1+δ)) * sSup ((fun x => |truncation δ k u f x| / G x) '' J) := by
  have err : AdmissibleError δ k (fun x => v x-u x) :=
    ⟨cont,fun x hx => (error_equation eq hu x hx).1,fun x hx => sub_eq_zero.mpr (zero x hx)⟩
  refine residual_bound p mono hd err hc hr (fun x hx =>
    hp x ⟨hx.1.le,hx.2.le.trans (le_add_of_nonneg_right hd.le)⟩) hg ?_
  intro x hx
  rw [(error_equation eq hu x hx).2]
  exact le_csSup hb (mem_image_of_mem _ hx)

#print axioms compare_error
#print axioms barrier_ratio

end NonLocalLib.Application.N3.Mixed
