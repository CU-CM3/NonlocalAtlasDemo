module

public import NonLocalLib.Application.N3EnergyOpen
public import NonLocalLib.Application.N3EnergyRegular
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Uniform comparison with the local solution

Tao, Tian and Du (2017), (24)–(26), pp. 289–291. Bounded
continuous solutions on the open bar are allowed to have a
jump at the constraint layer. A finite first moment suffices
here, without any finite mass condition. The constants are
independent of the nonlocal solution and the kernel.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {δ A K : ℝ} {v u du e f g : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem compare_open (p : Radial k δ) (mono : AntitoneOn k (Ioi 0))
    (hi : MomentOne k) (hd : δ ∈ Ioc (0:ℝ) 1) (hK : 0 ≤ K)
    (cont : ContinuousOn e J) (bounded : ∃ B : ℝ, ∀ x ∈ J, |e x| ≤ B)
    (zero : ∀ y ∈ Icc 1 (1+δ), e y = 0) (hr : FiniteRows δ k e)
    (le : ∀ x ∈ J, |action δ k e x| ≤ K * (-action δ k barrier x)) :
    ∀ x ∈ J, |e x| ≤ 8*(K+δ^2) := by
  have hd' := hd.1
  obtain ⟨B,hB⟩ := bounded
  let T := K + δ^2
  have ht : 0 ≤ T := by unfold T; positivity
  have hb (y : ℝ) (hy : y ∈ Icc 0 (1+δ)) : barrier y ≤ 8 := by
    have he := hy.2.trans (by linarith [hd.2] : 1+δ ≤ 2)
    unfold barrier
    nlinarith [hy.1]
  have cmp (σ : ℝ) (hs : |σ| = 1) (x : ℝ) (hx : x ∈ J) : σ*e x ≤ 8*T := by
    let w := fun y => σ*e y + T*barrier y
    have hw : ContinuousOn w J :=
      (continuousOn_const.mul cont).add (by unfold barrier;fun_prop)
    have bdd : BddAbove (w '' J) := by
      refine ⟨B+T*8,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      have h := le_abs_self (σ*e y)
      rw [abs_mul,hs,one_mul] at h
      exact add_le_add (h.trans (hB y hy)) (mul_le_mul_of_nonneg_left
        (hb _ ⟨hy.1.le,hy.2.le.trans (le_add_of_nonneg_right hd'.le)⟩) ht)
    have rows (y : ℝ) (hy : y ∈ J) :
        Integrable (spatial δ k w y) ∧ action δ k w y ≤ -(δ^2) := by
      obtain ⟨i,h⟩ := barrier_rows p hi hd' hy
      obtain ⟨j,hj⟩ := combine_row σ T (hr y hy) i
      refine ⟨j,?_⟩
      have h' := le_abs_self (σ*action δ k e y)
      rw [abs_mul,hs,one_mul] at h'
      unfold w
      rw [hj]
      unfold T
      linarith only [h',le y hy,mul_le_mul_of_nonneg_left h (sq_nonneg δ)]
    have collar (y : ℝ) (hy : y ∈ Icc 1 (1+δ)) : w y ≤ 8*T := by
      unfold w
      rw [zero y hy,mul_zero,zero_add,mul_comm 8 T]
      exact mul_le_mul_of_nonneg_left (hb _ ⟨zero_le_one.trans hy.1,hy.2⟩) ht
    exact (le_add_of_nonneg_right (mul_nonneg ht (barrier_positive hx.1.le))).trans
      (strict_open p hi mono hd' hw bdd rows collar (sq_pos_of_pos hd') x hx)
  intro x hx
  rw [abs_le]
  have a := cmp 1 (by norm_num) x hx
  have b := cmp (-1) (by norm_num) x hx
  change -(8*T) ≤ e x ∧ e x ≤ 8*T
  constructor <;> linarith only [a,b]

theorem mixed_first (p : Radial k δ) (mono : AntitoneOn k (Ioi 0))
    (hi : MomentOne k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hA : 0 ≤ A) (r : ClassicalData A u du f g)
    (eq : MixedEquation δ k v f J)
    (cont : ContinuousOn (fun x => v x-u x) J)
    (bdd : ∃ B : ℝ, ∀ x ∈ J, |v x-u x| ≤ B)
    (zero : ∀ y ∈ Icc 1 (1+δ), v y = u y) :
    ∀ x ∈ J, |v x-u x| ≤ 8*(12*A+1)*δ^2 := by
  have h := error_equation eq (classical_rows p hi hd.2 r)
  have le (x : ℝ) (hx : x ∈ J) :
      |action δ k (fun y => v y-u y) x| ≤ 6*(2*A)*δ^2 * (-action δ k barrier x) := by
    rw [(h x hx).2]
    exact uniform_ratio p hi hd hA r (eq.correction x hx) hx
  intro x hx
  refine (compare_open p mono hi hd (K := 6*(2*A)*δ^2) (by positivity) cont bdd
    (fun y hy => sub_eq_zero.mpr (zero y hy)) (fun y hy => (h y hy).1) le x hx).trans_eq ?_
  ring

#print axioms mixed_first

end NonLocalLib.Application.N3.Mixed
