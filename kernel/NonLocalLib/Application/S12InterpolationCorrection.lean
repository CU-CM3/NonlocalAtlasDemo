module

public import NonLocalLib.Application.S12InterpolationIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Local derivative bounds for the RK correction

The projection error has globally bounded second partials.
This gives a local first derivative bound and a Lipschitz
estimate at each center on its own closed horizon. This
step lets the primary result allow polynomial growth of
lower derivatives, as in the paper's quadratic patch test.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ : ℝ}

theorem telescope_local (d : ∀ i, Partial i u (PD i u)) (hm : 0 ≤ M)
    (x y : ι → ℝ) (b : ∀ z, ‖z-x‖ ≤ ‖y-x‖ → ∀ i, |PD i u z| ≤ M)
    (l : List ι) (a : l.Nodup) :
    |u (fun i => if i ∈ l then y i else x i)-u x| ≤ (l.length:ℝ)*M*‖y-x‖ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨ni,dl⟩ := List.nodup_cons.mp a
    let z := fun j => if j ∈ l then y j else x j
    have zi : z i = x i := by simp [z,ni]
    have e : (fun j => if j ∈ i::l then y j else x j) = update z i (y i) := by
      funext j
      by_cases he : j = i
      · subst j; simp
      simp [he,z]
    have s : |y i-z i| ≤ ‖y-x‖ := by
      rw [zi]
      exact coordinate_bound (y-x) i
    have k (t : ℝ) (ht : |t-z i| ≤ ‖y-x‖) : |line i (PD i u) z t| ≤ M := by
      apply b (update z i t)
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      rw [Pi.sub_apply,Real.norm_eq_abs]
      by_cases eq : j = i
      · subst j
        simpa [zi] using ht
      rw [update_of_ne eq]
      by_cases h : j ∈ l
      · simpa [z,h] using coordinate_bound (y-x) j
      simp [z,h]
    have r := local_step (d i z) hm k s
    rw [line_self] at r
    rw [e,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_sub_le _ (u z) _).trans ((add_le_add r (ih dl)).trans_eq (by ring))

theorem HessBound.local_estimate (d : HessBound u B) (hb : 0 ≤ B)
    (x : ι → ℝ) (δ : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ s : ι → ℝ, ‖s‖ ≤ δ → |inc s u x| ≤ K*‖s‖ := by
  have hd := dim_nonneg ι
  let P := ∑ i, |PD i u x|
  have hp : 0 ≤ P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let L := dim ι * B * |δ| + P
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨dim ι*L,by positivity,?_⟩
  intro s hs
  have b (z : ι → ℝ) (hz : ‖z-x‖ ≤ ‖x+s-x‖) (i : ι) : |PD i u z| ≤ L := by
    rw [add_sub_cancel_left] at hz
    have r := ((d i).2.lip hb x z).trans
      (mul_le_mul_of_nonneg_left ((hz.trans hs).trans (le_abs_self δ)) (by positivity))
    have p : |PD i u x| ≤ P :=
      Finset.single_le_sum (fun j _ => abs_nonneg (PD j u x)) (Finset.mem_univ i)
    have a := norm_le_norm_sub_add (PD i u z) (PD i u x)
    simp only [Real.norm_eq_abs] at a
    exact a.trans (add_le_add r p)
  have e := telescope_local (fun i => (d i).1) hl x (x+s) b (axes ι) (Finset.nodup_toList _)
  simpa [inc,axes,dim,-Pi.add_apply] using e

theorem HessBound.local_grad (d : HessBound u B) (hb : 0 ≤ B)
    (q : SymmetricBonds ν δ) (a : Measurable u) (i : ι) (x : ι → ℝ) :
    Integrable (gradRow i u x) ν := by
  obtain ⟨K,hk,b⟩ := d.local_estimate hb x δ
  apply (q.finite.const_mul K).mono'
  · change (ι → ℝ) → ℝ at u
    apply Measurable.aestronglyMeasurable
    unfold gradRow inc
    fun_prop
  filter_upwards [q.near] with s hs
  rw [Real.norm_eq_abs,gradRow,abs_mul]
  exact (mul_le_mul (coordinate_bound s i) (b s hs) (abs_nonneg _) (norm_nonneg _)).trans
    ((show ‖s‖*(K*‖s‖) = K*‖s‖^2 by ring).le.trans
      (mul_le_mul_of_nonneg_left (length_dom _) hk))

#print axioms HessBound.local_grad

end NonLocalLib.Application.S12.Interpolation
