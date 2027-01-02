module

public import NonLocalLib.Kernel.TrajectoryWeak
public import NonLocalLib.Kernel.WeakMinimum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bounded minimizing sequences for a perturbed squared strain

The quadratic lower bound only has to leave a positive coefficient of the
strain. No sign condition on the perturbation or on the work is used.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.BondMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def potential (S : X →L[ℝ] Y) (ψ : X → ℝ) (b : StrongDual ℝ X) (u : X) : ℝ :=
  ‖S u‖ ^ 2 / 2 + ψ u - b u

variable {S : X →L[ℝ] Y} {ψ : X → ℝ} {c L θ : ℝ}

theorem minimizing (hc : 0 < c) (hS : ∀ u, c * ‖u‖ ^ 2 ≤ ‖S u‖ ^ 2)
    (hθ : θ < 1/2) (hψ : ∀ u, L - θ * ‖S u‖ ^ 2 ≤ ψ u) (b : StrongDual ℝ X) :
    BddBelow (range (potential S ψ b)) ∧ ∃ (v : ℕ → X) (M : ℝ),
      (∀ n, ‖v n‖ ≤ M) ∧
      Tendsto (fun n => potential S ψ b (v n)) atTop (𝓝 (sInf (range (potential S ψ b)))) := by
  let k := (1/2 - θ) * c
  have hk : 0 < k := mul_pos (sub_pos.mpr hθ) hc
  let d := ‖b‖ ^ 2 / (2 * k)
  have hd : 2 * k * d = ‖b‖ ^ 2 := by unfold d; field_simp
  have h (u : X) : k * ‖u‖ ^ 2 / 2 + (L - d) ≤ potential S ψ b u := by
    have hy : ‖b‖ * ‖u‖ ≤ k * ‖u‖ ^ 2 / 2 + d := by
      apply le_of_mul_le_mul_left _ hk
      nlinarith only [sq_nonneg (k * ‖u‖ - ‖b‖),hd]
    have hb : b u ≤ ‖b‖ * ‖u‖ := (le_abs_self _).trans (b.le_opNorm u)
    have ht : k * ‖u‖ ^ 2 ≤ (1/2 - θ) * ‖S u‖ ^ 2 := by
      rw [show k = (1/2 - θ)*c from rfl,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hS u) (sub_nonneg.mpr hθ.le)
    unfold potential
    linarith only [ht,hψ u,hy,hb]
  have hb : BddBelow (range (potential S ψ b)) := by
    refine ⟨L - d,?_⟩
    rintro _ ⟨u,rfl⟩
    exact (le_add_of_nonneg_left (by positivity)).trans (h u)
  obtain ⟨w,hw,ht,hv⟩ := exists_seq_tendsto_sInf (range_nonempty _) hb
  choose v he using hv
  refine ⟨hb,v,Real.sqrt (2 * (w 0 - (L - d)) / k),?_,ht.congr (fun n => (he n).symm)⟩
  intro n
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hk]
  linarith only [h (v n),he n,hw (Nat.zero_le n)]

variable [CompleteSpace X]

theorem weak_test {u : X} {v : ℕ → X}
    (h : ∀ y, Tendsto (fun n => ⟪v n,y⟫) atTop (𝓝 ⟪u,y⟫)) (b : StrongDual ℝ X) :
    Tendsto (fun n => b (v n)) atTop (𝓝 (b u)) := by
  have he (y : X) : ⟪y,(InnerProductSpace.toDual ℝ X).symm b⟫ = b y := by
    rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  simpa only [he] using h ((InnerProductSpace.toDual ℝ X).symm b)

theorem attain {v : ℕ → X} {u : X} {b : StrongDual ℝ X}
    (ht : Tendsto (fun n => potential S ψ b (v n)) atTop (𝓝 (sInf (range (potential S ψ b)))))
    (hb : BddBelow (range (potential S ψ b)))
    (hw : ∀ y, Tendsto (fun n => ⟪v n,y⟫) atTop (𝓝 ⟪u,y⟫))
    (hl : ∀ z, z < ψ u → ∃ᶠ n in atTop, z < ψ (v n)) :
    ∀ y, potential S ψ b u ≤ potential S ψ b y := by
  let f : StrongDual ℝ X := (innerSL ℝ (S u)).comp S
  have hlim := ((ht.add (weak_test hw b)).sub (weak_test hw f)).add_const (‖S u‖ ^ 2 / 2)
  have hfu : f u = ‖S u‖ ^ 2 := real_inner_self_eq_norm_sq _
  rw [hfu] at hlim
  have h : potential S ψ b u ≤ sInf (range (potential S ψ b)) := by
    by_contra! hn
    change sInf (range (potential S ψ b)) < ‖S u‖ ^ 2 / 2 + ψ u - b u at hn
    obtain ⟨z,hz,hu⟩ := exists_between (show sInf (range (potential S ψ b)) + b u -
      ‖S u‖ ^ 2 + ‖S u‖ ^ 2 / 2 < ψ u by linarith only [hn])
    obtain ⟨n,hl',he⟩ := ((hl z hu).and_eventually (hlim.eventually (gt_mem_nhds hz))).exists
    change potential S ψ b (v n) + b (v n) - ⟪S u,S (v n)⟫ + ‖S u‖ ^ 2 / 2 < z at he
    unfold potential at he
    linarith only [he,hl',norm_sub_sq_real (S u) (S (v n)),sq_nonneg ‖S u - S (v n)‖]
  intro y
  exact h.trans (csInf_le hb (mem_range_self y))

end NonLocalLib.Kernel.BondMinimum
