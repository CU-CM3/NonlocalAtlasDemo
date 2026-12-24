module

public import NonLocalLib.Application.T2Stencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# T2 · Telescoping the one-step defect

Both the positive-horizon solution and the limiting translation
commute with each jump. Contractivity therefore transports the
initial one-step estimate throughout the time grid.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Upwind
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.Semigroup

structure Flow (F : ℝ → X →L[ℝ] X) : Prop where
  init : ∀ u, F 0 u = u
  law : ∀ s t u, F (s+t) u = F s (F t u)
  cont : ∀ u, Continuous (fun t => F t u)
  bound : ∀ t, 0 ≤ t → ∀ u, ‖F t u‖ ≤ ‖u‖
  comm : ∀ t, 0 ≤ t → ∀ s u, shift s (F t u) = F t (shift s u)

def localFlow (t : ℝ) := (shift t).toContinuousLinearMap

lemma translation_flow : Flow localFlow where
  init := shift_zero
  law s t u := (shift_add u s t).symm
  cont := continuous_shift
  bound t _ u := ((shift t).norm_map u).le
  comm t _ s u := by
    change shift s (shift t u) = shift t (shift s u)
    rw [shift_add,shift_add,add_comm]

lemma nonlocal_flow (μ : Measure ℝ) [IsFiniteMeasure μ] : Flow (prop (generator μ)) where
  init := initial _
  law s t u := by
    have k := prop_sub (generator μ) s (-t) u
    rw [sub_neg_eq_add] at k
    simpa only [prop,neg_smul,smul_neg,neg_neg] using k.symm
  cont u := (prop_continuous _).clm_apply continuous_const
  bound t ht u := contraction μ u ht
  comm t ht s u :=
    intertwine (generator μ) (generator μ) (shift s).toContinuousLinearMap
      (fun v => (commute μ v s).symm) u (show t ∈ Ici 0 from ht)

namespace Flow
variable {F : ℝ → X →L[ℝ] X} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {δ B ε T : ℝ} {v u : X}

lemma triangle (a b c : X) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

lemma initial_time (H : Flow F) (v : X) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc 0 r, ‖F t v-v‖ ≤ ε := by
  obtain ⟨r,hr,z⟩ := Metric.continuousAt_iff.mp ((H.cont v).continuousAt (x := 0)) ε he
  refine ⟨r/2,half_pos hr,?_⟩
  intro t ht
  have p : dist t 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hr)
  simpa only [H.init,dist_eq_norm] using (z p).le

lemma telescope (H : Flow F) (M : Stencil μ δ) (w v : X)
    (one : ‖M.step v - F M.dt v‖ ≤ M.dt*B) (k : ℕ) :
    ‖M.step^[k] w - F (k*M.dt) v‖ ≤ ‖w-v‖ + k*M.dt*B := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,H.init,add_zero,le_refl]
  | succ k ih =>
    have p : 0 ≤ (k:ℝ)*M.dt := mul_nonneg (Nat.cast_nonneg _) M.time.le
    have a := (M.nonexpansive (M.step^[k] w) (F (k*M.dt) v)).trans ih
    have b := (H.bound _ p (M.step v - F M.dt v)).trans one
    rw [map_sub,← M.equivariant _ (H.comm _ p),← H.law] at b
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul]
    apply (triangle _
      (M.step (F (k*M.dt) v)) _).trans
    exact (add_le_add a b).trans_eq (by ring)

theorem window (H : Flow F) (M : Stencil μ δ)
    (hB : 0 < B) (small : B * (4*(1+T)) = ε) (v : X) (near : ‖v-u‖ ≤ ε/8)
    (one : ‖M.step v - F M.dt v‖ ≤ M.dt*(2*B))
    (time : ∀ t ∈ Icc 0 M.dt, ‖F t v-v‖ ≤ ε/8) (w : X) (start : ‖w-u‖ ≤ ε/8)
    (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T)
    (cell : k*M.dt ≤ t ∧ t ≤ (k+1:ℝ)*M.dt) :
    ‖M.step^[k] w - F t u‖ < ε := by
  have tk : 0 ≤ (k:ℝ)*M.dt := mul_nonneg (Nat.cast_nonneg _) M.time.le
  have a := H.telescope M w v one k
  have s := triangle w u v
  rw [norm_sub_rev u v] at s
  have b := (H.bound _ tk (F (t-k*M.dt) v-v)).trans
    (time _ ⟨sub_nonneg.mpr cell.1,by linarith [cell.2]⟩)
  rw [map_sub,← H.law,show (k:ℝ)*M.dt+(t-k*M.dt)=t by ring,norm_sub_rev] at b
  have c := (H.bound _ ht.1 (v-u)).trans near
  rw [map_sub] at c
  have x := triangle (M.step^[k] w) (F (k*M.dt) v) (F t u)
  have y := triangle (F (k*M.dt) v) (F t v) (F t u)
  have e := mul_le_mul_of_nonneg_right (cell.1.trans ht.2) hB.le
  linarith only [s,start,near,a,b,c,x,y,e,hB,small]

end Flow
end NonLocalLib.Application.T2.Upwind
