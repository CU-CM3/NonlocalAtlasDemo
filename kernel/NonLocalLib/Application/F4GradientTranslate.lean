module

public import NonLocalLib.Application.F4GradientDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, translated solutions and signed increments

Theorem 5.9 applies to both orders of the translated pair. Only values
inside the original solution domain must be continuous.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L κ a b s σ : ℝ}
  {u v f g q : Space n → ℝ} {x y z h k : Space n} {Ω : Set (Space n)}
  {K : Set (Space n → ℝ)} {W : Space n → ℝ} {I : Operator n}

structure Solution (I : Operator n) (u : X → ℝ) (Ω : Set X) : Prop where
  data : Datum u
  continuous : ∀ x ∈ Ω, ContinuousAt u x
  upper : UpperTests I u (fun _ => 0) Ω
  lower : LowerTests I u (fun _ => 0) Ω

structure Signed (K : Set (X → ℝ)) (u : X → ℝ) (Ω : Set X) (C : ℝ) : Prop where
  data : Datum u
  continuous : ∀ x ∈ Ω, ContinuousAt u x
  upper : UpperTests (plus K) u (fun _ => -C) Ω
  opposite : UpperTests (plus K) (-u) (fun _ => -C) Ω

def shift (u : X → ℝ) (h z : X) := u (z+h)

theorem Solution.restrict (hu : Solution I u Ω) {U : Set X} (h : U ⊆ Ω) :
    Solution I u U :=
  ⟨hu.data,fun _ hx => hu.continuous _ (h hx),
    fun _ hx _ hr hd => hu.upper _ (h hx) _ hr (hd.trans h),
    fun _ hx _ hr hd => hu.lower _ (h hx) _ hr (hd.trans h)⟩

theorem shift_data (hu : Datum u) (h : X) : Datum (shift u h) := by
  have he : shift u h = (fun z => u (h+z)) := by ext z; rw [shift,add_comm]
  rw [he]
  exact hu.shift _

theorem translate_patch (hi : Elliptic I K) (hu : Datum u)
    (hq : ContDiffOn ℝ 2 q (closedBall x r)) (hr : 0 < r) (h : X) :
    I (patch (shift u h) q x r) x = I (patch u (fun z => q (z-h)) (x+h) r) (x+h) := by
  let p (z : X) := q (z-h)
  have hp : ContDiffOn ℝ 2 p (closedBall (x+h) r) := by
    refine hq.comp (f := fun z => z-h) (by fun_prop) ?_
    intro z hz
    rw [mem_closedBall,← dist_add_right (z-h) x h,sub_add_cancel]
    exact hz
  rw [hi.translate _ (patch_data (shift_data hu h) hq) _ (quad_of_smooth (patch_smooth hq hr _)),
    hi.translate _ (patch_data hu hp) _ (quad_of_smooth (patch_smooth hp hr _))]
  apply congrArg (fun v => I v 0)
  ext z
  unfold difference patch shift p
  rw [add_right_comm x h z,dist_add_right,add_sub_cancel_right]

theorem Solution.shifted (hu : Solution I u Ω) (hi : Elliptic I K)
    {U : Set X} (hd : ∀ z ∈ U, z+h ∈ Ω) : Solution I (shift u h) U := by
  have hmap {x : X} {r : ℝ} :
      MapsTo (fun z => z-h) (closedBall (x+h) r) (closedBall x r) := by
    intro z hz
    rw [mem_closedBall,← dist_add_right (z-h) x h,sub_add_cancel]
    exact hz
  have hsub {x : X} {r : ℝ} (hs : closedBall x r ⊆ U) : closedBall (x+h) r ⊆ Ω := by
    intro z hz
    simpa using hd _ (hs (hmap hz))
  have hp {x z : X} {r : ℝ} (hz : dist z (x+h) < r) : dist (z-h) x < r := by
    rw [← dist_add_right (z-h) x h,sub_add_cancel]; exact hz
  have he {x z : X} (hz : z ≠ x+h) : z-h ≠ x := fun h' => hz (sub_eq_iff_eq_add.mp h')
  refine ⟨shift_data hu.data h,?_,?_,?_⟩
  · intro x hx
    have ht : ContinuousAt (fun z => z+h) x := by fun_prop
    exact (hu.continuous _ (hd _ hx)).comp (f := fun z => z+h) ht
  · intro x hx r hr hs q hq hq' ht
    rw [translate_patch hi hu.data hq hr]
    refine hu.upper _ (hd _ hx) _ hr (hsub hs) _ (hq.comp (by fun_prop) hmap)
      (by simpa [shift] using hq') ?_
    intro z hz hz'
    simpa [shift] using ht _ (hp hz) (he hz')
  intro x hx r hr hs q hq hq' ht
  rw [translate_patch hi hu.data hq hr]
  refine hu.lower _ (hd _ hx) _ hr (hsub hs) _ (hq.comp (by fun_prop) hmap)
    (by simpa [shift] using hq') ?_
  intro z hz hz'
  simpa [shift] using ht _ (hp hz) (he hz')

theorem Solution.diff_upper (hu : Solution I u Ω) (hv : Solution I v Ω)
    (hen : Envelope K W) (hi : Elliptic I K) (ho : IsOpen Ω) :
    UpperTests (plus K) (u-v) (fun _ => -(0:ℝ)) Ω := by
  intro x hx r hr _ q hq he ht
  have hh := global_difference hen hi ho hu.data hv.data
    (fun _ hy => (hu.continuous _ hy).upperSemicontinuousAt)
    (fun _ hy => (hv.continuous _ hy).lowerSemicontinuousAt)
    continuousOn_const continuousOn_const hu.upper hv.lower hx
    (patch_above (hu.data.sub hv.data) hq hr he ht)
  simpa using hh

theorem Solution.increments (hu : Solution I u Ω) (hen : Envelope K W)
    (hi : Elliptic I K) {U : Set X} (ho : IsOpen U)
    (hsub : U ⊆ Ω) (hd : ∀ z ∈ U, z+h ∈ Ω) :
    Signed K (inc u h) U 0 := by
  have ht := hu.shifted hi hd
  have hr := hu.restrict hsub
  have he : inc u h = shift u h - u := rfl
  rw [he]
  refine ⟨ht.data.sub hu.data,fun _ hx => (ht.continuous _ hx).sub (hr.continuous _ hx),
    ht.diff_upper hr hen hi ho,?_⟩
  rw [neg_sub]
  exact hr.diff_upper ht hen hi ho

#print axioms Solution.increments

end NonLocalLib.Application.F4.Weak
