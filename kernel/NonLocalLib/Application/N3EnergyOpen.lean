module

public import NonLocalLib.Application.N3EnergyTail
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Strict comparison on (0,1) with no endpoint traces

Tao, Tian and Du (2017), pp. 289–291. We choose a point
arbitrarily close to the supremum on either side of a fixed
strict dip. Reflection reduces both cases to the decreasing
envelope. The finite first moment can be deduced separately
from an ordinary integrable row of a nonconstant solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {δ b c : ℝ} {w : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem exclude_peak (p : Radial k δ) (hi : MomentOne k) (mono : AntitoneOn k (Ioi 0))
    (hc : ContinuousOn w J) (bdd : BddAbove (w '' J))
    (hs : Internal k w b c) (pos : 0 < c) (z : ℝ) (hz : z ∈ J) : w z ≤ b := by
  by_contra! gap
  let M := sSup (w '' J)
  have up (y : ℝ) (hy : y ∈ J) : w y ≤ M := le_csSup bdd (mem_image_of_mem _ hy)
  have high := gap.trans_le (up z hz)
  have dip : ∃ d ∈ J, w d < M := by
    by_contra! h
    have e (x : ℝ) (hx : x ∈ J) := (up x hx).antisymm (h x hx)
    have zero : insideRow k w z = 0 := by
      funext y
      by_cases hy : y ∈ J
      · rw [insideRow,indicator_of_mem hy,e z hz,e y hy,sub_self,mul_zero]
        rfl
      · rw [insideRow,indicator_of_notMem hy]
        rfl
    have h := (hs z hz gap).2
    simp only [zero,Pi.zero_apply,integral_zero] at h
    linarith
  obtain ⟨d,hd,hd'⟩ := dip
  obtain ⟨t,ht,ht'⟩ := exists_between hd'
  have hn := (hc.continuousAt (isOpen_Ioo.mem_nhds hd)).preimage_mem_nhds (gt_mem_nhds ht)
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp hn
  have near' (y : ℝ) (hy : |y-d| < r) : w y < t :=
    near (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact hy))
  let C := max (max b t) (M - c*r^2/4)
  have hC : C < M := max_lt (max_lt high ht') (sub_lt_self _ (by positivity))
  have peak : ∃ x ∈ J, C < w x := by
    by_contra! h
    have e : M ≤ C := csSup_le ⟨w z,z,hz,rfl⟩ (by rintro _ ⟨x,hx,rfl⟩;exact h x hx)
    exact hC.not_ge e
  obtain ⟨x,hx,hx'⟩ := peak
  obtain ⟨hxt,hclose⟩ := max_lt_iff.mp hx'
  obtain ⟨large,gt⟩ := max_lt_iff.mp hxt
  have close : M-w x ≤ c*r^2/4 := by linarith
  rcases le_total x d with h | h
  · exact exclude_left p hi mono hc up hs pos hr hd hx h large close
      (fun y _ hy => ((near' y hy).trans gt).le)
  · have up' (y : ℝ) (hy : y ∈ J) : flip w y ≤ M := up _ (flip_mem.mpr hy)
    have e : flip w (1-x) = w x := by simp [flip]
    refine exclude_left p hi mono (flip_continuous hc) up' hs.flip_side pos hr
      (flip_mem.mpr hd) (flip_mem.mpr hx) (by linarith) (by rw [e];exact large)
      (by rw [e];exact close) ?_
    intro y _ hdy
    rw [e]
    have hd' : |1-y-d| < r := by
      rw [show 1-y-d = -(y-(1-d)) by ring, abs_neg]
      exact hdy
    exact ((near' _ hd').trans gt).le

theorem strict_open (p : Radial k δ) (hi : MomentOne k) (mono : AntitoneOn k (Ioi 0))
    (hd : 0 < δ) (hc : ContinuousOn w J) (bdd : BddAbove (w '' J))
    (rows : ∀ x ∈ J, Integrable (spatial δ k w x) ∧ action δ k w x ≤ -c)
    (collar : ∀ y ∈ Icc 1 (1+δ), w y ≤ b) (pos : 0 < c) :
    ∀ x ∈ J, w x ≤ b :=
  exclude_peak p hi mono hc bdd (internal_of_strict hd rows collar) pos

#print axioms strict_open

end NonLocalLib.Application.N3.Mixed
