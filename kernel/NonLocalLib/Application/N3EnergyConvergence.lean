module

public import NonLocalLib.Application.N3EnergyConstant
public import NonLocalLib.Application.N3EnergyGain
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Uniform second-order accuracy for (25)–(26)

Tao, Tian and Du (2017), pp. 289–291, Theorem 3.10.
The local data use the explicit differentiability bounds of
the revised Lemma 3.8. The nonlocal field is a bounded,
continuous, pointwise solution on the open interval. There
is no equation at 0 and no continuity across the right edge.
The profile may have infinite mass or infinite first moment.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {δ A : ℝ} {v u du f g : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem interior_sub : J ⊆ Icc (0:ℝ) 2 :=
  fun _ hx => ⟨hx.1.le,hx.2.le.trans (by norm_num)⟩

theorem local_control (r : ClassicalData A u du f g) :
    ContinuousOn u J ∧ ∃ B : ℝ, ∀ x ∈ J, |u x| ≤ B := by
  have h : ContinuousOn u (Icc 0 2) :=
    fun t ht => (r.du t ht).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨h.mono interior_sub,B, fun x hx =>
    (Real.norm_eq_abs _).symm.le.trans (hB x (interior_sub hx))⟩

theorem zero_solution (r : ClassicalData A u du f g) (h : ∀ x ∈ J, f x = 0)
    (endval : u 1 = 0) : ∀ x ∈ J, u x = 0 := by
  have hi : Icc (0:ℝ) 1 ⊆ Icc 0 2 := Icc_subset_Icc le_rfl (by norm_num)
  have dz (x : ℝ) (hx : x ∈ J) : du x = 0 := by
    have sub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2.le
    obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope du (fun z => -f z) hx.1
      (fun z hz => (r.dv z (hi (sub hz))).continuousAt.continuousWithinAt)
      (fun z hz => r.dv z (hi (sub (Ioo_subset_Icc_self hz))))
    rw [eq_div_iff (sub_pos.mpr hx.1).ne',h y ⟨hy.1,hy.2.trans hx.2⟩,r.neumann] at e
    linarith
  intro x hx
  have sub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1.le le_rfl
  obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope u du hx.2
    (fun z hz => (r.du z (hi (sub hz))).continuousAt.continuousWithinAt)
    (fun z hz => r.du z (hi (sub (Ioo_subset_Icc_self hz))))
  rw [eq_div_iff (sub_pos.mpr hx.2).ne',dz y ⟨hx.1.trans hy.1,hy.2⟩,endval] at e
  linarith

/-- A nonzero source can be detected at one fixed interior
point for every sufficiently small horizon. Consequently a
constant solution then cannot satisfy the equation. -/
theorem load_threshold (f : ℝ → ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/2 ∧
      ∀ δ ∈ Ioo (0:ℝ) d, ∀ k : ℝ → ℝ≥0, Radial k δ →
      ∀ v : ℝ → ℝ, MixedEquation δ k v f J → (∀ y ∈ Icc 1 (1+δ), v y = 0) →
      (∀ x ∈ J, ∀ y ∈ J, v x = v y) → (∀ x ∈ J, f x = 0) := by
  by_cases hz : ∀ x ∈ J, f x = 0
  · exact ⟨1/2,by norm_num,le_rfl,fun _ _ _ _ _ _ _ _ => hz⟩
  push Not at hz
  obtain ⟨x,hx,hne⟩ := hz
  refine ⟨min (1/2) (min x (1-x)),lt_min (by norm_num) (lt_min hx.1 (sub_pos.mpr hx.2)),
    min_le_left _ _,fun δ hd k p v eq hv flat => ?_⟩
  have he := (lt_min_iff.mp (lt_min_iff.mp hd.2).2)
  exact (hne (constant_interior p eq (fun t ht => flat t ht x hx)
    hv hx he.1.le (by linarith [he.2]))).elim

-- claim: N3-t3-10@1
/-- Theorem 3.10 for the pointwise formulation of (25). Under
the smooth local extension and a bounded continuous solution
on the open bar, the supremum error is at most Cδ² for all
sufficiently small δ. Constants are independent of the kernel
and the solution. No first moment or integrability of the
kernel itself is assumed. The proof works directly with the
defect of (25), bypassing the original cubic expansion. -/
theorem mixed_convergence (hA : 0 ≤ A) (r : ClassicalData A u du f g)
    (zero : ∀ y ∈ Icc (1:ℝ) 2, u y = 0) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ δ ∈ Ioo (0:ℝ) d,
      ∀ k : ℝ → ℝ≥0, Radial k δ → AntitoneOn k (Ioi 0) →
      ∀ v : ℝ → ℝ, MixedEquation δ k v f J → ContinuousOn v J →
      (∃ B : ℝ, ∀ x ∈ J, |v x| ≤ B) → (∀ y ∈ Icc 1 (1+δ), v y = 0) →
      sSup ((fun x => |v x-u x|) '' J) ≤ C*δ^2 := by
  obtain ⟨d,hd,small,test⟩ := load_threshold f
  refine ⟨d,8*(12*A+1),hd,by positivity,fun δ hδ k p mono v eq cont bdd collar => ?_⟩
  have hδ' : δ ∈ Ioc (0:ℝ) 1 := ⟨hδ.1,by linarith [hδ.2]⟩
  apply csSup_le ((nonempty_Ioo.mpr zero_lt_one).image _)
  rintro _ ⟨x,hx,rfl⟩
  by_cases hi : MomentOne k
  · obtain ⟨hc,B,hB⟩ := local_control r
    obtain ⟨D,hD⟩ := bdd
    exact mixed_first p mono hi hδ' hA r eq (cont.sub hc)
      ⟨D+B,fun y hy => (abs_sub _ _).trans (add_le_add (hD y hy) (hB y hy))⟩
      (fun y hy => (collar y hy).trans (zero y ⟨hy.1,by linarith [hy.2,hδ'.2]⟩).symm)
      x hx
  · have flat := flat_of_infinite p hδ.1 hi cont eq.finite
    have hf := test δ hδ k p v eq collar flat
    have hv := constant_zero p eq (fun y hy => flat y hy x hx) collar hf (hδ.2.le.trans small)
    have hu := zero_solution r hf (zero 1 ⟨le_rfl,by norm_num⟩) x hx
    change |v x-u x| ≤ _
    rw [hv,hu,sub_zero,abs_zero]
    positivity

#print axioms mixed_convergence

end NonLocalLib.Application.N3.Mixed
