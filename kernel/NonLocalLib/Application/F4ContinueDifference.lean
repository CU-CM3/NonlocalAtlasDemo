module

public import NonLocalLib.Application.F4ContinueComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# F4, Theorem 5.9. Difference of two viscosity inequalities

Caffarelli and Silvestre, *Regularity Theory for Fully Nonlinear
Integro-Differential Equations*, pp. 601, 603 and 613–614 (2009).
We use doubling of the variables and weighted translation continuity
to permit discontinuities outside the domain. The translation property
is the standing convention following Definition 3.1 on p. 603.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {u v q W k f g : Space n → ℝ} {K : Set (Space n → ℝ)}
  {a b x : Space n} {Ω S : Set (Space n)} {I : Operator n} {δ r M C : ℝ}
local notation "X" => Space n

theorem strict_disk (ho : IsOpen Ω) (hx : x ∈ Ω) (hq : Above q (u-v) x) :
    ∃ r > (0:ℝ), closedBall x r ⊆ Ω ∧
      (∀ y ∈ closedBall x r, y ≠ x → (u-v) y < q y) ∧
      ∀ y ∈ closedBall x r, ContDiffAt ℝ 2 q y := by
  have hall := (show ∀ᶠ y in 𝓝 x, y ∈ Ω from ho.mem_nhds hx).and
    (hq.strict.and (hq.smooth.eventually (by simp)))
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  exact ⟨r,hr,fun _ hy => (h hy).1,fun _ hy => (h hy).2.1,fun _ hy => (h hy).2.2⟩

theorem global_difference (hen : Envelope K W) (hi : Elliptic I K) (ho : IsOpen Ω)
    (hu : Datum u) (hv : Datum v)
    (hu' : ∀ x ∈ Ω, UpperSemicontinuousAt u x) (hv' : ∀ x ∈ Ω, LowerSemicontinuousAt v x)
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hU : UpperTests I u f Ω) (hV : LowerTests I v g Ω)
    (hx : x ∈ Ω) (hq : Above q (u-v) x) :
    f x - g x ≤ plus K q x := by
  obtain ⟨r,hr,hsub,hstrict,hq'⟩ := strict_disk ho hx hq
  have h₀ := mem_closedBall_self (x:=x) hr.le
  obtain ⟨a,b,M,ha,hb,hpair⟩ := pair_limit hu hv hq h₀ hstrict
    (fun _ hy => hu' _ (hsub hy)) (fun _ hy => hv' _ (hsub hy))
    (fun _ hy => (hq' _ hy).continuousAt) (isCompact_closedBall _ _)
  obtain ⟨C,hC,R,hR,hbound⟩ := uniform_jump hq.smooth
  have hlim := (hen.small_vanish.const_mul (2*C)).const_add (plus K q x)
  rw [mul_zero,add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (half_pos hr)),eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hR)] with δ hδ hδ' hδ''
  have ht := outer_limit hu hv hq.smooth.continuousAt (hen.int_tail hδ)
    (hen.tail_meas δ) (hen.tail_nonneg δ) ha hb
  have hleft := (((hf.continuousAt (ho.mem_nhds hx)).tendsto.comp ha).sub
    ((hg.continuousAt (ho.mem_nhds hx)).tendsto.comp hb))
  have hright := (ht.const_add (2*C*(∫ z, small W δ z))).const_add (plus K q x)
  rw [add_zero] at hright
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [ha.eventually (ball_mem_nhds _ (half_pos hr)),
    hb.eventually (ball_mem_nhds _ (half_pos hr)),ha.eventually (ball_mem_nhds _ hR)]
    with j haj hbj haj'
  have hsmall (p : X) (hp : p ∈ ball x (r/2)) : ball p δ ⊆ closedBall x r := by
    intro y hy
    rw [mem_ball] at hp hy
    rw [mem_closedBall]
    linarith [dist_triangle y p x]
  have hw : Window q (closedBall x r) x (a j) (b j) C δ :=
    ⟨hsmall _ haj,hsmall _ hbj,
      fun _ hz => hbound _ haj' _ (hz.trans hδ''),
      fun _ hz => hbound _ (by simpa) _ (hz.trans hδ'')⟩
  exact hw.estimate (hpair j).2 h₀ hq hC (hpair j).1 hδ hen hu hv hi hU hV hsub
    (fun _ hy => (hq' _ hy).contDiffWithinAt)

-- claim: F4-t5-9@1
/-- Theorem 5.9. All upper tests for u and lower tests for v yield the
upper extremal viscosity inequality for their difference. No absolute
convergence of the operators on the untested data is assumed. -/
theorem viscosity_difference (hen : Envelope K W) (hi : Elliptic I K) (ho : IsOpen Ω)
    (hu : Datum u) (hv : Datum v)
    (hu' : ∀ x ∈ closure Ω, UpperSemicontinuousAt u x)
    (hv' : ∀ x ∈ closure Ω, LowerSemicontinuousAt v x)
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hU : UpperTests I u f Ω) (hV : LowerTests I v g Ω) :
    (∀ x ∈ closure Ω, UpperSemicontinuousAt (u-v) x) ∧
      UpperTests (plus K) (u-v) (f-g) Ω ∧
      ∀ x ∈ Ω, ∀ φ, Above φ (u-v) x → f x - g x ≤ plus K φ x := by
  have h (x : X) (hx : x ∈ Ω) (φ : X → ℝ) (hφ : Above φ (u-v) x) :=
    global_difference hen hi ho hu hv (fun _ hy => hu' _ (subset_closure hy))
      (fun _ hy => hv' _ (subset_closure hy)) hf hg hU hV hx hφ
  refine ⟨fun x hx => upper_difference (hu' x hx) (hv' x hx),?_,h⟩
  intro x hx r hr _ q hq he ht
  exact h x hx _ (patch_above (hu.sub hv) hq hr he ht)

#print axioms global_difference
#print axioms viscosity_difference

end NonLocalLib.Application.F4.Viscosity
