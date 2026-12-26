module

public import NonLocalLib.Application.F4ContinueTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, two simultaneous touching points

Maximize the penalized difference on a compact product contained in
the original domain. Both centers converge along a subsequence to the
strict contact point. There is no semicontinuity assumption outside
the closure of the domain.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {u v q W k f g : Space n → ℝ} {K : Set (Space n → ℝ)}
  {a b x : Space n} {Ω S : Set (Space n)} {I : Operator n} {r M : ℝ}
local notation "X" => Space n

def objective (u v q : X → ℝ) (M : ℝ) (z : X × X) :=
  u z.1 - v z.2 - q z.1 - M * ‖z.1-z.2‖^2

def MaxPair (u v q : X → ℝ) (S : Set X) (M : ℝ) (a b : X) :=
  ∀ y ∈ S, ∀ z ∈ S, u y - v z - q y - M*‖y-z‖^2 ≤ u a - v b - q a - M*‖a-b‖^2

theorem upper_difference (hu : UpperSemicontinuousAt u x) (hv : LowerSemicontinuousAt v x) :
    UpperSemicontinuousAt (u-v) x := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem select_pair (hu : ∀ y ∈ S, UpperSemicontinuousAt u y)
    (hv : ∀ y ∈ S, LowerSemicontinuousAt v y)
    (hq : ∀ y ∈ S, ContinuousAt q y) (hs : IsCompact S) (hx : x ∈ S) (M : ℝ) :
    ∃ p : X × X, p ∈ S ×ˢ S ∧ MaxPair u v q S M p.1 p.2 := by
  have h : UpperSemicontinuousOn (objective u v q M) (S ×ˢ S) := by
    intro p hp
    suffices hh : UpperSemicontinuousAt (objective u v q M) p from
      hh.upperSemicontinuousWithinAt _
    have h₁ := (hu p.1 hp.1).comp (continuous_fst.continuousAt (x:=p))
    have h₂ := ((hv p.2 hp.2).neg).comp (continuous_snd.continuousAt (x:=p))
    have h₃ : ContinuousAt (fun z : X × X => -q z.1 - M*‖z.1-z.2‖^2) p := by
      have h' : ContinuousAt (fun z : X × X => q z.1) p :=
        (hq p.1 hp.1).comp continuous_fst.continuousAt
      exact h'.neg.sub (by fun_prop)
    have heq : objective u v q M = fun z =>
        ((u ∘ Prod.fst) z + ((-v) ∘ Prod.snd) z) + (-q z.1 - M*‖z.1-z.2‖^2) := by
      funext z
      simp only [objective,Function.comp_apply,Pi.neg_apply]
      ring
    rw [heq]
    exact (h₁.add h₂).add h₃.upperSemicontinuousAt
  obtain ⟨p,hp,hm⟩ := h.exists_isMaxOn (show (S ×ˢ S).Nonempty from ⟨(x,x),hx,hx⟩) (hs.prod hs)
  exact ⟨p,hp,fun y hy z hz => hm (show (y,z) ∈ S ×ˢ S from ⟨hy,hz⟩)⟩

theorem MaxPair.gap (h : MaxPair u v q S M a b) (hx : x ∈ S)
    (he : q x = (u-v) x) : M*‖a-b‖^2 ≤ u a - v b - q a := by
  have hh := h _ hx _ hx
  simp only [he,Pi.sub_apply,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero] at hh
  linarith

theorem pair_limit (hu : Datum u) (hv : Datum v) (hq : Above q (u-v) x)
    (hS : x ∈ S) (hstrict : ∀ y ∈ S, y ≠ x → (u-v) y < q y)
    (hu' : ∀ y ∈ S, UpperSemicontinuousAt u y) (hv' : ∀ y ∈ S, LowerSemicontinuousAt v y)
    (hq' : ∀ y ∈ S, ContinuousAt q y) (hs : IsCompact S) :
    ∃ (a b : ℕ → X) (M : ℕ → ℝ), Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 x) ∧
      ∀ j, 0 ≤ M j ∧ MaxPair u v q S (M j) (a j) (b j) := by
  choose P hp hmax using fun j : ℕ => select_pair hu' hv' hq' hs hS (j:ℝ)
  obtain ⟨p,hp',σ,hσ,hlim⟩ := (hs.prod hs).tendsto_subseq hp
  let a := fun j => (P (σ j)).1
  let b := fun j => (P (σ j)).2
  let M := fun j => (σ j : ℝ)
  have ha : Tendsto a atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hb : Tendsto b atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hall (j) : 0 ≤ M j ∧ MaxPair u v q S (M j) (a j) (b j) :=
    ⟨Nat.cast_nonneg _,hmax _⟩
  have hgap (j) := (hall j).2.gap hS hq.equal
  have heq : p.1 = p.2 := by
    by_contra hn
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    have ht : Tendsto (fun j => ‖a j - b j‖^2) atTop (𝓝 (‖p.1-p.2‖^2)) := (ha.sub hb).norm.pow _
    obtain ⟨A,_,hA⟩ := hu.finite
    obtain ⟨B,_,hB⟩ := hv.finite
    obtain ⟨D,_,hD⟩ := hq.data.finite
    have hm : Tendsto M atTop atTop := tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
    obtain ⟨j,hj,hj'⟩ := ((ht.eventually (lt_mem_nhds (half_lt_self hpos))).and
      (hm.eventually (eventually_gt_atTop ((A+B+D)/(‖p.1-p.2‖^2/2))))).exists
    have h₁ := (div_lt_iff₀ (half_pos hpos)).mp hj'
    have h₂ := h₁.trans_le (mul_le_mul_of_nonneg_left hj.le (hall j).1)
    linarith only [h₂,hgap j,(abs_le.mp (hA (a j))).2,(abs_le.mp (hB (b j))).1,
      (abs_le.mp (hD (a j))).1]
  rw [← heq] at hb
  have hx : p.1 = x := by
    by_contra hn
    have hh := hstrict p.1 hp'.1 hn
    change u p.1 - v p.1 < q p.1 at hh
    let ε := (q p.1 - (u p.1 - v p.1))/4
    have he : 0 < ε := by unfold ε; linarith
    have h₁ := ha.eventually (upperSemicontinuousAt_iff.mp (hu' p.1 hp'.1)
      (u p.1 + ε) (by linarith))
    have h₂ := hb.eventually (lowerSemicontinuousAt_iff.mp (hv' p.1 hp'.1)
      (v p.1 - ε) (by linarith))
    have h₃ := ((hq' p.1 hp'.1).tendsto.comp ha).eventually
      (lt_mem_nhds (show q p.1 - ε < q p.1 by linarith))
    obtain ⟨j,hj,hj',hj''⟩ := (h₁.and (h₂.and h₃)).exists
    change q p.1 - ε < q (a j) at hj''
    have h₄ := (mul_nonneg (hall j).1 (sq_nonneg _)).trans (hgap j)
    unfold ε at *
    linarith
  rw [hx] at ha hb
  exact ⟨a,b,M,ha,hb,hall⟩

#print axioms pair_limit

end NonLocalLib.Application.F4.Viscosity
