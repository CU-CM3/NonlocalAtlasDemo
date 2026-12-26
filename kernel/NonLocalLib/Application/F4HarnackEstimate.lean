module

public import NonLocalLib.Application.F4HarnackStages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, universal Harnack inequality

Assuming violation at a point of the half ball creates a sequence of
larger values at successively smaller travel scales. Upper semicontinuity
on the compact interior ball rules out this growth.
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


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {θ ε D K q J : ℝ}

theorem growing_points [NeZero n]
    (hsm : Small n a b s θ (V n/4))
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hσ : σ ∈ Ico s 2)
    (hθ : 0 < θ) (hA : 0 < A) (hc : 0 ≤ C) (hc' : u 0+C ≤ A)
    (hD : 0 < D) (hε : 0 < ε) (hK : 0 < K)
    (hstart : Start n θ ε (loss n b D) K q J)
    (hu : Lower a b σ C (-u) (ball (0:X) 2)) (hn : ∀ z, 0 ≤ u z)
    (hx : ‖x‖ ≤ 1) (hx' : u x ≤ 2*A) (hdr : Drain σ (reverseGap u (2*A)) x (D*A))
    (hglobal : ∀ t : ℝ, 0 < t → Pucci.tail u 1 t ≤ K*1^n*(u 0+C*1^σ)^ε*t^(-ε))
    (hy : y ∈ ball (0:X) (1/2)) (hy' : J*A ≤ u y) (k : ℕ) :
    ∃ w, ‖w‖ < 1-q^k/2 ∧ target θ J k*A ≤ u w := by
  induction k with
  | zero =>
    refine ⟨y,?_,by simpa [target] using hy'⟩
    have h : ‖y‖ < 1/2 := by simpa using hy
    rw [pow_zero]
    linarith
  | succ k ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    obtain ⟨hr,hJ,hsrc,hm⟩ := hstart.stages hθ k
    have hq := hstart.range.1
    have hp : 0 < target θ J k := by linarith
    have hdist : ‖z‖ + 4*radius q k < 1-q^(k+1)/2 := by
      rw [radius,startRadius,pow_succ]
      linarith
    have hy0 : ‖z‖ + 4*radius q k < 1 := by linarith [pow_pos hq (k+1)]
    have hsrc' : loss n b D*A ≤ θ/8*(target θ J k*A)*(radius q k)^(n+2) := by
      linarith [mul_le_mul_of_nonneg_right hsrc hA.le]
    have hmass := (hglobal _ (show 0 < target θ J k*A/3 by positivity)).trans
      (stage_measure hε hA hp hc (hn 0) hc' hK hm)
    obtain ⟨w,hw,hw'⟩ := high_growth hsm ha hab hs hσ hθ hA hc
      (by linarith [hn 0]) hD (mul_le_mul_of_nonneg_right hJ hA.le) hr.1 hr.2
      hu hn hx hx' hdr hy0 hz' hsrc' hmass
    refine ⟨w,?_,?_⟩
    · linarith [dist_triangle w z 0,dist_zero_right w,dist_zero_right z,mem_ball.mp hw]
    · unfold target at *
      rw [pow_succ]
      linarith

#print axioms growing_points

/-- Explicit upper tests with finite integrals. The operator uses the
upper slope b on positive increments and the lower slope a on negative
increments. -/
structure Upper (a b σ C : ℝ) (u : X → ℝ) (Ω : Set X) : Prop where
  meas : Measurable u
  usc : ∀ x ∈ Ω, UpperSemicontinuousAt u x
  tests : ∀ x ∈ Ω, ∀ r > (0:ℝ), closedBall x r ⊆ Ω → ∀ q : X → ℝ,
    ContDiffOn ℝ 2 q (closedBall x r) → q x = u x →
    (∀ y, dist y x < r → y ≠ x → u y < q y) →
      Integrable (integrand b a σ (patch u q x r) x) ∧
      -C ≤ extremal b a σ (patch u q x r) x

theorem Upper.neg (h : Upper a b σ C u Ω) : Lower a b σ C (-u) Ω := by
  refine ⟨h.meas.neg,fun _ hx => (h.usc _ hx).neg,?_⟩
  intro x hx r hr hd q hq he ht
  obtain ⟨hi,hh⟩ := h.tests _ hx _ hr hd (-q) hq.neg (by simp [he])
    (fun z hz hz' => by simpa using neg_lt_neg (ht z hz hz'))
  have heq : patch (-u) q x r = -patch u (-q) x r := by
    ext z
    simp [patch]
    split <;> simp
  rw [heq,reflect_extremal]
  refine ⟨?_,neg_le.mp hh⟩
  exact hi.neg.congr (ae_of_all _ fun z => (reflect_integrand _ _ _ _ _ _).symm)

theorem upper_of_bounded [NeZero n] (hs : 0 < σ) (hs' : σ < 2) (hu : Datum u)
    (hl : ∀ x ∈ Ω, UpperSemicontinuousAt u x)
    (h : UpperTests (extremal b a σ) u (fun _ => -C) Ω) :
    Upper a b σ C u Ω := by
  refine ⟨hu.meas,hl,?_⟩
  intro x hx r hr hd q hq he ht
  exact ⟨integrable_lower hs hs' (patch_data hu hq) (patch_smooth hq hr u) _ _,
    h x hx r hr hd q hq he ht⟩

-- claim: F4-t11-1@1
/-- Theorem 11.1, PDF pp. 32–35. Both original viscosity inequalities
are used. Exterior values need only be measurable, nonnegative and
admissible for the stated viscosity integrals. -/
theorem harnack (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ J > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ C : ℝ, 0 ≤ C → ∀ u : Space n → ℝ,
    (∀ z, 0 ≤ u z) → Lower a b σ C u (ball 0 2) → Upper a b σ C u (ball 0 2) →
    ∀ y ∈ ball (0:Space n) (1/2), u y ≤ J*(u 0+C) := by
  have hv := V_pos n
  have hb := ha.trans_le hab
  obtain ⟨θ,hθ,hsm⟩ := small_volume n ha hab hs (by positivity : 0 < V n/4)
  obtain ⟨K,hK,ε,hε,h⟩ := scaled_distribution n ha hab hs
  let D := tailRate n a b s
  have hD : 0 < D := tailRate_pos n ha hb hs
  obtain ⟨q,J,hstart⟩ := start_exists n hθ.1 hε hK (loss n b D)
  have hJ : 0 < J := by linarith [hstart.tall]
  refine ⟨J,hJ,?_⟩
  intro σ hσ C hC u hn hu hh y hy
  by_contra! hbad
  have hlt : u 0+C < u y/J := (lt_div_iff₀ hJ).mpr (by rwa [mul_comm])
  obtain ⟨A,hA,hA'⟩ := exists_between hlt
  have hA0 := (add_nonneg (hn 0) hC).trans_lt hA
  obtain ⟨x,d,hx⟩ := witness_exists hu hn hA0 (by linarith)
  have hdr := hx.drain hu hh.neg hn ha hab hs hσ hA0 (by linarith [hn 0])
  have hw := h σ hσ 1 one_pos C hC u hn (by simpa using hu)
  have hg := growing_points hsm ha hab hs hσ hθ.1 hA0 hC hA.le hD hε hK hstart
    hh.neg hn hx.near (by linarith [hx.low hA0]) hdr hw hy
    (by linarith [(lt_div_iff₀ hJ).mp hA'])
  have hsu : UpperSemicontinuousOn u (closedBall 0 1) := by
    intro z hz
    exact (hh.usc _ (closedBall_subset_ball (by norm_num) hz)).upperSemicontinuousWithinAt _
  obtain ⟨z,_,hz⟩ := hsu.exists_isMaxOn ⟨0,mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall _ _)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (u z/(J*A)) (show 1 < 1+θ/8 by linarith [hθ.1])
  obtain ⟨w,hw',hw''⟩ := hg k
  have hq := pow_pos hstart.range.1 k
  have hz' : u w ≤ u z := hz (mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
  have hk' := (div_lt_iff₀ (mul_pos hJ hA0)).mp hk
  unfold target at hw''
  linarith

#print axioms harnack

end NonLocalLib.Application.F4.Weak
