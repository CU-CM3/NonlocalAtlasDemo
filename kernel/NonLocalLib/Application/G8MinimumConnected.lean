module

public import NonLocalLib.Application.G8MinimumCarry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Getting from one label ball to the whole closure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

/-- A local inward translation. In a Lipschitz graph chart use the
positive vertical direction and shrink the chart about its centre. -/
def Inward (Ω : Set E) :=
  ∀ x ∈ closure Ω, ∃ y ∈ Ω, ∃ r : ℝ, 0 < r ∧
    ∀ z ∈ Ω ∩ ball x r, ∀ t ∈ Icc (0:ℝ) 1, z + t • (y-x) ∈ Ω

variable {B : Set E}

theorem near_move (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {x : E} (hx : x ∈ Ω) :
    ∃ s : ℝ, 0 < s ∧ ball x s ⊆ Ω ∧
      ∀ y ∈ ball x s, reached μ Ω B y → reached μ Ω B x := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp ho _ hx
  have hp : 0 < r/2 := half_pos hr
  refine ⟨r/2,hp,(ball_subset_ball (half_le_self hr.le)).trans h,?_⟩
  intro y hy hy'
  apply carry ho hb hy' hp
  intro w hw t ht
  apply h
  rw [mem_ball,dist_eq_norm,show w + t • (y-x) - x = (w-x) + t • (y-x) by abel]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,Real.norm_of_nonneg ht.1,← dist_eq_norm,← dist_eq_norm]
  linarith [mem_ball.mp hw.2,mem_ball.mp hy,mul_le_of_le_one_left (dist_nonneg (x := y) (y := x)) ht.2]

theorem propagate (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Inward Ω) (hz : z ∈ Ω) (hr : 0 < r)
    (hs : ball z r ⊆ Ω) :
    ∀ x ∈ closure Ω, reached μ Ω (ball z r) x := by
  let B := ball z r
  let A := {x | reached μ Ω B x}
  let N := Ω \ A
  have hN : IsOpen N := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨s,hs',hi,hh⟩ := near_move (μ := μ) (B := B) ho hb hx.1
    exact ⟨s,hs',fun y hy => ⟨hi hy,fun hy' => hx.2 (hh y hy hy')⟩⟩
  have hg : z ∈ A := by
    refine ⟨r,hr,1,zero_le_one,fun f _ => ?_⟩
    rw [inter_eq_self_of_subset_right hs,one_mul]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  have hm : Ω ⊆ A := hc.subset_left_of_subset_union (reach_open hb) hN
    (Set.disjoint_sdiff_right) (by intro x hx; exact or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩)
    ⟨z,hz,hg⟩
  intro x hx
  obtain ⟨y,hy,s,hs',hi⟩ := hd x hx
  exact carry ho hb (hm hy) hs' hi

end NonLocalLib.Application.G8.Balls.Variational
