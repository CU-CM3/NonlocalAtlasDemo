module

public import NonLocalLib.Application.E6CylinderGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The common limit of cylinder grids and its continuity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

open E6Mild E6StepMoment E6EulerGrid E6EulerConvergence E6EulerContinuity
open NonLocalLib.Kernel ContractiveExtension

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {J : Resolver ν}
    {h k r : ℝ} {t : ℝ≥0}

/-- A single estimate covers both the Cauchy property and the comparison
of different meshes, including sequences of end times tending to zero. -/
theorem Compare.same (hJ : Compare J) (hd : Approx J) (f : bounded ν)
    {A : Type*} {l : Filter A} {a b : A → ℝ} {i j : A → ℕ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hs : Tendsto a l (𝓝 0)) (hr : Tendsto b l (𝓝 0)) {z : ℝ}
    (hi : Tendsto (fun n => (i n:ℝ)*a n) l (𝓝 z))
    (hj : Tendsto (fun n => (j n:ℝ)*b n) l (𝓝 z)) :
    Tendsto (fun n => dist ((J (a n))^[i n] f).val ((J (b n))^[j n] f).val) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h₁ : 0 < ε/3 := by positivity
  obtain ⟨r,hr',hf⟩ := hd f _ h₁
  let D := dist (J r f).val f.val / r
  have hl : Tendsto (fun n => variance (a n) (b n) (i n*a n) (j n*b n)*D^2)
      l (𝓝 0) := by
    simpa only [variance,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,zero_mul]
      using (((((hi.sub hj).pow 2).add (hi.mul hs)).add (hj.mul hr)).mul_const (D^2))
  filter_upwards [hl.eventually (gt_mem_nhds (pow_pos h₁ 2))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  have he := (hJ.square (ha n) (hb n) hr' f (i n) (j n)).trans_lt hn
  have h₂ : dist ((J (a n))^[i n] (J r f)).val ((J (b n))^[j n] (J r f)).val < ε/3 :=
    lt_of_not_ge (fun h => he.not_ge (pow_le_pow_left₀ h₁.le h 2))
  apply (dist_triangle _ ((J (b n))^[j n] (J r f)).val _).trans_lt
  have h₃ := dist_triangle ((J (a n))^[i n] f).val ((J (a n))^[i n] (J r f)).val
    ((J (b n))^[j n] (J r f)).val
  have h₄ := (hJ.close (ha n) f (J r f) (i n)).trans_eq (dist_comm _ _)
  have h₅ := hJ.close (hb n) (J r f) f (j n)
  linarith only [h₂,h₃,h₄,h₅,hf]

theorem Compare.construct (hJ : Compare J) (hd : Approx J) : ∃ U, Limit J U := by
  have ha (t : ℝ≥0) (f : bounded ν) :
      ∃ u : bounded ν, (t = 0 → u = f) ∧
        (0 < t → Tendsto (fun n => run J t n f) atTop (𝓝 u.val)) := by
    rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
    · exact ⟨f,fun _ => rfl,fun h => (ht.not_lt h).elim⟩
    have hc : CauchySeq (fun n => run J t n f) := by
      apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
      rw [← prod_atTop_atTop_eq]
      have h := equal_grid ht
      exact hJ.same hd f (a := width t ∘ Prod.fst) (b := width t ∘ Prod.snd)
        (i := fun n : ℕ × ℕ => n.1+1) (j := fun n => n.2+1)
        (fun n => h.pos n.1) (fun n => h.pos n.2) (h.small.comp tendsto_fst)
        (h.small.comp tendsto_snd) (h.endpt.comp tendsto_fst) (h.endpt.comp tendsto_snd)
    obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
    obtain ⟨B,hB,hb⟩ := E6StepMoment.bound f
    have hb' : Cap ν u B := E6StepIteration.closed hu
      (Eventually.of_forall fun n => hJ.cap (width_pos ht n) f hB.le hb (n+1))
    refine ⟨⟨u,?_⟩,fun h => (ht.ne' h).elim,fun _ => hu⟩
    apply memLp_top_of_bound (Lp.stronglyMeasurable u).aestronglyMeasurable B
    simpa only [Real.norm_eq_abs] using (show ∀ᵐ x ∂ν, |u x| ≤ B from hb')
  choose U h₁ h₂ using ha
  exact ⟨U,fun f => h₁ _ f rfl,fun t ht f => h₂ t f ht⟩

variable {U : ℝ≥0 → bounded ν → bounded ν}

theorem Compare.mesh (hJ : Compare J) (hd : Approx J) (hU : Limit J U)
    {a : ℕ → ℝ} {i : ℕ → ℕ} (ha : Mesh t a i) (f : bounded ν) :
    Tendsto (fun n => ((J (a n))^[i n] f).val) atTop (𝓝 (U t f).val) := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t
    have hz : Mesh 0 a (fun _ => 0) :=
      ⟨ha.pos,ha.small,by simp only [Nat.cast_zero,zero_mul,NNReal.coe_zero]; exact tendsto_const_nhds⟩
    rw [hU.start,tendsto_iff_dist_tendsto_zero]
    have h := hJ.same (i := i) (j := fun _ => 0) hd f ha.pos hz.pos ha.small hz.small
      ha.endpt hz.endpt
    simpa only [Function.iterate_zero_apply] using h
  have hb := equal_grid ht
  apply near (hU.endpt t ht f)
  unfold run
  exact hJ.same (i := i) (j := fun n => n+1) hd f ha.pos hb.pos ha.small hb.small
    ha.endpt hb.endpt

theorem Compare.time (hJ : Compare J) (hd : Approx J) (hU : Limit J U)
    (f : bounded ν) : Continuous fun t => (U t f).val := by
  apply continuous_iff_seqContinuous.mpr
  intro s t ht
  choose h i hh hs he hb using fun n => hU.sample (s n) f (E6Dissipation.ε_pos n)
  have ht' : Tendsto (fun n => (s n:ℝ)) atTop (𝓝 (t:ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp ht
  have ha : Mesh t h i := ⟨hh,squeeze_zero (fun n => (hh n).le)
    (fun n => (hs n).le) E6Dissipation.ε_lim,
    ht'.congr' (Eventually.of_forall fun n => (he n).symm)⟩
  apply near (hJ.mesh hd hU ha f)
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hb n).le) E6Dissipation.ε_lim

theorem Compare.order_limit (hJ : Compare J) (hU : Limit J U)
    (t : ℝ≥0) (f g : bounded ν) :
    directed (U t f).val (U t g).val ≤ directed f.val g.val := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t
    rw [hU.start,hU.start]
  apply le_of_tendsto (continuous_directed.continuousAt.tendsto.comp
    ((hU.endpt t ht f).prodMk_nhds (hU.endpt t ht g)))
  exact Eventually.of_forall fun n => hJ.order_iter (width_pos ht n) f g (n+1)

#print axioms Compare.construct
#print axioms Compare.time
#print axioms Compare.order_limit

end NonLocalLib.Application.E6Cylinder
