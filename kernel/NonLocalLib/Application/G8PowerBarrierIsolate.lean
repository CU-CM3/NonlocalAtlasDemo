module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierResult
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · the nearest label and the local form of (11)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable {Ω : Set (Vec d)} {M a : ℝ} {μ : Measure (Vec d)}

variable [Fintype ι]

theorem isolate (ho : IsOpen Ω) (hi : L i ∈ Ω) (hp : 0 < p) (ha : 0 ≤ α)
    (hr : 0 < R) (hw : ∀ y ∈ Ω \ range L, infDist y (range L) ≤ R →
      γ y = 1+(p/infDist y (range L))^α)
    (hb : 0 < b) (hl : ∀ x ∈ Ω, f x ∈ Icc b F) (hf : ContDiffAt ℝ 1 f (L i)) :
    ∃ r D, Local L i γ f r p α b F D := by
  obtain ⟨J,t,ht,hj⟩ := hf.exists_lipschitzOnWith
  let S := range L \ {L i}
  have hs : Sᶜ ∈ 𝓝 (L i) :=
    ((finite_range L).sdiff (t := {L i})).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨s,hs',hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hi)
    (inter_mem ht (inter_mem hs (ball_mem_nhds _ hr))))
  have he (y : Vec d) (hy : y ∈ ball (L i) (s/2)) : y ∈ ball (L i) s :=
    ball_subset_ball (by linarith) hy
  have hd (y : Vec d) (hy : y ∈ ball (L i) (s/2)) :
      infDist y (range L) = dist y (L i) := by
    refine le_antisymm (infDist_le_dist_of_mem (mem_range_self _))
      ((le_infDist ⟨L i,mem_range_self _⟩).mpr ?_)
    intro z hz
    by_cases h : z = L i
    · rw [h]
    have hzs : s ≤ dist z (L i) := le_of_not_gt fun h' =>
      (hsub (mem_ball.mpr h')).2.2.1 ⟨hz,h⟩
    linarith only [hzs,mem_ball.mp hy,dist_triangle_left z (L i) y]
  refine ⟨s/2,J,by positivity,hp,ha,?_,?_,hb,?_,J.coe_nonneg,?_⟩
  · rintro y ⟨hy,hz⟩
    exact of_not_not fun h => (hsub (he y hy)).2.2.1 ⟨hz,h⟩
  · rintro y ⟨hy,hz⟩
    have hh := hsub (he y hy)
    rw [hw _ ⟨hh.1,hz⟩ (by rw [hd y hy]; exact (mem_ball.mp hh.2.2.2).le),hd y hy]
  · exact fun y hy => hl _ (hsub (he y hy)).1
  · intro x hx y hy
    rw [← Real.dist_eq]
    exact hj.dist_le_mul _ (hsub (he y hy)).2.1 _ (hsub (he x hx)).2.1

end NonLocalLib.Application.G8.PowerBarrier
