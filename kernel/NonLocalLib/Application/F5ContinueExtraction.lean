module

public import NonLocalLib.Application.F5RoundTwo
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compactness with a vanishing oscillation error

The normalized heights can be multivalued at finite scales. A choice of
representatives need not be continuous. Only the tail of the sequence
must share each prescribed modulus on each fixed compact disk.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open Set Filter Topology Metric
variable {n : ℕ}
local notation "X" => Space n


variable {f : ℕ → Space n → ℝ}

def TailModulus (f : ℕ → X → ℝ) :=
  ∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1,
    ∀ᶠ j in atTop, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → dist x y < δ → dist (f j x) (f j y) < ε

def LocalLimit (f : ℕ → X → ℝ) (u : X → ℝ) :=
  ∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x, ‖x‖ ≤ R → dist (f j x) (u x) < ε

theorem tail_subseq (h : TailModulus f) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TailModulus (f ∘ φ) := by
  intro R hr ε hε
  obtain ⟨δ,hd,hδ⟩ := h R hr ε hε
  exact ⟨δ,hd,hφ.tendsto_atTop.eventually hδ⟩

theorem compact_at_point (x : X) (hb : ∃ B, ∀ᶠ j in atTop, |f j x| ≤ B) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ j, f j x ∈ K := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  refine ⟨(fun j => f j x) '' (Iio N) ∪ Icc (-B) B,
    ((finite_Iio N).image _).isCompact.union isCompact_Icc,?_⟩
  intro j
  rcases lt_or_ge j N with h|h
  · exact .inl (mem_image_of_mem _ h)
  exact .inr (abs_le.mp (hN j h))

theorem dense_subseq (d : ℕ → X) (hb : ∀ x, ∃ B, ∀ᶠ j in atTop, |f j x| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℕ → ℝ, ∀ i, Tendsto
      (fun j => f (φ j) (d i)) atTop (𝓝 (u i)) := by
  choose K hk hx using fun i => compact_at_point (d i) (hb _)
  let U := fun j i => f j (d i)
  have hin (j : ℕ) : U j ∈ {F : ℕ → ℝ | ∀ i, F i ∈ K i} := fun i => hx i j
  obtain ⟨u,_,φ,hφ,hu⟩ := (isCompact_pi_infinite hk).tendsto_subseq hin
  exact ⟨φ,hφ,u,tendsto_pi_nhds.mp hu⟩

theorem local_cauchy {d : ℕ → X} (hd : DenseRange d) (h : TailModulus f)
    {u : ℕ → ℝ} (hu : ∀ i, Tendsto (fun j => f j (d i)) atTop (𝓝 (u i))) :
    ∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ x, ‖x‖ ≤ R →
      dist (f i x) (f j x) < ε := by
  intro R hr ε hε
  obtain ⟨δ,hδ,hmod⟩ := h (R+1) (by positivity) (ε/4) (by positivity)
  have cover : closedBall (0:X) R ⊆ ⋃ i, ball (d i) δ := by
    intro z _
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hd z δ hδ.1
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨T,hT⟩ := (isCompact_closedBall (0:X) R).elim_finite_subcover
    _ (fun _ => isOpen_ball) cover
  have hall : ∀ᶠ j in atTop, ∀ i ∈ (T : Set ℕ), dist (f j (d i)) (u i) < ε/4 :=
    (eventually_all_finite T.finite_toSet).mpr fun i _ =>
      Metric.tendsto_nhds.mp (hu i) _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hmod.and hall)
  refine ⟨N,?_⟩
  intro i hi j hj x hx
  obtain ⟨m,hm,hx'⟩ := mem_iUnion₂.mp (hT (mem_closedBall_zero_iff.mpr hx))
  have hdist : dist x (d m) < δ := hx'
  have hdist' : dist (d m) x < δ := by rwa [dist_comm]
  have hy : ‖d m‖ ≤ R+1 := by
    rw [dist_eq_norm] at hdist'
    linarith [hδ.2,norm_sub_norm_le (d m) x]
  have hx₁ : ‖x‖ ≤ R+1 := by linarith
  have h₁ := (hN i hi).1 x _ hx₁ hy hdist
  have h₂ := (hN j hj).1 x _ hx₁ hy hdist
  have h₃ := (hN i hi).2 m hm
  have h₄ := (hN j hj).2 m hm
  exact (dist_triangle4_right _ _ (f i (d m)) (f j (d m))).trans_lt
    (by linarith only [h₁,h₂,h₃,h₄,dist_triangle_right (f i (d m)) (f j (d m)) (u m)])

theorem tail_compact (h : TailModulus f)
    (hb : ∀ x, ∃ B, ∀ᶠ j in atTop, |f j x| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : X → ℝ, Continuous u ∧ LocalLimit (f ∘ φ) u := by
  let d := TopologicalSpace.denseSeq X
  obtain ⟨φ,hφ,w,hw⟩ := dense_subseq d hb
  have ht := tail_subseq h hφ
  have hc := local_cauchy (TopologicalSpace.denseRange_denseSeq X) ht hw
  have hj (x : X) : CauchySeq (fun j => (f ∘ φ) j x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hc (‖x‖+1) (by positivity) ε hε
    exact ⟨N,fun i hi j hj => hN i hi j hj x (by linarith)⟩
  choose u hu using fun x => cauchySeq_tendsto_of_complete (hj x)
  refine ⟨φ,hφ,u,?_,?_⟩
  · apply Metric.continuous_iff.mpr
    intro x ε hε
    obtain ⟨δ,hδ,hm⟩ := ht (‖x‖+1) (by positivity) _ (half_pos hε)
    refine ⟨δ,hδ.1,fun y hy => ?_⟩
    refine lt_of_le_of_lt (le_of_tendsto ((hu y).dist (hu x)) ?_) (half_lt_self hε)
    filter_upwards [hm] with j hj
    apply (hj y x _ (by linarith) hy).le
    rw [dist_eq_norm] at hy
    linarith [norm_sub_norm_le y x,hδ.2]
  intro R hr ε hε
  obtain ⟨N,hN⟩ := hc R hr _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with i hi
  intro x hx
  refine lt_of_le_of_lt (le_of_tendsto (tendsto_const_nhds.dist (hu x)) ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N] with j hj
  exact (hN i hi j hj x hx).le

#print axioms tail_compact

end NonLocalLib.Application.F5.Blowup
