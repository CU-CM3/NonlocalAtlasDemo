module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierResult
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · a deterministic finite net of size at most n divided by the mass constant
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

def Pack (Ω : Set (Vec d)) (h : ℝ) (t : Finset (Vec d)) :=
  (∀ x ∈ t, x ∈ Ω) ∧ (t : Set (Vec d)).PairwiseDisjoint (fun x => ball x (h/8))

def Thick (μ : Measure (Vec d)) (Ω : Set (Vec d)) (a h : ℝ) :=
  ∀ x ∈ Ω, a*h^d ≤ μ.real (ball x (h/8))

theorem pack_size [IsProbabilityMeasure μ] (ha : 0 < a) (hm : Thick μ Ω a h)
    (hn : 1 ≤ n*h^d) {t : Finset (Vec d)} (ht : Pack Ω h t) : (t.card:ℝ) ≤ n/a := by
  have he := measureReal_biUnion_finset (μ := μ) ht.2 (fun _ _ => measurableSet_ball)
  have hb := measureReal_mono (subset_univ (⋃ x ∈ t, ball x (h/8))) (μ := μ) (measure_ne_top _ _)
  rw [he,probReal_univ] at hb
  have hc := (Finset.sum_le_sum (s := t) (fun x hx => hm x (ht.1 x hx))).trans hb
  rw [Finset.sum_const,nsmul_eq_mul] at hc
  rw [le_div_iff₀ ha]
  have hn' := mul_le_mul_of_nonneg_left hn (show 0 ≤ (t.card:ℝ)*a by positivity)
  linarith only [hn',mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)]

theorem insert_pack {t : Finset (Vec d)} (ht : Pack Ω h t)
    (hx : x ∈ Ω) (hs : ∀ y ∈ t, h/4 ≤ dist x y) : Pack Ω h (insert x t) := by
  refine ⟨?_,?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx
    · exact ht.1 _ hy
  · have hdis (y : Vec d) (hy : y ∈ t) : Disjoint (ball x (h/8)) (ball y (h/8)) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      linarith only [mem_ball.mp hz,mem_ball.mp hz',dist_triangle x z y,dist_comm z x,hs y hy]
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl|hu' <;> rcases Finset.mem_insert.mp hv with rfl|hv'
    · exact (huv rfl).elim
    · exact hdis v hv'
    · exact (hdis u hu').symm
    · exact ht.2 hu' hv' huv

theorem net [IsProbabilityMeasure μ] (ha : 0 < a) (hm : Thick μ Ω a h)
    (hh : 0 < h) (hn : 1 ≤ n*h^d) :
    ∃ t : Finset (Vec d), Pack Ω h t ∧ (t.card:ℝ) ≤ n/a ∧
      ∀ x ∈ Ω, ∃ y ∈ t, dist x y < h/4 := by
  let S := {k : ℕ | ∃ t : Finset (Vec d), Pack Ω h t ∧ t.card = k}
  obtain ⟨N,hN⟩ := exists_nat_gt ((n:ℝ)/a)
  have hf : S.Finite := by
    apply (finite_Iic N).subset
    rintro k ⟨t,ht,rfl⟩
    have he := (pack_size ha hm hn ht).trans hN.le
    exact_mod_cast he
  have h0 : 0 ∈ S := ⟨∅,by simp [Pack],rfl⟩
  obtain ⟨k,hk,hmax⟩ := hf.toFinset.exists_max_image id ⟨0,hf.mem_toFinset.mpr h0⟩
  obtain ⟨t,ht,rfl⟩ := hf.mem_toFinset.mp hk
  refine ⟨t,ht,pack_size ha hm hn ht,?_⟩
  intro x hx
  by_contra! he
  have hn' : x ∉ t := fun h => by have := he x h; rw [dist_self] at this; linarith
  have hs : (insert x t).card ∈ S := ⟨_,insert_pack ht hx he,rfl⟩
  have h := hmax _ (hf.mem_toFinset.mpr hs)
  simp [Finset.card_insert_of_notMem hn'] at h

end NonLocalLib.Application.G8.PowerBarrier
