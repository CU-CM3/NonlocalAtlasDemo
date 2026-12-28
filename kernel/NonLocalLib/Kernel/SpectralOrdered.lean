module

public import NonLocalLib.Kernel.SpectralFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Rayleigh bounds from an ordered finite eigenbasis -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}
variable {I : Type*} [Fintype I] {U : Form H Y} {e : I → H} {q : I → ℝ}

theorem Diagonal.below (D : Diagonal U e q) (s : Finset I) (h : ∀ i ∉ s, a ≤ q i)
    (y : Y) : ∃ z ∈ blockSpace e s, ENNReal.ofReal (a * ‖U.lift y-z‖^2) ≤ U.cost y := by
  classical
  obtain ⟨c,hc,he⟩ := D.expansion y
  refine ⟨∑ i ∈ s, c i • e i,?_,?_⟩
  · apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr
      ⟨(⟨i,hi⟩:s),rfl⟩))
  · rw [hc,← Finset.sum_add_sum_compl s,add_sub_cancel_left,ortho_norm D.ortho,he,Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (h i (Finset.mem_compl.mp hi)) (sq_nonneg (c i))) ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (D.pos i) (sq_nonneg _)

theorem Diagonal.trial (D : Diagonal U e q) (s : Finset I) (h : ∀ i ∈ s, q i ≤ a)
    (z : H) (hz : z ∈ blockSpace e s) :
    ∃ y, U.lift y = z ∧ U.cost y ≤ ENNReal.ofReal (a * ‖z‖^2) := by
  classical
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  let c := fun i : I => if hi : i ∈ s then d ⟨i,hi⟩ else 0
  have hc : ∑ i, c i • e i = z := by
    rw [← Finset.sum_subset (s.subset_univ) (f := fun i => c i • e i)
      (fun i _ hi => by simp [c,hi]),Finset.sum_subtype (F := (inferInstance : Fintype ↥s)) s (fun i => Iff.rfl)]
    simpa [c] using hd
  obtain ⟨y,hy,he⟩ := D.realize c
  refine ⟨y,hy.trans hc,?_⟩
  rw [he,← hc,ortho_norm D.ortho,Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
  · simp [c,hi]

def orderedLevel {m : ℕ} {e : Fin m → H} {q : Fin m → ℝ} (D : Diagonal U e q)
    (h : Monotone q) (i : Fin m) : Level U i.val (q i) where
  nonneg := D.pos _
  low := blockSpace e (Finset.Iio i)
  test := blockSpace e (Finset.Iic i)
  finLow := by infer_instance
  finTest := by infer_instance
  dimLow := (block_rank D.ortho _).trans (Fin.card_Iio i)
  dimTest := (block_rank D.ortho _).trans (Fin.card_Iic i)
  below := D.below _ fun _ hj => h (le_of_not_gt (fun h' => hj (Finset.mem_Iio.mpr h')))
  trial := D.trial _ fun _ hj => h (Finset.mem_Iic.mp hj)

#print axioms Diagonal.below
#print axioms Diagonal.trial
#print axioms orderedLevel
end NonLocalLib.Kernel.VariationalSpectrum
