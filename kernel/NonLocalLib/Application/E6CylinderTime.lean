module

public import NonLocalLib.Application.E6CylinderApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Right-closed time cells and integration of the energy density
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

variable {h t : ℝ} {i : ℕ}

def index (h t : ℝ) := ⌈t/h⌉₊

theorem index_zero (hh : 0 < h) (ht : t ≤ 0) : index h t = 0 :=
  Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg ht hh.le)

theorem index_succ (hh : 0 < h) :
    index h t = i+1 ↔ t ∈ Ioc (i*h) ((i+1:ℕ)*h) := by
  rw [index,Nat.ceil_eq_iff (Nat.succ_ne_zero i),Nat.succ_sub_one,
    lt_div_iff₀ hh,div_le_iff₀ hh]
  rfl

theorem index_shift (hh : 0 < h) (ht : 0 < t) :
    index h t = index h (t-h) + 1 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (show index h t ≠ 0 from (Nat.ceil_pos.mpr (div_pos ht hh)).ne')
  rw [hj,Nat.succ_inj]
  have h₁ := (index_succ hh).mp hj
  rcases j with _ | j
  · exact (index_zero hh (by simpa using sub_nonpos.mpr h₁.2)).symm
  apply Eq.symm
  rw [index_succ hh]
  simp only [mem_Ioc,Nat.cast_succ,add_mul,one_mul] at h₁ ⊢
  constructor <;> linarith only [h₁.1,h₁.2]

theorem index_meas (hh : 0 < h) : Measurable (index h) :=
  (show Monotone (index h) from fun _ _ h' =>
    Nat.ceil_mono (div_le_div_of_nonneg_right h' hh.le)).measurable

theorem samples {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] (hh : 0 < h) (b : ℕ → Y) :
    StronglyMeasurable (fun t => b (index h t)) :=
  (continuous_of_discreteTopology (f := b)).stronglyMeasurable.comp_measurable (index_meas hh)

theorem cell_mesh {d : ℕ → ℝ} (hp : ∀ n, 0 < d n) (hd : Tendsto d atTop (𝓝 0))
    (t : ℝ) : E6EulerConvergence.Mesh t.toNNReal d (fun n => index (d n) t) := by
  refine ⟨hp,hd,?_⟩
  rcases le_total t 0 with ht|ht
  · simp only [index_zero (hp _) ht,Nat.cast_zero,zero_mul,Real.toNNReal_of_nonpos ht,
      NNReal.coe_zero]
    exact tendsto_const_nhds
  rw [Real.coe_toNNReal t ht]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => t + d n) atTop (𝓝 t) by simpa using hd.const_add t) ?_ ?_
  · exact fun n => (div_le_iff₀ (hp n)).mp (Nat.le_ceil _)
  intro n
  have he := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (div_nonneg ht (hp n).le)) (hp n)
  rw [add_mul,div_mul_cancel₀ _ (hp n).ne',one_mul] at he
  exact he.le

section Rows

variable {b : ℕ → ℝ} {V : ℝ → ℝ}

theorem rows (hh : 0 < h) (he : ∀ i : ℕ, ∀ t ∈ Ioc (i*h) ((i+1:ℕ)*h), V t = b i)
    (N : ℕ) : IntegrableOn V (Ioc 0 (N*h)) ∧
    (∫ t in Ioc 0 (N*h), V t) = ∑ i ∈ Finset.range N, h*b i := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hl : 0 ≤ (n:ℝ)*h := by positivity
    have hg : (n:ℝ)*h ≤ (n+1:ℕ)*h := by
      rw [Nat.cast_succ,add_mul,one_mul]
      exact le_add_of_nonneg_right hh.le
    have ha : V =ᵐ[volume.restrict (Ioc (n*h) ((n+1:ℕ)*h))] fun _ => b n :=
      (ae_restrict_mem measurableSet_Ioc).mono (he n)
    have hi : IntegrableOn V (Ioc (n*h) ((n+1:ℕ)*h)) :=
      (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).congr ha.symm
    rw [← Ioc_union_Ioc_eq_Ioc hl hg]
    refine ⟨ih.1.union hi,?_⟩
    rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc ih.1 hi,
      ih.2,integral_congr_ae ha,setIntegral_const,Real.volume_real_Ioc_of_le hg,
      smul_eq_mul,Finset.sum_range_succ,Nat.cast_succ]
    ring

end Rows

end NonLocalLib.Application.E6Cylinder
