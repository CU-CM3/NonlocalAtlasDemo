module

public import NonLocalLib.Kernel.SliceGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # From essential traces to limits of mean absolute deviation -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {t : ℝ}

def meanDist (u : ℝ → ℝ) (a A B : ℝ) :=
  (∫ x in Ioo A B, |u x-a|) / (B-A)

theorem meanDist_close (hu : IntegrableOn u (Ioo A B)) (hab : A < B) (a : ℝ)
    {c : ℝ} (he : 0 < ε)
    (hk : ∀ᵐ x ∂volume.restrict (Ioo A B), dist (u x) c < ε/2) :
    dist (meanDist u a A B) |c-a| < ε := by
  have hi : IntegrableOn (fun x => |u x-a|) (Ioo A B) :=
    (hu.sub (integrableOn_const measure_Ioo_lt_top.ne)).abs
  have hm : ∀ᵐ x ∂volume.restrict (Ioo A B), |c-a|-ε/2 ≤ |u x-a| ∧ |u x-a| ≤ |c-a|+ε/2 := by
    filter_upwards [hk] with x hx
    rw [Real.dist_eq] at hx
    constructor <;> linarith [abs_sub_le (u x) c a,abs_sub_le c (u x) a,abs_sub_comm c (u x)]
  have hl := integral_mono_ae (integrableOn_const measure_Ioo_lt_top.ne) hi
    (hm.mono fun _ hx => hx.1)
  have hr := integral_mono_ae hi (integrableOn_const measure_Ioo_lt_top.ne)
    (hm.mono fun _ hx => hx.2)
  rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab.le),smul_eq_mul,
    mul_comm] at hl hr
  have h₁ := (le_div_iff₀ (sub_pos.mpr hab)).mpr hl
  have h₂ := (div_le_iff₀ (sub_pos.mpr hab)).mpr hr
  rw [Real.dist_eq,abs_lt,meanDist]
  constructor <;> linarith only [h₁,h₂,he]

theorem left_mean {c : ℝ} (hD : IsOpen D) (ht : t ∈ D) (hu : IntegrableOn u D)
    (hc : Tendsto u (leftSide t) (𝓝 c)) (a : ℝ) :
    Tendsto (fun x => meanDist u a x t) (𝓝[<] t) (𝓝 |c-a|) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨s,hs,r,hr,hk⟩ := Filter.mem_inf_iff.mp (Metric.tendsto_nhds.mp hc (ε/2) (by positivity))
  obtain ⟨l,hl,hi⟩ := (nhdsLT_basis t).mem_iff.mp
    (inter_mem hs (nhdsWithin_le_nhds (hD.mem_nhds ht)))
  filter_upwards [Ioo_mem_nhdsLT hl] with x hx
  have hm : Ioo x t ⊆ s ∩ D := (Ioo_subset_Ioo_left hx.1.le).trans hi
  refine meanDist_close (hu.mono_set (hm.trans inter_subset_right)) hx.2 a he ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hr] with y hy hz
  exact (show y ∈ {y | dist (u y) c < ε/2} by rw [hk]; exact ⟨(hm hz).1,hy⟩)

#print axioms meanDist_close
#print axioms left_mean
end NonLocalLib.Kernel.SliceLimit
