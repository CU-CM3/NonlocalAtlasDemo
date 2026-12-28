module

public import NonLocalLib.Kernel.SliceMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Intrinsic jump set using the two one-sided Lebesgue limits -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {t : ℝ}

variable (R : Derivative D u)

open scoped Classical

theorem right_mean {c : ℝ} (hD : IsOpen D) (ht : t ∈ D) (hu : IntegrableOn u D)
    (hc : Tendsto u (rightSide t) (𝓝 c)) (a : ℝ) :
    Tendsto (fun x => meanDist u a t x) (𝓝[>] t) (𝓝 |c-a|) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨s,hs,r,hr,hk⟩ := Filter.mem_inf_iff.mp (Metric.tendsto_nhds.mp hc (ε/2) (by positivity))
  obtain ⟨l,hl,hi⟩ := (nhdsGT_basis t).mem_iff.mp
    (inter_mem hs (nhdsWithin_le_nhds (hD.mem_nhds ht)))
  filter_upwards [Ioo_mem_nhdsGT hl] with x hx
  have hm : Ioo t x ⊆ s ∩ D := (Ioo_subset_Ioo_right hx.2.le).trans hi
  refine meanDist_close (hu.mono_set (hm.trans inter_subset_right)) hx.1 a he ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hr] with y hy hz
  exact (show y ∈ {y | dist (u y) c < ε/2} by rw [hk]; exact ⟨(hm hz).1,hy⟩)

/-- A single pair of different one-sided Lebesgue limits. -/
def lebesgueJumps (D : Set ℝ) (u : ℝ → ℝ) := {t ∈ D | ∃ l r : ℝ,
  Tendsto (fun x => meanDist u l x t) (𝓝[<] t) (𝓝 0) ∧
  Tendsto (fun x => meanDist u r t x) (𝓝[>] t) (𝓝 0) ∧ l ≠ r}

theorem Derivative.lebesgue_eq (hD : IsOpen D) (hu : IntegrableOn u D) :
    lebesgueJumps D u = ↑R.J := by
  ext x
  constructor
  · rintro ⟨hx,l,r,hl,hr,hn⟩
    obtain ⟨y,hy,hz⟩ := R.traces hD hu hx
    have h₁ := sub_eq_zero.mp (abs_eq_zero.mp
      (tendsto_nhds_unique (left_mean hD hx hu hy l) hl))
    have h₂ := sub_eq_zero.mp (abs_eq_zero.mp
      (tendsto_nhds_unique (right_mean hD hx hu hz r) hr))
    exact R.nonzero.mp fun he => hn (by linarith)
  · intro hx
    have hm := (R.atoms x hx).1
    obtain ⟨y,hy,hz⟩ := R.traces hD hu hm
    exact ⟨hm,y,y+R.size x,by simpa using left_mean hD hm hu hy y,
      by simpa using right_mean hD hm hu hz (y+R.size x),
      fun he => R.nonzero.mpr hx (by linarith)⟩

#print axioms right_mean
#print axioms Derivative.lebesgue_eq
end NonLocalLib.Kernel.SliceLimit
