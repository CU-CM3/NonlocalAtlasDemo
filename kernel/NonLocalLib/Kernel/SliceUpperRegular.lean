module

public import NonLocalLib.Kernel.SliceMotion
public import NonLocalLib.Kernel.SliceRepresentation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The derivative formula on bonds which meet neither jumps nor the boundary -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}


def smoothSet (R : Derivative D u) := D \ (R.J : Set ℝ)

theorem Derivative.regular_interval (R : Derivative D u) (hu : IntegrableOn u D)
    (hs : Icc A B ⊆ smoothSet R) (hab : A < B) :
    ∃ c : ℝ, ∀ᵐ t ∂volume, t ∈ Ioo A B → u t = primitive R.g A t + c := by
  obtain ⟨z,hz,hy⟩ := exists_between hab
  have hN : Near R z A B := ⟨⟨hz,hy⟩,fun _ hx => (hs hx).1,
    fun _ ht h => False.elim ((hs (Ioo_subset_Icc_self h)).2 ht)⟩
  have hj : R.size z = 0 := not_ne_iff.mp (mt R.nonzero.mp
    (hs (show z ∈ Icc A B from ⟨hz.le,hy.le⟩)).2)
  obtain ⟨c,hc⟩ := hN.representation hu
  refine ⟨c,?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hc] with t ht hx
  simpa [stepAt,hj] using ht hx

theorem regular_segment (R : Derivative D u) (hu : IntegrableOn u D)
    (hD : IsOpen D) (hh : 0 < h) :
    ∀ᵐ x ∂volume, Icc x (x+h) ⊆ smoothSet R →
      u (x+h) - u x = ∫ t in Ioc x (x+h), R.g t := by
  have hx (p q : ℚ) : ∀ᵐ x ∂volume,
      Icc (p:ℝ) (q:ℝ) ⊆ smoothSet R → (p:ℝ) < x → x+h < (q:ℝ) →
      u (x+h) - u x = ∫ t in Ioc x (x+h), R.g t := by
    by_cases hsub : Icc (p:ℝ) (q:ℝ) ⊆ smoothSet R
    · by_cases hpq : (p:ℝ) < (q:ℝ)
      · obtain ⟨c,hc⟩ := R.regular_interval hu hsub hpq
        filter_upwards [hc,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hc]
          with x ht hv _ h₁ h₂
        rw [ht ⟨h₁,by linarith⟩,hv ⟨by linarith,h₂⟩,add_sub_add_right_eq_sub,
          ← intervalIntegral.integral_of_le (show x ≤ x+h by linarith)]
        unfold primitive
        linarith only [intervalIntegral.integral_add_adjacent_intervals
          (density_interval R.g (p:ℝ) x) (density_interval R.g x (x+h))]
      exact .of_forall fun x _ h₁ h₂ => False.elim (hpq (by linarith))
    exact .of_forall fun _ hs => False.elim (hsub hs)
  have ho : IsOpen (smoothSet R) := hD.sdiff R.J.finite_toSet.isClosed
  filter_upwards [ae_all_iff.mpr (fun p => ae_all_iff.mpr (hx p))] with x ht hs
  have h₀ : x ≤ x+h := by linarith
  obtain ⟨l,lx,hl⟩ := exists_Ioc_subset_of_mem_nhds (ho.mem_nhds (hs (left_mem_Icc.mpr h₀))) (exists_lt _)
  obtain ⟨r,xr,hr⟩ := exists_Ico_subset_of_mem_nhds (ho.mem_nhds (hs (right_mem_Icc.mpr h₀))) (exists_gt _)
  obtain ⟨p,hp,px⟩ := exists_rat_btwn lx
  obtain ⟨q,xq,hq⟩ := exists_rat_btwn xr
  refine ht p q ?_ px xq
  intro t tmem
  rcases le_total t x with hy|hy
  · exact hl ⟨hp.trans_le tmem.1,hy⟩
  rcases le_total t (x+h) with hz|hz
  · exact hs ⟨hy,hz⟩
  · exact hr ⟨hz,tmem.2.trans_lt hq⟩

#print axioms Derivative.regular_interval
#print axioms regular_segment
end NonLocalLib.Kernel.SliceLimit
