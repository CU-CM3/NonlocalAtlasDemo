module

public import NonLocalLib.Application.I6FifthFaceFTC
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A surface moment as a volume integral on either adjacent cell
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet
variable (U : Sheet d)

def supported (ψ : Plane d → ℝ) := ∀ z, U.level z = 0 → z ∉ U.patch → ψ z = 0

def select (ψ : Plane d → ℝ) (f : Field d) := ∫ z, ψ z * f.u z ∂U.face

theorem volume_select {ψ : Plane d → ℝ} (hc : Continuous ψ) (f : Field d) :
    (∫ x in U.tube 1, U.density ψ f x) = U.select ψ f := by
  rw [← (U.stream_volume (U.density_cont hc f) zero_le_one).2,one_mul,
    (U.along (Hub.sample_cont (U.density_cont hc f)) 1).2]
  exact integral_congr_ae (U.face_ae.mono fun _ hz => U.fundamental hc f hz)

theorem off_tube {ψ : Plane d → ℝ} (hs : U.supported ψ) (f : Field d)
    {x : Plane d} (hx : 0 ≤ U.level x) (hn : x ∉ U.tube 1) :
    U.density ψ f x = 0 := by
  by_cases ht : U.foot x ∈ U.patch
  · have he : U.decay x = 0 := by
      rw [decay,max_eq_right (sub_nonpos.mpr _)]
      exact le_of_not_ge (fun h => hn ⟨ht,hx,h⟩)
    simp [density,mass,flux,he]
  simp [density,mass,flux,hs _ (U.foot_zero _) ht]

theorem cell_select {ψ : Plane d → ℝ} (hc : Continuous ψ) (hs : U.supported ψ)
    {K : Set (Plane d)} (hk : MeasurableSet K)
    (h₁ : U.tube 1 ⊆ K) (h₂ : ∀ x ∈ K, 0 ≤ U.level x) (f : Field d) :
    (∫ x in K, U.density ψ f x) = U.select ψ f := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hk h₁
    (fun x h => U.off_tube hs f (h₂ x h.1) h.2)]
  exact U.volume_select hc f

theorem boundary_select {ψ : Plane d → ℝ} {s : Set (Plane d)}
    (hy : U.patch ⊆ frontier s) (f : Field d) (hf : tsupport f.u ⊆ interior s) :
    U.select ψ f = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [U.face_ae] with z hz
  rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport f.u from fun h => (hy hz).2 (hf h)),
    mul_zero,Pi.zero_apply]

#print axioms cell_select
#print axioms boundary_select

end Sheet

end NonLocalLib.Application.I6.Graded.Fifth
