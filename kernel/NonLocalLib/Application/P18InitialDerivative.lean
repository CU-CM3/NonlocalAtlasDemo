module
public import NonLocalLib.Application.P18DiskWork
public import NonLocalLib.Kernel.PreparedVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial derivative for the two physical choices of origins
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}
variable {load : ℝ → SliceField U ℝ}
  {u₀ v₀ : SliceField U ℝ} {D : ℕ → Set (Body 2)}
  {X V A R : ℕ → ℝ → SliceField U ℝ}
variable {Y Ψ dΨ d₂Ψ : ℝ → SliceField U ℝ} {Φ : ℝ → Body 2 → ℝ}
  {Γ : ℝ → Body 2 → Body 2}
open NonLocalLib.Kernel.TimeProbes

/-- At time zero the velocity is recovered strongly for any uniform
displacement limit in Theorem 3.1. This uses only the displacement bound
at zero. Both the body-start energy and the full-origin force are covered. -/
theorem antiplane_initial (whole : Bool) (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hT : 0 < T) (hρ : 0 < ρ)
    (hc : ContinuousOn load (Icc 0 T)) (hd : ∀ n, 0 < δ n)
    (hm : ∀ n, Evolution ρ T load (origins whole U) J p (δ n) (X n) (V n) (A n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (ht : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hinit : ∀ᵐ z ∂volume.restrict U, ‖u₀ z‖ ≤ M)
    {l : ℕ → ℕ} (hx : TendstoUniformlyOn (X ∘ l) Y atTop (Icc 0 T)) :
    HasDerivWithinAt Y v₀ (Icc 0 T) 0 := by
  let q := NonLocalLib.Application.P19.BoundedDeformation.axes 2 0
  have hq : ‖q‖ = 1 := (NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one _
  obtain ⟨r,hR⟩ := hb.closure.exists_norm_le
  let O : Set (Body 2) := ball 0 (r+1)
  have hin : closure U ⊆ O := fun x hx => mem_ball_zero_iff.mpr ((hR x hx).trans_lt (lt_add_one _))
  have hO : IsOpen O := isOpen_ball
  have hB : Bornology.IsBounded O := Metric.isBounded_ball
  have hS : MeasurableSet (origins whole U) := by cases whole <;> simp [origins,hU.measurableSet]
  have hD := fun _ : ℕ => origins_include whole U
  have mm := fun n => (hm n).motion hT hc hU hS H hj hJ (hd n)
  obtain ⟨C,_,he⟩ := physical_total H hj hJ hU hb hv h₀ hρ hc hD hd mm hi hi'
  obtain ⟨B,_,hs⟩ := physical_control H hj hJ hU hb hv h₀ hρ hc hD hd mm hi hi'
  have ha := disk_acceleration hq H hj hJ hU hb hd hρ hc mm hs
  obtain ⟨w,hw⟩ := has_version hU hM hinit
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hp (n) : physicalEnergy U (origins whole U) J f (δ n) u₀ ≤ C := by
    have h := he n 0 h0
    rw [NonLocalLib.Kernel.Trajectory.total,hi] at h
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans h
  have hlim := (disk_lower whole hq H hj hJ hU hb hO hB hin hd ht hM hw hv
    (tendsto_const_nhds (x := u₀)) hp).2.2
  refine prepared_derivative hT.le hρ hc mm he (interior_dense hU hb) ha hi hi' hlim ?_ hx
  intro j v hj' hv' _
  have hl := visible_limit whole hq H hj hJ hU hb hO hB hin hd ht hM hw hv
  rw [diskLimit,hl.liminf_eq]
  exact below_liminf (visible_lower whole hq H hj hJ hU hb hO hB
    (fun n => hd (j n)) (ht.comp hj') hM hw hv') (fun _ => ENNReal.toReal_nonneg)

#print axioms antiplane_initial

end NonLocalLib.Application.P18.ScalarSections
