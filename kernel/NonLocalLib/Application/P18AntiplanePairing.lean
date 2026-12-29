module
public import NonLocalLib.Application.P18PhysicalControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Theorem 4.4, (4.40), along the displacement limit of Theorem 3.1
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

def pairLimit (U : Set (Body 2)) (J p : ℝ → ℝ) (a : ℝ) (δ : ℕ → ℝ) (z : ℕ → SliceField U ℝ)
    (G : Body 2 → Body 2) (φ : Body 2 → ℝ) (q : Body 2) (L : Body 2 → ℝ) : Prop :=
  Tendsto (fun n => tested U J p (δ n) (zeroOutside (z n)) (probe q L (δ n) φ)) atTop
    (𝓝 (2*(Real.pi*a*radialMass 2 J)*(∫ x in U, ⟪gradient φ x,G x⟫)))

theorem plane_pair (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hd : ∀ n, 0 < δ n)
    (he : ∀ n, stored U J f (δ n) (z n) ≤ B)
    (ht : Tendsto δ atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 v))
    (hg : MemLp G 2 (volume.restrict U)) (hmean : meanGradient U v G)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (hq : ‖q‖ = 1)
    {L : Body 2 → ℝ} (hl : Measurable L) (hL : ∀ ξ, radius ξ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1) :
    pairLimit U J p a δ z G φ q L := by
  let k := sample (hd 0) hj hJ
  have h := scalar_limit H (radial_bound k) hj (radial_data k) hU hb hd he ht hz hg hq
    hmean hφ hk hs hl hL
  have hv : volume.real (ball (0:Body 2) 1) = Real.pi := by
    rw [measureReal_def,EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  rw [hv] at h
  have heq : (∫ x in U, ⟪gradient φ x,G x⟫) = ∫ x in U, ⟪G x,gradient φ x⟫ :=
    integral_congr_ae (.of_forall fun _ => real_inner_comm _ _)
  rw [pairLimit,heq]
  exact h

-- claim: P18-t4-4@1
/-- At any time of the limit in Theorem 3.1 use its L² convergence, approximate
gradient (2.4) and finite bulk term. The physical energy bound follows from
the data and motion. Both the printed test difference at length ε and the
bond difference at ε|ξ| have the coefficient (2.8). No separation of the
failed neighborhoods from the crack or convergence of their indicator
functions is required by this proof. -/
theorem antiplane_pairing (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hm : ∀ n, Motion ρ T load (physicalEnergy U (D n) J f (δ n))
      (X n) (V n) (A n) (R n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (ht : Tendsto δ atTop (𝓝 0))
    (hT : t ∈ Icc 0 T) (hx : Tendsto (fun n => X n t) atTop (𝓝 v))
    (hg : MemLp G 2 (volume.restrict U)) (hmean : meanGradient U v G)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (hq : ‖q‖ = 1) :
    pairLimit U J p a δ (fun n => X n t) G φ q (fun _ => 1) ∧
    pairLimit U J p a δ (fun n => X n t) G φ q radius := by
  obtain ⟨B,_,hB⟩ := physical_control H hj hJ hU hb hv h₀ hρ hload hD hd hm hi hi'
  constructor
  · exact plane_pair H hj hJ hU hb hd (fun n => hB n t hT) ht hx hg hmean hφ hk hs hq
      measurable_const (fun _ _ => ⟨one_pos,le_rfl⟩)
  exact plane_pair H hj hJ hU hb hd (fun n => hB n t hT) ht hx hg hmean hφ hk hs hq
    radius_meas (fun _ hr => ⟨radius_pos _,hr⟩)

#print axioms plane_pair
#print axioms antiplane_pairing

end NonLocalLib.Application.P18.ScalarSections
