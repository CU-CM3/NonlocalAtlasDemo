module
public import NonLocalLib.Application.P18DiskPrice
public import NonLocalLib.Application.P18Acceleration
public import NonLocalLib.Application.P18InitialTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Pointwise work with the angular crack constant and the exterior trace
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
variable {dload : ℝ → SliceField U ℝ}

-- claim: P18-t3-2@2
/-- Revised (3.7) at every time for the disk problem. The angular surface
coefficient is 4 times the radial factor. The actual zero-extension jump
is counted in full for whole-plane origins, in half for interior origins.
The limit price, weak continuity and identification of velocity are proved. -/
theorem disk_work (whole : Bool) (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hT : 0 < T) (hρ : 0 < ρ)
    (hload : ∀ t ∈ Icc 0 T, HasDerivWithinAt load (dload t) (Icc 0 T) t)
    (hder : ContinuousOn dload (Icc 0 T)) (hd : ∀ n, 0 < δ n)
    (hm : ∀ n, Evolution ρ T load (origins whole U) J p (δ n) (X n) (V n) (A n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (ht : Tendsto δ atTop (𝓝 0)) (hr : 0 < radialMass 2 J)
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M)
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => X n t) atTop (𝓝 (Y t))) :
    Y 0 = u₀ ∧
    (∀ t ∈ Icc 0 T, ∃ M, planarPrice whole (Y t) a b J M (diskLimit whole J f δ (Y t))) ∧
    ∃ z : ℝ → SliceField U ℝ, z 0 = v₀ ∧
      (∀ q : SliceField U ℝ, ContinuousOn (fun r => ⟪z r,q⟫) (Icc 0 T)) ∧
      (∀ ψ dψ : ℝ → SliceField U ℝ, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t,ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪Y t,dψ t⟫)) ∧
      ∀ t ∈ Icc 0 T,
        (∀ c < ‖z t‖^2, ∀ᶠ n in atTop, c < ‖V n t‖^2) ∧
        (diskLimit whole J f δ (Y t)).toReal + ρ / 2 * ‖z t‖ ^ 2 - ⟪load t,Y t⟫ ≤
          (diskLimit whole J f δ u₀).toReal + ρ / 2 * ‖v₀‖ ^ 2 - ⟪load 0,u₀⟫ -
            ∫ s in (0 : ℝ)..t, ⟪dload s,Y s⟫ := by
  let q := NonLocalLib.Application.P19.BoundedDeformation.axes 2 0
  have hq : ‖q‖ = 1 := (NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one _
  obtain ⟨r,hR⟩ := hb.closure.exists_norm_le
  let O : Set (Body 2) := ball 0 (r+1)
  have hin : closure U ⊆ O := fun x hx => mem_ball_zero_iff.mpr ((hR x hx).trans_lt (lt_add_one _))
  have hO : IsOpen O := isOpen_ball
  have hB : Bornology.IsBounded O := Metric.isBounded_ball
  have hc : ContinuousOn load (Icc 0 T) := fun t h => (hload t h).continuousWithinAt
  have hS : MeasurableSet (origins whole U) := by cases whole <;> simp [origins,hU.measurableSet]
  have hD := fun _ : ℕ => origins_include whole U
  have mm := fun n => (hm n).motion hT hc hU hS H hj hJ (hd n)
  obtain ⟨C,_,he⟩ := physical_total H hj hJ hU hb hv h₀ hρ hc hD hd mm hi hi'
  obtain ⟨B,_,hs⟩ := physical_control H hj hJ hU hb hv h₀ hρ hc hD hd mm hi hi'
  have ha := disk_acceleration hq H hj hJ hU hb hd hρ hc mm hs
  have hh (t) (h : t ∈ Icc 0 T) : ∀ n,
      physicalEnergy U (origins whole U) J f (δ n) (X n t) ≤ C := fun n =>
    (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he n t h)
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hy : Y 0 = u₀ := tendsto_nhds_unique (hx 0 h0)
    (tendsto_const_nhds.congr' (.of_forall fun n => (hi n).symm))
  have hg (t) (h : t ∈ Icc 0 T) :
      (∃ M, planarPrice whole (Y t) a b J M (diskLimit whole J f δ (Y t))) ∧
      (∀ c < (diskLimit whole J f δ (Y t)).toReal, ∀ᶠ n in atTop,
        c < physicalEnergy U (origins whole U) J f (δ n) (X n t)) ∧
      Tendsto (fun n => physicalEnergy U (origins whole U) J f (δ n) (Y t)) atTop
        (𝓝 (diskLimit whole J f δ (Y t)).toReal) := by
    obtain ⟨M,hM,hl⟩ := hbound t h
    obtain ⟨w,hw⟩ := bounded_version hU hM (hx t h) hl
    obtain ⟨hf,hc',hd'⟩ := disk_lower whole hq H hj hJ hU hb hO hB hin hd ht hM hw hv
      (hx t h) (hh t h)
    exact And.intro (Exists.intro M (disk_price whole hq H hj hJ hU hb hO hB hin hd ht hM hw hv hr hf))
      (And.intro hc' hd')
  have hinit := (hg 0 h0).2.2
  rw [hy] at hinit
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (SliceField U ℝ) := inferInstance
  exact ⟨hy,fun t h => (hg t h).1,continuousWork hT (interior_dense hU hb) ha hρ
    hload hder mm he hi hi' (fun _ h => hinit.eventually (gt_mem_nhds h)) hx
    (fun u => (diskLimit whole J f δ u).toReal) (fun t h => (hg t h).2.1)⟩

#print axioms disk_work

end NonLocalLib.Application.P18.ScalarSections
