module

public import NonLocalLib.Application.P5Interior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# P5 · Lower bound from the mass inside the collar

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Section 2.3. The estimate first treats a fixed inner domain, not a
family with a shrinking boundary layer. It uses scalar translations in
the bond direction and the exact angular average of squared projections.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open RadialMoment Metric
variable {U : Set (V d)} {R D : ℝ}

def profile (ρ : ℝ → ℝ) (z : V d) := ρ ‖z‖

def innerMoment (d : ℕ) (ρ : ℝ → ℝ) (D : ℝ) :=
  ∫ z : V d, moment (short (profile ρ) D) z

def energy (ρ : ℝ → ℝ) (u : Lp (V d) 2 (fieldMeasure Ω)) :=
  ∫ p, squareDensity ρ u p ∂(fieldMeasure Ω).prod (fieldMeasure Ω)

theorem energy_nonneg (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (u : Lp (V d) 2 (fieldMeasure Ω)) : 0 ≤ energy ρ u :=
  integral_nonneg (fun _ => mul_nonneg (hp _ (norm_nonneg _)) (sq_nonneg _))

theorem innerMoment_eq (d : ℕ) (ρ : ℝ → ℝ) (D : ℝ) :
    innerMoment d ρ D = ∫ z in ball (0:V d) D, ‖z‖ ^ 2 * ρ ‖z‖ := by
  have he : moment (short (profile (d:=d) ρ) D) =
      (ball (0:V d) D).indicator (fun z => ‖z‖ ^ 2 * ρ ‖z‖) := by
    funext z
    by_cases hz : ‖z‖ < D <;> simp [moment,short,indicator,profile,mem_ball,hz]
  rw [innerMoment,he,integral_indicator measurableSet_ball]

theorem innerMoment_integrable
    (hi : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume) (D : ℝ) :
    Integrable (moment (short (profile (d:=d) ρ) D)) volume := by
  have h := (hi.integrableOn_isCompact (isCompact_closedBall (0:V d) D)).mono_set
    ball_subset_closedBall
  refine (h.integrable_indicator measurableSet_ball).congr ?_
  filter_upwards with z
  by_cases hz : ‖z‖ < D <;> simp [moment,short,indicator,profile,mem_ball,hz]

theorem innerMoment_pos (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hi : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume)
    (hs : 0 < volume {z : V d | 0 < ‖z‖ ∧ ‖z‖ < D ∧ 0 < ρ ‖z‖}) :
    0 < innerMoment d ρ D := by
  have hn : 0 ≤ moment (short (profile (d:=d) ρ) D) := by
    intro z
    refine mul_nonneg (sq_nonneg _) ?_
    unfold short
    split
    · exact hp _ (norm_nonneg _)
    exact le_rfl
  apply (integral_pos_iff_support_of_nonneg hn (innerMoment_integrable hi D)).mpr
  refine lt_of_lt_of_le hs (measure_mono ?_)
  rintro z ⟨hz,hd,hp'⟩
  rw [Function.mem_support,moment,short,ite_eq_left hd,profile]
  exact (mul_pos (sq_pos_of_pos hz) hp').ne'

theorem Confined.shifted_control {u : Lp (V d) 2 (fieldMeasure Ω)}
    (hu : Confined U u) (hΩ : MeasurableSet Ω)
    (hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω)
    (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (he : Integrable (squareDensity ρ u) ((fieldMeasure Ω).prod (fieldMeasure Ω))) :
    Integrable (shifted (short (profile ρ) D) (zeroField U u)) (volume.prod volume) ∧
    (∫ p, shifted (short (profile ρ) D) (zeroField U u) p ∂volume.prod volume) ≤
      energy ρ u := by
  have hc : Collar Ω D (zeroField U u) := by
    intro x hx
    apply hd x
    exact not_not.mp (fun h => hx (indicator_of_notMem h _))
  have heq : pairDensity (profile ρ) (zeroField U u) =ᵐ[(fieldMeasure Ω).prod (fieldMeasure Ω)]
      squareDensity ρ u := by
    filter_upwards [endpoints hu.incident] with p ha
    simp only [pairDensity,squareDensity,ha.1,ha.2,profile,projection]
  obtain ⟨h1,h2⟩ := localized hΩ hc (k:=profile ρ) (fun z => hp _ (norm_nonneg _))
    (he.congr heq.symm)
  exact ⟨h1,h2.trans_eq (integral_congr_ae heq)⟩

theorem Confined.lower {u : Lp (V d) 2 (fieldMeasure Ω)}
    (hu : Confined U u) (hΩ : MeasurableSet Ω) (hU : MeasurableSet U) (hi : U ⊆ Ω)
    (hR : 0 ≤ R) (hr : ∀ x ∈ U, ∀ y ∈ U, ‖y-x‖ < R)
    (hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω)
    (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hm : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume)
    (he : Integrable (squareDensity ρ u) ((fieldMeasure Ω).prod (fieldMeasure Ω))) :
    innerMoment d ρ D * ‖u‖ ^ 2 ≤ (d:ℝ) * ((R+D)^2 * energy ρ u) := by
  obtain ⟨h1,h2⟩ := hu.shifted_control hΩ hd hp he
  have hs (x) (hx : zeroField U u x ≠ 0) : x ∈ U :=
    not_not.mp fun h => hx (indicator_of_notMem h _)
  have hn : Radial (short (profile (d:=d) ρ) D) := by
    intro x y h
    simp only [short,profile,h]
  have hk (z : V d) : 0 ≤ short (profile ρ) D z := by
    rw [short]
    split
    · exact hp _ (norm_nonneg _)
    exact le_rfl
  have hl (z : V d) (hx : short (profile ρ) D z ≠ 0) : ‖z‖ ≤ D := by
    by_contra! h
    exact hx (ite_eq_right (not_lt.mpr h.le))
  rw [← hu.mass hΩ hi]
  refine (shift_bound (EuclideanSpace.basisFun (Fin d) ℝ) hR (zeroField_mem hU hi u)
    (fun x y hx hy => hr x (hs x hx) y (hs y hy)) hn hk hl (innerMoment_integrable hm D) h1).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (Nat.cast_nonneg _)

#print axioms Confined.lower

end NonLocalLib.Application.P5
