module
public import NonLocalLib.Application.P18PhysicalBounds
public import NonLocalLib.Application.P18AntiplaneLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · A single energy bound for the two endpoint conventions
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

theorem law_continuous (H : Law f p a b) : ContinuousOn f (Ici 0) :=
  fun _ h => (H.derivative _ h).continuousWithinAt

theorem physical_initial (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (u₀ : SliceField U ℝ) (h₀ : PlanarData U (zeroOutside u₀) a b J) :
    ∃ B : ℝ, ∀ ε > (0:ℝ), ∀ S : Set (Body 2), U ⊆ S →
      physicalEnergy U S J f ε u₀ ≤ B := by
  let k := sample (ε := 1) one_pos hj hJ
  suffices h : ∃ B : ℝ, ∀ ε > (0:ℝ), stored U J f ε u₀ ≤ B by
    obtain ⟨B,hB⟩ := h
    refine ⟨2*B,fun ε he S hs =>
      (physical_compare H.toPotential hj hJ hU hb hs he u₀).2.trans
        (mul_le_mul_of_nonneg_left (hB ε he) (by norm_num))⟩
  rcases lt_or_ge 0 (radialMass 2 J) with hpos|hz
  · have hq := (NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one 0
    obtain ⟨s,_,hc⟩ := planar_data hU hb h₀
    exact planar_initial_bound s hq (radial_bound k) hj (radial_data k) hpos
      H.concave (law_continuous H) H.pos H.linear H.tail hv hb hc
  refine ⟨0,fun ε _ => ?_⟩
  rw [stored,zero_potential hj (radial_data k) hz H.origin]
  simp

theorem physical_total (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hm : ∀ n, Motion ρ T load (physicalEnergy U (D n) J f (δ n))
      (X n) (V n) (A n) (R n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, ∀ t ∈ Icc 0 T, NonLocalLib.Kernel.Trajectory.total ρ
      (physicalEnergy U (D n) J f (δ n)) (X n) (V n) t ≤ B := by
  obtain ⟨M,hM⟩ := physical_initial H hj hJ hU hb hv u₀ h₀
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hload
  let C := M + ρ/2 * ‖v₀‖^2
  refine ⟨(Real.sqrt (1+2*C) + L / Real.sqrt ρ * T)^2/2 + 1,by positivity,?_⟩
  intro n t ht
  have ha : NonLocalLib.Kernel.Trajectory.total ρ (physicalEnergy U (D n) J f (δ n))
      (X n) (V n) 0 ≤ C := by
    rw [NonLocalLib.Kernel.Trajectory.total,hi n,hi' n]
    exact add_le_add (hM _ (hd n) _ (hD n)) le_rfl
  exact ((hm n).energy_bound hρ hL ha ht).trans (le_add_of_nonneg_right zero_le_one)

theorem physical_control (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hm : ∀ n, Motion ρ T load (physicalEnergy U (D n) J f (δ n))
      (X n) (V n) (A n) (R n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, ∀ t ∈ Icc 0 T, stored U J f (δ n) (X n t) ≤ B := by
  obtain ⟨B,hB,h⟩ := physical_total H hj hJ hU hb hv h₀ hρ hload hD hd hm hi hi'
  refine ⟨B,hB,fun n t ht => ?_⟩
  refine (physical_compare H.toPotential hj hJ hU hb (hD n) (hd n) (X n t)).1.trans ?_
  exact (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (h n t ht)

#print axioms physical_total
#print axioms law_continuous
#print axioms physical_initial
#print axioms physical_control

end NonLocalLib.Application.P18.ScalarSections
