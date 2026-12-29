module
public import NonLocalLib.Application.P18WaveIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Uniform compactness and the approximate gradient for the disk motion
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
open NonLocalLib.Kernel.BondScale NonLocalLib.Application.P18Translations

theorem disk_compact (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hT' : 0 < T) (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hS : ∀ n, MeasurableSet (D n))
    (hm : ∀ n, Evolution ρ T load (D n) J p (δ n) (X n) (V n) (A n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (ht : Tendsto δ atTop (𝓝 0)) (hrm : 0 < radialMass 2 J)
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M) :
    ∃ (Y : ℝ → SliceField U ℝ) (l : ℕ → ℕ), StrictMono l ∧ ContinuousOn Y (Icc 0 T) ∧
      TendstoUniformlyOn (X ∘ l) Y atTop (Icc 0 T) := by
  have hmo := fun n => (hm n).motion hT' hload hU (hS n) H hj hJ (hd n)
  obtain ⟨B,hB,hb'⟩ := physical_total H hj hJ hU hb hv h₀ hρ hload hD hd hmo hi hi'
  refine compact_motion hρ hmo hb' ?_
  intro t h
  obtain ⟨M,hM,hm'⟩ := hbound t h
  refine spatial hU hb hM hm' hrm hj (fun r hr => (hJ r ⟨hr.1,hr.2.le⟩).1)
    H.toPotential hB.le hd ht ?_
  intro n
  rw [← stored_exact hb H.toPotential (fun _ h => hJ _ ⟨h.1,h.2.le⟩) (hd n)]
  refine ENNReal.ofReal_le_ofReal ((physical_compare H.toPotential hj hJ hU hb
    (hD n) (hd n) (X n t)).1.trans ?_)
  exact (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (hb' n t h)

theorem disk_structure (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hT' : 0 < T) (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hS : ∀ n, MeasurableSet (D n))
    (hm : ∀ n, Evolution ρ T load (D n) J p (δ n) (X n) (V n) (A n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (ht : Tendsto δ atTop (𝓝 0)) (hrm : 0 < radialMass 2 J)
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M)
    {l : ℕ → ℕ} (hl : StrictMono l) (hx : TendstoUniformlyOn (X ∘ l) Y atTop (Icc 0 T)) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, atTime U (Y t) a b J B := by
  let k := sample (hd 0) hj hJ
  have hmo := fun n => (hm n).motion hT' hload hU (hS n) H hj hJ (hd n)
  obtain ⟨B,hB,h⟩ := physical_total H hj hJ hU hb hv h₀ hρ hload hD hd hmo hi hi'
  have he (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      NonLocalLib.Kernel.Trajectory.total ρ (stored U J f (δ n)) (X n) (V n) t ≤ B :=
    (add_le_add_left (physical_compare H.toPotential hj hJ hU hb
      (hD n) (hd n) (X n t)).1 _).trans (h n t ht)
  have hq := (NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one 0
  have hs := limiting_costs hq (radial_bound k) hj (fun r hr => (radial_data k r hr).2)
    H.concave (law_continuous H) H.pos H.linear H.tail hU hb hd ht hρ he
    (fun n t _ => stored_exact hb H.toPotential (radial_data k) (hd n) (X n t))
    hbound hl hx
  refine ⟨Real.pi/2*B,?_⟩
  intro t ht'
  obtain ⟨M,hM,hw⟩ := fixed_time_bounds hbound hx t ht'
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi' : IntegrableOn (⇑(Y t)) U := (Lp.memLp _).integrable (by norm_num)
  obtain ⟨s,hf',hp⟩ := planar_budget hq hj (radial_data k) hrm H.pos H.cap hU hb hi' hM hw
    ENNReal.ofReal_lt_top (hs t ht').1 (hs t ht').2
  exact physical_bound s hf' hb H.pos H.cap hrm hB.le hp

#print axioms disk_compact
#print axioms disk_structure

end NonLocalLib.Application.P18.ScalarSections
