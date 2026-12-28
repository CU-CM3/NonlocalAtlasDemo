module

public import NonLocalLib.Application.P5ProjectedRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# P5 · Bounded comparison below a singular angular weight

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Lemma 2.8. Truncate the weight from below in the sense of taking a
bounded minorant. For every fixed scale with positive mass, a finite
truncation retains at least half of that mass.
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

open BoundedAverage
variable {w : V d → ℝ} {B : ℝ}

structure Minorant (ρ : ℝ → ℝ) (D B : ℝ) (w : V d → ℝ) : Prop where
  bound : ∀ z, |w z| ≤ B
  nonneg : ∀ z, 0 ≤ w z
  smaller : ∀ z, w z ≤ D ^ 2 * ρ ‖z‖
  meas : Measurable w
  radial : Radial w
  integrable : Integrable w volume
  origin : w 0 = 0
  outside : ∀ z, D ≤ ‖z‖ → w z = 0
  mass : innerMoment d ρ D / 2 ≤ ∫ z, w z

theorem minorant_exists (hme : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hm : LocallyIntegrable (fun z : V d => ‖z‖ ^ 2 * ρ ‖z‖) volume)
    (hD : 0 < innerMoment d ρ D) :
    ∃ (B : ℝ) (w : V d → ℝ), Minorant ρ D B w := by
  let m := moment (short (profile (d:=d) ρ) D)
  have hi : Integrable m volume := innerMoment_integrable hm D
  have h0 (z : V d) : 0 ≤ m z := by
    apply mul_nonneg (sq_nonneg _)
    unfold short
    split
    · exact hp _ (norm_nonneg _)
    exact le_rfl
  have hm' : Measurable m :=
    (measurable_id.norm.pow_const 2).mul (Measurable.ite
      (measurableSet_lt measurable_id.norm measurable_const)
      (hme.comp measurable_id.norm) measurable_const)
  let v : ℕ → V d → ℝ := fun n z => min (m z) (n:ℝ)
  have hv (n : ℕ) : Measurable (v n) := hm'.min measurable_const
  have hpos (n : ℕ) (z : V d) : 0 ≤ v n z := le_min (h0 z) (Nat.cast_nonneg _)
  have hle (n : ℕ) (z : V d) : ‖v n z‖ ≤ m z := by
    rw [Real.norm_of_nonneg (hpos n z)]
    exact min_le_left _ _
  have ht : Tendsto (fun n => ∫ z, v n z) atTop (𝓝 (∫ z, m z)) := by
    apply tendsto_integral_of_dominated_convergence m
      (fun n => (hv n).aestronglyMeasurable) hi (fun n => ae_of_all _ (hle n))
    filter_upwards with z
    obtain ⟨N,hN⟩ := exists_nat_ge (m z)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (min_eq_left (hN.trans (Nat.cast_le.mpr hn))).symm
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (half_lt_self hD))).exists
  refine ⟨n,v n,?_,hpos n,?_,hv n,?_,hi.mono' (hv n).aestronglyMeasurable
    (ae_of_all _ (hle n)),?_,?_,le_of_lt hn⟩
  · intro z
    rw [abs_of_nonneg (hpos n z)]
    exact min_le_right _ _
  · intro z
    apply (min_le_left _ _).trans
    by_cases hz : ‖z‖ < D
    · simp only [m,moment,short,ite_eq_left hz,profile]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (hp _ (norm_nonneg _))
    simpa [m,moment,short,hz] using mul_nonneg (sq_nonneg D) (hp _ (norm_nonneg z))
  · intro x y h
    simp only [v,m,moment,short,profile,h]
  · simp [v,m,moment]
  intro z hz
  simp [v,m,moment,short,not_lt.mpr hz]

theorem Minorant.rows (hw : Minorant ρ D B w) : Rows (projector w) B :=
  projected_rows hw.meas ((abs_nonneg _).trans (hw.bound 0)) hw.bound

#print axioms minorant_exists

end NonLocalLib.Application.P5
