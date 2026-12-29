module
public import NonLocalLib.Application.P18DiskPairing
public import NonLocalLib.Kernel.QuadraticTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · A single bound in (4.41) for both test lengths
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

-- claim: P18-t4-4@1
/-- The supremum in (4.41) is finite for a fixed test. The constant
also works for any measurable positive multiple of the horizon used
for the test difference, including the bond length of (4.46). -/
theorem uniform_disk_test (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hT' : 0 < T) (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hS : ∀ n, MeasurableSet (D n))
    (hm : ∀ n, Evolution ρ T load (D n) J p (δ n) (X n) (V n) (A n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ n, ∀ t ∈ Icc 0 T, ∀ q : Body 2, ‖q‖ = 1 →
      ∀ L : Body 2 → ℝ, Measurable L → (∀ ξ, 0 < L ξ) →
      |tested U J p (δ n) (zeroOutside (X n t)) (probe q L (δ n) φ)| ≤ C := by
  let k := sample (hd 0) hj hJ
  let : IsFiniteMeasure (bondMeasure 2 1 J) := weight_finite 2 zero_le_one
    (radial_bound k) fun r hr => (radial_data k r hr).2
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hmo := fun n => (hm n).motion hT' hload hU (hS n) H hj hJ (hd n)
  obtain ⟨B,_,h⟩ := physical_control H hj hJ hU hb hv h₀ hρ hload hD hd hmo hi hi'
  obtain ⟨N,hN⟩ := (grad_compact hk).exists_bound_of_continuous (grad_cont hφ)
  let ν := (bondMeasure 2 1 J).prod (volume.restrict U)
  refine ⟨4*a*(2*B) + ν.real univ * N^2,?_⟩
  intro n t ht q hq L hL hl
  have ha := ambient_bound H.toPotential hj (radial_data k) hU hb hd (fun i => h i t ht)
  have hf := quadratic_force (transverse 2) H hd (fun i => zero_meas hU _) ha n
  have hg := quadratic_mono (ν' := ν) hf (Measure.prod_mono le_rfl Measure.restrict_le_self)
  obtain ⟨hi',hc⟩ := hg.test (probe_meas q hL (δ n) hφ.continuous)
    (.of_forall fun y => probe_bound hq hφ hN (hd n) (hl y.1) y.2)
  rw [density_pair hj (radial_bound k) (radial_data k) hi']
  exact hc

#print axioms uniform_disk_test

end NonLocalLib.Application.P18.ScalarSections
