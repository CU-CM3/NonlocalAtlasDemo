module
public import NonLocalLib.Application.P18DiskPairing
public import NonLocalLib.Kernel.ProbeTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Interior tests of the actual L² derivative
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

theorem physical_probe (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (he : 0 < ε)
    (hd : HasFDerivAt (physicalEnergy U S J f ε) (innerSL ℝ g) u)
    (hs : tsupport φ ⊆ U) (htest : ⇑v =ᵐ[volume.restrict U] φ) (q : Body 2) :
    ⟪g,v⟫ = ∫ y, forceAt (transverse 2) p ε (zeroOutside u) y * probe q radius ε φ y
      ∂(bondMeasure 2 1 J).prod (volume.restrict S) := by
  let k := sample he hj hJ
  have hg : ⟪g,v⟫ = ⟪reaction hU S H k u,v⟫ := by
    exact DFunLike.congr_fun (hd.unique (physical_derivative hU S H k u)) v
  rw [hg,reaction_pair]
  let : IsFiniteMeasure (bondMeasure 2 1 J) := weight_finite 2 zero_le_one (radial_bound k)
    fun r hr => (radial_data k r hr).2
  apply integral_congr_ae
  filter_upwards [chord_congr (transverse 2) (μ := bondMeasure 2 1 J) (test_zero v hU hs htest) S ε] with y hy
  change forceAt (transverse 2) p ε (zeroOutside u) y * chord (transverse 2) ε (zeroOutside v) y = _
  rw [hy,chord_probe ε φ q]

theorem interior_test (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (he : ∀ n, stored U J f (δ n) (z n) ≤ B)
    {g : ℕ → SliceField U ℝ}
    (hdiff : ∀ n, HasFDerivAt (physicalEnergy U (D n) J f (δ n)) (innerSL ℝ (g n)) (z n))
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    {ψ : SliceField U ℝ} (htest : ⇑ψ =ᵐ[volume.restrict U] φ)
    (hq : ‖q‖ = 1) :
    ∀ᶠ n in atTop, ⟪g n,ψ⟫ =
      tested U J p (δ n) (zeroOutside (z n)) (probe q radius (δ n) φ) := by
  let k := sample (hd 0) hj hJ
  let μ := bondMeasure 2 1 J
  let : IsFiniteMeasure μ := weight_finite 2 zero_le_one (radial_bound k)
    fun r hr => (radial_data k r hr).2
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have ha := ambient_bound H.toPotential hj (radial_data k) hU hb hd he
  obtain ⟨M,hT⟩ := smooth_family hq hU hφ hk hs (radius_ball 2 1 J)
    radius_meas (fun _ h => ⟨radius_pos _,h⟩) hd ht
  obtain ⟨r,hr,h⟩ := hT.localize 1 one_pos
  filter_upwards [h] with n hn
  rw [physical_probe H hj hJ hU (hd n) (hdiff n) hs htest q,
    density_pair hj (radial_bound k) (radial_data k)]
  · apply start_local (hD n)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with y hy
    intro hx
    have hz := (hy y.2 0 le_rfl hr.le).2 hx
    have hh : probe q radius (δ n) φ y = 0 := by simpa [step] using hz
    rw [hh,mul_zero]
  have hle : μ.prod (volume.restrict U) ≤ μ.prod volume :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hf := quadratic_force (transverse 2) H hd (fun n => zero_meas hU _) ha n
  exact ((hf.mem.mono_measure hle).integrable (by norm_num)).mul_bdd (c := M)
    (hT.meas n).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hT.bound n)

#print axioms physical_probe
#print axioms interior_test

end NonLocalLib.Application.P18.ScalarSections
