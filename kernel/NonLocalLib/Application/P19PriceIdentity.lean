module
public import NonLocalLib.Kernel.FiniteSlicePrice
public import NonLocalLib.Application.P19MeanPrice
public import NonLocalLib.Application.P19PhysicalLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Reconstruction from finite slice cost on an arbitrary open body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
variable {x u₀ v₀ : SliceField U (Body d)}

/-- Finite lower integral alone supplies the measured family of
restrictions and one basis of pair directions with simultaneous data. -/
theorem finite_price_sbd [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w) (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (hfin : price hq U W a β w < ∞) :
    SBD k U w := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hwm : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M := .of_forall hm
  have hu : MemLp w 2 (volume.restrict U) :=
    MemLp.of_bound hw.aestronglyMeasurable M hwm
  have hi : IntegrableOn w U := hu.integrable (by norm_num)
  have hrm := (positive_moment_iff L.meas L.nonneg L.bound).mpr hin
  obtain ⟨hs,hupp⟩ := (longitudinal hq).finite_family hq (normalization_nonneg d) L.cap
    L.meas L.bound L.concave L.continuous L.initial L.start L.stop hU hb hw hu hM hm hfin
  have sep := separate_cost (direction_meas q) hfin hs hupp
  have hn : 0 < normalization d := inv_pos.mpr (by
    rw [omega_eq (finrank_euclideanSpace_fin ..)]
    exact omega_pos d)
  obtain ⟨B,hB⟩ := bond_basis (P := Controlled U w a β) q hn L.meas L.nonneg hrm sep
  apply (one_dimensional_restrictions hd hk hU hi B).1.mp
  intro i j _
  obtain ⟨hne,he⟩ := hB i j
  have hv := variation_from_cost (dir_unit hq _) hU hb.measure_lt_top hwm hM
    L.initial L.profile.cap he
  exact data_of_slab hU hi hne hv

/-- The energy of any such deformation is the section price with the
physical normalization, including when the energy is infinite. -/
theorem Deformation.fracture_eq_price [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w) (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (s : Deformation k U w) : fractureEnergy s (axes d) a β W = price hq U W a β w := by
  have hrm := (positive_moment_iff L.meas L.nonneg L.bound).mpr hin
  refine le_antisymm ?_ (s.price_le hd hk (axes d) hq L hrm)
  rcases lt_or_eq_of_le (le_top : price hq U W a β w ≤ ∞) with hfin|hfin
  · have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    have hu : MemLp w 2 (volume.restrict U) :=
      MemLp.of_bound hw.aestronglyMeasurable M (.of_forall hm)
    obtain ⟨hs,hupp⟩ := (longitudinal hq).finite_family hq (normalization_nonneg d) L.cap
      L.meas L.bound L.concave L.continuous L.initial L.start L.stop hU hb hw hu hM hm hfin
    exact elastic_surface (axes d) s hd hk hq L.meas L.nonneg L.bound L.initial.le
      L.profile.cap.le (hs.mono fun _ h => h.1) hupp
  exact le_top.trans_eq hfin.symm

#print axioms finite_price_sbd
#print axioms Deformation.fracture_eq_price

end NonLocalLib.Application.P19.IntegralGeometry
