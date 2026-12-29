module
public import NonLocalLib.Kernel.SliceField
public import NonLocalLib.Kernel.SliceLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport across a volume-null change to the body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

/-- Transport along equality of measures, retaining the L² representative. -/
def transportField {μ ν : Measure (Body d)} (he : μ = ν) (x : Lp V 2 μ) : Lp V 2 ν :=
  he ▸ x

omit [MeasurableSpace V] in
theorem transport_rep {μ ν : Measure (Body d)} (he : μ = ν) (x : Lp V 2 μ) :
    ⇑(transportField he x) = ⇑x := by
  subst ν
  rfl

omit [MeasurableSpace V] in
theorem transport_lim {μ ν : Measure (Body d)} (he : μ = ν)
    {x : Lp V 2 μ} {u : ℕ → Lp V 2 μ} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => transportField he (u n)) atTop (𝓝 (transportField he x)) := by
  subst ν
  exact hu

omit [MeasurableSpace V] in
theorem transport_support (h : U =ᵐ[volume] O) (x : SliceField U V) :
    zeroOutside x =ᵐ[volume] zeroOutside (transportField (Measure.restrict_congr_set h) x) := by
  unfold zeroOutside
  rw [transport_rep]
  filter_upwards [h] with t ht
  by_cases hx : t ∈ U
  · have ho : t ∈ O := ht.mp hx
    rw [indicator_of_mem hx,indicator_of_mem ho]
  have ho : t ∉ O := mt ht.mpr hx
  rw [indicator_of_notMem hx,indicator_of_notMem ho]

variable [BorelSpace V] [SecondCountableTopology V]
omit [SecondCountableTopology V] in
theorem Projection.null_change (hU : IsOpen U) (hO : IsOpen O)
    (h : U =ᵐ[volume] O) (x : SliceField U V) (hj : Measurable J)
    (hf : Measurable (extend f)) (he : 0 < ε) (C : ℝ) :
    P.potential U C J f ε (zeroOutside x) =
      P.potential O C J f ε (zeroOutside (transportField (Measure.restrict_congr_set h) x)) := by
  rw [P.potential_congr (zero_meas hU x) (zero_meas hO _) (transport_support h x) hj hf he]
  generalize zeroOutside (transportField (Measure.restrict_congr_set h) x) = v
  unfold potential
  rw [Measure.restrict_congr_set h]

#print axioms transport_rep
#print axioms transport_lim
#print axioms transport_support
#print axioms Projection.null_change

end NonLocalLib.Kernel.SliceLimit
