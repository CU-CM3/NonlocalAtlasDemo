module

public import NonLocalLib.Application.G5CloudBound
public import NonLocalLib.Application.G5WeightDual
public import NonLocalLib.Application.G6DirectionalSlices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, identifying the weighted total variation

Write divergence in an orthonormal frame. The weighted variation is an extended-real supremum and can be recovered from any controlling measure.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

variable {F : E → E} {w : E → ℝ}

/-- Sum of directional derivatives of the matching components. -/
def divergence (F : E → E) (x : E) :=
  let A := stdOrthonormalBasis ℝ E
  ∑ i, diff (fun y => ⟪F y,A i⟫) (A i) x

def pairing (F : E → E) (u : E → ℝ) := ∫ x, divergence F x * u x

/-- Extended-real supremum. Clipping negative pairings to zero leaves
the value unchanged since the zero field is admissible when w ≥ 0. -/
def variation (D : Set E) (w u : E → ℝ) : ℝ≥0∞ :=
  ⨆ F : E → E, ⨆ _ : Admissible D w F, ENNReal.ofReal (pairing F u)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem component_test (ht : Admissible D w F) (z : E) :
    Test D (fun y => ⟪F y,z⟫) := by
  have hs : tsupport (fun y => ⟪F y,z⟫) ⊆ tsupport F := by
    apply closure_mono
    intro x hx he
    exact hx (by simp [he])
  exact ⟨ht.regular.inner ℝ contDiff_const,
    ht.compact.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans ht.inside⟩

theorem pairing_over_domain (ht : Admissible D w F) (u : E → ℝ) :
    pairing F u = ∫ x in D, divergence F x * u x := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  suffices divergence F x = 0 by rw [this,zero_mul]
  let A := stdOrthonormalBasis ℝ E
  refine Finset.sum_eq_zero fun i _ => ?_
  have hs := component_test ht (A i)
  have ht' := mt (@hs.inside x) hx
  have he := fderiv_of_notMem_tsupport ℝ ht'
  change fderiv ℝ (fun y => ⟪F y,A i⟫) x (A i) = 0
  rw [he]
  rfl

theorem pairing_formula (ht : Admissible D w F) (hu : SummableField u)
    (hv : BVData D u ν g) : pairing F u = ∫ x, ⟪F x,g x⟫ ∂ν := by
  let A := stdOrthonormalBasis ℝ E
  let f := fun i y => ⟪F y,A i⟫
  have hf (i) : Test D (f i) := component_test ht _
  have h1 (x) : divergence F x * u x = ∑ i, diff (f i) (A i) x * u x :=
    Finset.sum_mul _ _ _
  have h2 (x) : ⟪F x,g x⟫ = ∑ i, f i x * ⟪A i,g x⟫ :=
    (A.sum_inner_mul_inner _ _).symm
  unfold pairing
  simp_rw [h1,h2]
  rw [integral_finsetSum _ (f:=fun i x => diff (f i) (A i) x * u x)
      (fun i _ => action_int (hf i) hu _),
    integral_finsetSum _ (f:=fun i x => f i x * ⟪A i,g x⟫)
      (fun i _ => smooth_mul (hf i) (hv.mem.const_inner _))]
  exact Finset.sum_congr rfl fun i _ => hv.parts (A i) (f i) (hf i)

theorem rank_one (ht : Test D φ) (z : E) :
    pairing (fun x => φ x • z) u = action u z φ := by
  let A := stdOrthonormalBasis ℝ E
  have he : ∑ i, ⟪z,A i⟫ • A i = z := by
    simpa only [A.repr_apply_apply,real_inner_comm z] using A.sum_repr z
  have hd (x) : divergence (fun y => φ y • z) x = diff φ z x := by
    conv_rhs => rw [diff,← he,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq : (fun y => ⟪φ y • z,A i⟫) = ⟪z,A i⟫ • φ := by
      ext y
      rw [real_inner_smul_left,Pi.smul_apply,smul_eq_mul,mul_comm]
    change diff (fun y => ⟪φ y • z,A i⟫) (A i) x = _
    rw [hq,diff,fderiv_const_smul (ht.regular.differentiable (by simp) x),map_smul]
    rfl
  simp only [pairing,action,hd]

theorem pairing_le (ht : Admissible D w F) (hf : variation D w u ≠ ⊤) :
    pairing F u ≤ (variation D w u).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hf).mp
    (le_iSup_of_le F (le_iSup_of_le ht le_rfl))

#print axioms component_test
#print axioms pairing_over_domain
#print axioms pairing_formula
#print axioms rank_one
#print axioms pairing_le

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

def sqWeight (D : Set E) (ρ : E → ℝ) (x : E) := (D.indicator ρ x)^2

def mass (D : Set E) (ρ : E → ℝ) (ν : Measure E) (g : E → E) :=
  ∫ x, sqWeight D ρ x * ‖g x‖ ∂ν

def directionMass (D : Set E) (ρ : E → ℝ) (ν : Measure E) (g : E → E) (z : E) :=
  ∫ x, sqWeight D ρ x * |⟪z,g x⟫| ∂ν

omit [IsProbabilityMeasure μ] in
theorem weight_props (h : Region D μ ρ a b) :
    ContinuousOn (sqWeight D ρ) D ∧ (∀ x ∈ D, a^2 ≤ sqWeight D ρ x) ∧
      (∀ x, sqWeight D ρ x ≤ b^2) := by
  refine ⟨(h.continuous.pow 2).congr (fun x hx => by simp [sqWeight,hx]),?_,?_⟩
  · intro x hx
    rw [sqWeight,indicator_of_mem hx]
    exact pow_le_pow_left₀ h.lower.le (h.limits x hx).1 _
  · exact fun x => pow_le_pow_left₀ (h.density_nn x) (h.upper x) _

omit [IsProbabilityMeasure μ] in
theorem weight_integrable (h : Region D μ ρ a b) (hf : Integrable f ν) :
    Integrable (fun x => sqWeight D ρ x * f x) ν := by
  apply hf.bdd_mul (c:=b^2) (h.cut.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (weight_props h).2.2 x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rank_test {w : E → ℝ} (ht : Test D φ) (hb : ∀ x, |φ x| ≤ 1)
    (hl : ∀ x ∈ D, a ≤ w x) (ha : 0 < a) (z : E) (hc : |c| ≤ a/(‖z‖+1)) :
    Admissible D w (fun x => (c • φ) x • z) := by
  have hs := scale_test ht c
  have hi : tsupport (fun x => (c • φ) x • z) ⊆ tsupport (c • φ) := by
    apply closure_mono
    intro x hx he
    exact hx (by simp only [he,zero_smul])
  refine ⟨hs.regular.smul contDiff_const,
    hs.compact.of_isClosed_subset (isClosed_tsupport _) hi,hi.trans hs.inside,fun x hx => ?_⟩
  rw [norm_smul,Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,abs_mul]
  calc
    _ ≤ (a/(‖z‖+1)) * 1 * (‖z‖+1) := by gcongr; exact hb _; linarith
    _ = a := by rw [mul_one,div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := hl x hx

omit [IsProbabilityMeasure μ] in
theorem bv_of_finite (h : Region D μ ρ a b) (hu : SummableField u)
    (hf : variation D (sqWeight D ρ) u ≠ ⊤) : ∃ ν g, BVData D u ν g := by
  refine bv_from_tests h.domain.measurableSet hu fun z => ?_
  let c := a^2/(‖z‖+1)
  have hp := h.lower
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(variation D (sqWeight D ρ) u).toReal / c,fun φ ht hb => ?_⟩
  have hh (d : ℝ) (hd : |d| ≤ c) := pairing_le
    (rank_test ht hb (weight_props h).2.1 (sq_pos_of_pos hp) z hd) hf
  have hpos := hh c (abs_of_pos hc).le
  have hneg := hh (-c) (by rw [abs_neg,abs_of_pos hc])
  rw [rank_one (scale_test ht _),action_scale ht] at hpos hneg
  rw [le_div_iff₀ hc,mul_comm,← abs_of_pos hc,← abs_mul]
  exact abs_le.mpr ⟨by linarith only [hneg],hpos⟩

omit [IsProbabilityMeasure μ] in
theorem variation_formula (h : Region D μ ρ a b) (hu : SummableField u)
    (hv : BVData D u ν g) :
    variation D (sqWeight D ρ) u = ENNReal.ofReal (mass D ρ ν g) := by
  have hs : ∀ᵐ x ∂ν, x ∈ D := ae_iff.mpr hv.inside
  have := hv.finite
  obtain ⟨hc,hl,hb⟩ := weight_props h
  have hup : variation D (sqWeight D ρ) u ≤ ENNReal.ofReal (mass D ρ ν g) := by
    refine iSup_le fun F => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_
    rw [pairing_formula ht hu hv]
    have hbound (x) (hx : x ∈ D) : ‖⟪F x,g x⟫‖ ≤ sqWeight D ρ x * ‖g x‖ :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (ht.bound x hx) (norm_nonneg _))
    have hi := weight_integrable h hv.mem.norm
    refine integral_mono_ae (hi.mono'
      (ht.regular.continuous.aestronglyMeasurable.inner hv.mem.aestronglyMeasurable)
      (hs.mono hbound)) hi ?_
    exact hs.mono fun x hx => (le_abs_self _).trans (hbound x hx)
  have hf := (hup.trans_lt ENNReal.ofReal_lt_top).ne
  refine le_antisymm hup ((ENNReal.ofReal_le_iff_le_toReal hf).mpr ?_)
  apply weight_dual hv.mem h.domain h.bounded hs hc (sq_pos_of_pos h.lower)
    hl (fun x _ => hb x)
  intro F ht
  rw [← pairing_formula ht hu hv]
  exact pairing_le ht hf

#print axioms weight_props
#print axioms weight_integrable
#print axioms rank_test
#print axioms bv_of_finite
#print axioms variation_formula

end NonLocalLib.Application.G5.Variation
