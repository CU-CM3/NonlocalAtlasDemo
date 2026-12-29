module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import NonLocalLib.Application.P4Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · Zero modes and an orthogonality condition

Subtracting a zero mode preserves energy. Choose one representative
orthogonal to translations and infinitesimal rotations on a patch.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## The full nullspace of the energy and its action -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

/-- The paper's actual nullspace, without first identifying the
members with any particular family of test fields. -/
def zeroModes (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) : Set (V → V) :=
  {z | EnergyClass s w κ η z ∧ elasticNorm s w κ η z = 0}

theorem project_sub (u v : V → V) (x y : V) :
    projected (u - v) x y = projected u x y - projected v x y := by
  simp only [projected, Pi.sub_apply]
  rw [sub_sub_sub_comm,inner_sub_left]

theorem zero_directions (H : Material s w κ η) (hs : s.Nonempty)
    (hz : v ∈ zeroModes s w κ η) :
    ∀ᵐ x ∂dom s, ∀ᵐ y ∂dom s, w x y = 0 ∨ projected v x y = 0 := by
  obtain ⟨F⟩ := factors H hs
  obtain ⟨hi,hl⟩ := lower_energy H F hz.1
  have he : energy s w κ η v = 0 := (Real.sqrt_eq_zero (energy_nonneg H hs hz.1)).mp hz.2
  have hj : longitudinal s w v = 0 := by
    apply le_antisymm _ (longitudinal_nonneg H v)
    exact nonpos_of_mul_nonpos_right (hl.trans_eq he) F.pos
  have ht := (integral_eq_zero_iff_of_nonneg (strain_nonneg H v) hi).mp hj
  filter_upwards [ht,hz.1.rows] with x hx hr
  have hrow := (integral_eq_zero_iff_of_nonneg
    (fun y => mul_nonneg (H.nn x y) (sq_nonneg _)) hr).mp hx
  filter_upwards [hrow] with y hy
  exact (mul_eq_zero.mp hy).imp_right (fun h => sq_eq_zero_iff.mp h)

theorem rigid_zero (H : Material s w κ η) (hs : s.Nonempty) (hv : MemLp v 2 (dom s))
    (hz : ∀ x y, ⟪v y - v x,y-x⟫ = 0) : v ∈ zeroModes s w κ η := by
  have hp : projected v = fun _ _ => 0 := by
    funext x y
    rw [projected,real_inner_smul_right,hz,mul_zero]
  refine ⟨(energy_iff H hs v).mpr hv,?_⟩
  simp [elasticNorm,energy,density,trace,strain,dilation,hp]

theorem energy_shift (H : Material s w κ η) (hs : s.Nonempty)
    (hz : v ∈ zeroModes s w κ η) (u : V → V) :
    energy s w κ η (u - v) = energy s w κ η u := by
  apply integral_congr_ae
  filter_upwards [zero_directions H hs hz] with x hx
  have hq : strain (dom s) w (projected (u - v)) x = strain (dom s) w (projected u) x := by
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    rcases hy with h|h
    · simp [h]
    simp [project_sub,h]
  have ht : dilation (dom s) w (projected (u - v)) dist x = dilation (dom s) w (projected u) dist x := by
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    rcases hy with h|h
    · simp [h]
    simp [project_sub,h]
  simp only [density,trace,hq,ht]

#print axioms project_sub
#print axioms zero_directions
#print axioms rigid_zero
#print axioms energy_shift

end

/-! ## Upper estimate and the local criterion on the quotient -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}
variable {a : V → ℝ} {r : ℝ} {W X : Set V}
variable {T : Set V} {A : (V → V) → Prop}

/-- L² norm of a class modulo the entire nullspace. -/
def quotientNorm (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) :=
  sInf {d | ∃ z ∈ zeroModes s w κ η, d = L2size s (u - z)}

theorem quotient_le (u : V → V) (hz : v ∈ zeroModes s w κ η) :
    quotientNorm s w κ η u ≤ L2size s (u-v) := by
  unfold quotientNorm
  refine csInf_le ?_ ⟨v,hz,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨z,_,rfl⟩
  exact Real.sqrt_nonneg _

/-- It suffices to choose one representative in the given family for
each class and to establish a uniform estimate on one open patch there. -/
theorem from_representatives (H : Material s w κ η) (hs : IsConnected s)
    (ho : IsOpen W) (hne : W.Nonempty) (h : Controlled s w A W)
    (hr : ∀ u, MemLp u 2 (dom s) → ∃ z ∈ zeroModes s w κ η, A (u-z)) :
    ∃ c > 0, ∀ u, EnergyClass s w κ η u →
      c * quotientNorm s w κ η u ≤ elasticNorm s w κ η u := by
  obtain ⟨D,hD,he⟩ := to_energy H hs.nonempty (global_control H hs.isPreconnected h ho hne)
  refine ⟨(Real.sqrt D)⁻¹,by positivity,fun u hu => ?_⟩
  have hi := energy_memLp H hs.nonempty hu
  obtain ⟨z,hz,ha⟩ := hr u hi
  have hk := (energy_iff H hs.nonempty (u-z)).mpr
    (hi.sub (energy_memLp H hs.nonempty hz.1))
  have hb := (he (u-z) ha hk).2
  rw [energy_shift H hs.nonempty hz] at hb
  exact (inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt D)).mpr
    ((quotient_le u hz).trans (root_bound hD hb))

#print axioms quotient_le
#print axioms from_representatives

end

/-! ## Infinitesimal rigid displacements on the whole body -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

abbrev Axis := Fin 3
abbrev Gen := Axis ⊕ (Axis × Axis)
abbrev Params := Gen → ℝ

def axis (i : Axis) : V := EuclideanSpace.single i 1

def rigidTest : Gen → V → V
  | .inl i => fun _ => axis i
  | .inr (i,j) => fun x => x j • axis i - x i • axis j

def rigidField (a : Params) (x : V) : V := ∑ i : Gen, a i • rigidTest i x

theorem axis_inner (i : Axis) (x : V) : ⟪axis i,x⟫ = x i := by
  simp [axis,EuclideanSpace.inner_single_left]

theorem inner_axis (i : Axis) (x : V) : ⟪x,axis i⟫ = x i := by
  rw [real_inner_comm,axis_inner]

theorem rigidTest_cont (i : Gen) : Continuous (rigidTest i) := by
  rcases i with i|⟨i,j⟩
  · exact continuous_const
  simp only [rigidTest]
  fun_prop

theorem test_neutral (g : Gen) (x y : V) : ⟪rigidTest g y - rigidTest g x,y-x⟫ = 0 := by
  rcases g with i|⟨i,j⟩
  · simp [rigidTest]
  simp only [rigidTest,inner_sub_left,real_inner_smul_left,axis_inner,PiLp.sub_apply]
  ring

theorem rigid_neutral (a : Params) (x y : V) : ⟪rigidField a y - rigidField a x,y-x⟫ = 0 := by
  rw [rigidField,rigidField,← Finset.sum_sub_distrib,sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [← smul_sub,real_inner_smul_left,test_neutral,mul_zero]

theorem rigid_cont (a : Params) : Continuous (rigidField a) :=
  continuous_finsetSum _ fun i _ => (rigidTest_cont i).const_smul (a i)

theorem continuous_sq (hb : Bornology.IsBounded s) (hu : Continuous u) : MemLp u 2 (dom s) := by
  apply (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
  exact ((hu.norm.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    subset_closure

theorem rigid_mem (hb : Bornology.IsBounded s) (a : Params) :
    MemLp (rigidField a) 2 (dom s) := continuous_sq hb (rigid_cont a)

theorem rigid_in_kernel (H : Material s w κ η) (hs : s.Nonempty) (a : Params) :
    rigidField a ∈ zeroModes s w κ η :=
  rigid_zero H hs (rigid_mem H.rows.bounded a) (rigid_neutral a)

theorem rigid_add (a b : Params) : rigidField (a+b) = rigidField a + rigidField b := by
  funext x
  simp [rigidField,add_smul,Finset.sum_add_distrib]

theorem rigid_smul (r : ℝ) (a : Params) : rigidField (r • a) = r • rigidField a := by
  funext x
  simp [rigidField,Finset.smul_sum,mul_smul]

theorem rigid_single (i : Gen) :
    rigidField (Pi.single i (1 : ℝ)) = rigidTest i := by
  funext x
  simp [rigidField,Pi.single_apply,ite_smul]

#print axioms axis_inner
#print axioms inner_axis
#print axioms rigidTest_cont
#print axioms test_neutral
#print axioms rigid_neutral
#print axioms rigid_cont
#print axioms continuous_sq
#print axioms rigid_mem
#print axioms rigid_in_kernel
#print axioms rigid_add
#print axioms rigid_smul
#print axioms rigid_single

end

/-! ## Removing a rigid field by projection on a small ball -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}
variable {a : V → ℝ} {r : ℝ} {W X : Set V}

abbrev Fields (W : Set V) := Lp V 2 (dom W)

def rigidMap (hb : Bornology.IsBounded W) : Params →ₗ[ℝ] Fields W where
  toFun a := (rigid_mem hb a).toLp (rigidField a)
  map_add' a b := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (rigid_add a b))
  map_smul' r a := by
    change _ = r • (rigid_mem hb a).toLp (rigidField a)
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (rigid_smul r a))

/-- Orthogonality on W, a choice of representative only. -/
def gauged (W : Set V) (u : V → V) : Prop := ∀ i, (∫ x in W, ⟪u x,rigidTest i x⟫) = 0

theorem rigid_pair (hb : Bornology.IsBounded W) (hu : MemLp u 2 (dom W)) (a : Params) :
    ⟪hu.toLp u,rigidMap hb a⟫ = ∫ x in W, ⟪u x,rigidField a x⟫ := by
  change ⟪hu.toLp u,(rigid_mem hb a).toLp (rigidField a)⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,(rigid_mem hb a).coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem choose_gauge (hb : Bornology.IsBounded W) (hu : MemLp u 2 (dom W)) :
    ∃ a : Params, gauged W (u - rigidField a) := by
  let K := (rigidMap hb).range
  have hf : FiniteDimensional ℝ K := Module.Finite.range _
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let x := hu.toLp u
  have hk : K.starProjection x ∈ K := (K.orthogonalProjectionOnto x).property
  obtain ⟨a,ha⟩ := hk
  refine ⟨a,fun i => ?_⟩
  let b : Params := Pi.single i 1
  have h : ⟪x - K.starProjection x,rigidMap hb b⟫ = 0 :=
    (K.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal x) _ ⟨b,rfl⟩
  rw [← ha] at h
  have h' := rigid_pair hb (hu.sub (rigid_mem hb a)) b
  rw [MemLp.toLp_sub hu (rigid_mem hb a),show rigidField b = rigidTest i from rigid_single i] at h'
  exact h'.symm.trans h

theorem gauge_available (H : Material s w κ η) (hs : s.Nonempty) (hw : W ⊆ s)
    (u : V → V) (hu : MemLp u 2 (dom s)) :
    ∃ z ∈ zeroModes s w κ η, gauged W (u-z) := by
  obtain ⟨a,ha⟩ := choose_gauge (H.rows.bounded.subset hw)
    (hu.mono_measure (Measure.restrict_mono_set _ hw))
  exact ⟨rigidField a,rigid_in_kernel H hs a,ha⟩

#print axioms rigid_pair
#print axioms choose_gauge
#print axioms gauge_available

end

end NonLocalLib.Application.P4.Body
