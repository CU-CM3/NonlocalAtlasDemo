module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import NonLocalLib.Application.P4BodyData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · The two terms of the peridynamic energy

Start with the matrix adjoints in (7b) and (8b). On L² fields each
entry of the weighted adjoint is integrable. Tracing recovers the
scalar form. Conversely the pair integral alone forces L² membership.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## From the tensor adjoints to the scalar traces in (18) -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

/-- Pointwise nonlocal adjoint from (7b) with α from (10). -/
def adjoint (u : V → V) (x y : V) : Tensor :=
  -Matrix.vecMulVec (u y - u x).ofLp ((dist x y)⁻¹ • (x-y)).ofLp

/-- The weight ω in (10), as distinct from the influence w. -/
def omega (s : Set V) (w : V → V → ℝ) (x y : V) : ℝ :=
  dist x y * w x y / moment (dom s) w x

/-- The integrated tensor of (8b), taken entrywise. -/
def meanTensor (s : Set V) (w : V → V → ℝ) (u : V → V) (x : V) : Tensor :=
  Matrix.of (fun i j => ∫ y in s, omega s w x y * adjoint u x y i j)

theorem adjoint_trace (u : V → V) (x y : V) :
    (adjoint u x y).trace = projected u x y := by
  rw [adjoint,Matrix.trace_neg,Matrix.trace_vecMulVec,projected,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial,← neg_sub x y,smul_neg,
    WithLp.ofLp_neg,neg_dotProduct,dotProduct_comm]

theorem weighted_entry (u : V → V) (x y : V) (i j : Fin 3) :
    omega s w x y * adjoint u x y i j =
    w x y * ((u y - u x) i * (y-x) j) / moment (dom s) w x := by
  by_cases h : x = y
  · simp [h,omega]
  have hd := dist_ne_zero.mpr h
  simp only [adjoint,Matrix.neg_apply,Matrix.vecMulVec_apply,WithLp.ofLp_smul,
    Pi.smul_apply,smul_eq_mul,omega,← neg_sub x y,PiLp.neg_apply]
  field_simp

theorem norm_L2 (hu : MemLp u 2 (dom s)) : L2size s u = ‖hu.toLp u‖ := by
  have hi : squared s u = ‖hu.toLp u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx,real_inner_self_eq_norm_sq]
  rw [L2size,hi,Real.sqrt_sq (norm_nonneg _)]

#print axioms adjoint_trace
#print axioms weighted_entry
#print axioms norm_L2

end

/-! ## Integrability and trace of the actual weighted adjoint -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

variable {r l M : ℝ}

/-- The weighted adjoint is a genuine matrix of Lebesgue integrals
at every point of the body. -/
theorem entry_integrable (H : Rows s w r l M) (hu : MemLp u 2 (dom s))
    {x : V} (hx : x ∈ s) (i j : Fin 3) :
    Integrable (fun y => omega s w x y * adjoint u x y i j) (dom s) := by
  have := H.finite
  have hd : MemLp (fun y => u y - u x) 2 (dom s) := hu.sub (memLp_const (u x))
  have hi : MemLp (fun y => (u y - u x) i) 2 (dom s) := hd.mono
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_aestronglyMeasurable
      hd.aestronglyMeasurable) (ae_of_all _ fun y => PiLp.norm_apply_le (u y - u x) i)
  have hj : Continuous (fun y : V => (y-x) j) := by fun_prop
  have hb : ∀ᵐ y ∂dom s, ‖(y-x) j‖ ≤ diam s := by
    filter_upwards [ae_restrict_mem (μ:=volume) H.opened.measurableSet] with y hy
    exact (PiLp.norm_apply_le (y-x) j).trans
      (by rw [← dist_eq_norm]; exact dist_le_diam_of_mem H.bounded hy hx)
  have hw := (H.square x hx).integrable_mul hi
  refine ((hw.mul_bdd hj.aestronglyMeasurable hb).div_const (moment (dom s) w x)).congr ?_
  filter_upwards with y
  simp only [Pi.mul_apply,weighted_entry,mul_assoc]

theorem tensor_trace (H : Rows s w r l M) (hu : MemLp u 2 (dom s))
    {x : V} (hx : x ∈ s) :
    (meanTensor s w u x).trace = trace s w u x := by
  simp only [Matrix.trace,Matrix.diag_apply,meanTensor,Matrix.of_apply]
  rw [← integral_finsetSum _ (fun i _ => entry_integrable H hu hx i i)]
  rw [trace,dilation,← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  rw [← Finset.mul_sum]
  change omega s w x y * (adjoint u x y).trace = _
  rw [adjoint_trace,omega]
  ring

#print axioms entry_integrable
#print axioms tensor_trace

end

/-! ## The double integral in the physical bilinear form -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

/-- The point-pair term in (18), evaluated at (u,u). -/
def elasticPair (w : V → V → ℝ) (η : V → ℝ) (u : V → V) (z : V × V) :=
  η z.1 * (w z.1 z.2 * (adjoint u z.1 z.2).trace ^ 2)

/-- The term containing the dilatation in (18). -/
def localTerm (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) (x : V) :=
  sigma s w κ η x * (meanTensor s w u x).trace ^ 2

/-- Finiteness of the actual integrals defining the energy space on p. 201. -/
structure PhysicalSpace (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) : Prop where
  meas : AEStronglyMeasurable u (dom s)
  pair : Integrable (elasticPair w η u) ((dom s).prod (dom s))
  localPart : Integrable (localTerm s w κ η u) (dom s)
  tensor : ∀ᵐ x ∂dom s, ∀ i j : Fin 3,
    Integrable (fun y => omega s w x y * adjoint u x y i j) (dom s)

/-- The square root of B(u,u), with its two separate integrals. -/
def norm18 (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) :=
  Real.sqrt ((∫ z, elasticPair w η u z ∂(dom s).prod (dom s)) +
    ∫ x in s, localTerm s w κ η u x)

theorem unweighted_jump (H : Coefficients s w κ η) (hu : MemLp u 2 (dom s)) :
    Integrable (fun z : V × V => w z.1 z.2 * projected u z.1 z.2 ^ 2)
      ((dom s).prod (dom s)) := by
  refine (jump_integrable H.extend hu).congr ?_
  filter_upwards [cut_ae (w:=w) H.rows.opened.measurableSet] with z he
  exact congrArg (· * projected u z.1 z.2 ^ 2) he

theorem pair_integrable (H : Coefficients s w κ η) (hu : MemLp u 2 (dom s)) :
    Integrable (elasticPair w η u) ((dom s).prod (dom s)) := by
  have hm := ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet
  have hb : ∀ᵐ z ∂(dom s).prod (dom s), ‖η z.1‖ ≤ H.a₁ := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=dom s)).ae hm] with z hz
    have h := H.shear _ hz
    rw [Real.norm_eq_abs,abs_of_nonneg (H.ap.le.trans h.1)]
    exact h.2
  unfold elasticPair
  simpa only [adjoint_trace] using
    (unweighted_jump H hu).bdd_mul H.ea.comp_fst hb

theorem jump_of_pair (H : Coefficients s w κ η)
    (hp : Integrable (elasticPair w η u) ((dom s).prod (dom s))) :
    Integrable (fun z : V × V => cut s w z.1 z.2 * projected u z.1 z.2 ^ 2)
      ((dom s).prod (dom s)) := by
  have hm := ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet
  have hb : ∀ᵐ z ∂(dom s).prod (dom s), ‖(η z.1)⁻¹‖ ≤ H.a₀⁻¹ := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=dom s)).ae hm] with z hz
    have h := H.shear _ hz
    rw [norm_inv,Real.norm_eq_abs,abs_of_nonneg (H.ap.le.trans h.1)]
    simpa only [one_div] using one_div_le_one_div_of_le H.ap h.1
  refine (hp.bdd_mul (H.ea.comp_fst.aemeasurable.inv.aestronglyMeasurable) hb).congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=dom s)).ae hm,
    cut_ae (w:=w) H.rows.opened.measurableSet] with z hz he
  have hy := (H.ap.trans_le (H.shear z.1 hz).1).ne'
  change cut s w z.1 z.2 = w z.1 z.2 at he
  simp only [elasticPair,adjoint_trace,he,Pi.inv_apply,inv_mul_cancel_left₀ hy]

#print axioms unweighted_jump
#print axioms pair_integrable
#print axioms jump_of_pair

end

/-! ## Agreement with the two integrals in (18) -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

/-- Even the finiteness of the pair term suffices for L² membership.
In particular there is no integrability assumption on u beyond the
measurability required to work with the displacement. -/
theorem pair_memLp (H : Coefficients s w κ η) (hs : s.Nonempty)
    (hm : AEStronglyMeasurable u (dom s))
    (hp : Integrable (elasticPair w η u) ((dom s).prod (dom s))) :
    MemLp u 2 (dom s) := by
  have := H.rows.finite
  obtain ⟨F⟩ := factors H.extend hs
  have hi := jump_of_pair H hp
  have hr : FiniteRows s (cut s w) u :=
    (integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1
  have he := F.estimates hm hr
  have hj : Integrable (strain (dom s) (cut s w) (projected u)) (dom s) :=
    hi.integral_prod_left
  refine energy_memLp H.extend hs ⟨hm,hr,?_⟩
  refine (hj.const_mul F.U).mono_nonneg (density_meas H.extend hm) ?_
    (he.mono fun _ h => h.2)
  exact he.mono fun x hx => (mul_nonneg F.pos.le (strain_nonneg H.extend u x)).trans hx.1

def pairRow (s : Set V) (w : V → V → ℝ) (η : V → ℝ) (u : V → V) (x : V) :=
  ∫ y in s, elasticPair w η u (x,y)

theorem density_eq (H : Coefficients s w κ η) (hu : MemLp u 2 (dom s)) :
    density s w κ η u =ᵐ[dom s] pairRow s w η u + localTerm s w κ η u := by
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
  simp only [density,Pi.add_apply,pairRow,elasticPair,localTerm,tensor_trace H.rows hu hx,
    adjoint_trace,integral_const_mul,strain]

theorem class_of_L2 (H : Coefficients s w κ η) (hs : s.Nonempty)
    (hu : MemLp u 2 (dom s)) : EnergyClass s w κ η u := by
  rw [← cut_class H.rows.opened.measurableSet]
  exact (energy_iff H.extend hs u).mpr hu

theorem physical_iff (H : Coefficients s w κ η) (hs : s.Nonempty) (u : V → V) :
    PhysicalSpace s w κ η u ↔ MemLp u 2 (dom s) := by
  refine ⟨fun h => pair_memLp H hs h.meas h.pair,fun hu => ?_⟩
  have := H.rows.finite
  have hp := pair_integrable H hu
  refine ⟨hu.aestronglyMeasurable,hp,?_,?_⟩
  · have hq : Integrable (pairRow s w η u) (dom s) := hp.integral_prod_left
    refine ((class_of_L2 H hs hu).finite.sub hq).congr ?_
    filter_upwards [density_eq H hu] with x hx
    rw [Pi.sub_apply,hx,Pi.add_apply,add_sub_cancel_left]
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
  exact entry_integrable H.rows hu hx

theorem norm18_eq (H : Coefficients s w κ η) (hs : s.Nonempty)
    (hu : MemLp u 2 (dom s)) : norm18 s w κ η u = elasticNorm s w κ η u := by
  have := H.rows.finite
  have hp := (physical_iff H hs u).mpr hu
  have hq : Integrable (pairRow s w η u) (dom s) := hp.pair.integral_prod_left
  unfold elasticNorm energy norm18
  rw [integral_prod _ hp.pair,integral_congr_ae (density_eq H hu)]
  simp only [Pi.add_apply]
  rw [integral_add hq hp.localPart]
  rfl

#print axioms pair_memLp
#print axioms density_eq
#print axioms class_of_L2
#print axioms physical_iff
#print axioms norm18_eq

end

end NonLocalLib.Application.P4.Body
