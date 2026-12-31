module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import NonLocalLib.Application.G6WeightedLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, assembling a weak gradient from almost all directions
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open scoped ContDiff
open NonLocalLib.Kernel.BondScale
variable {f d e v : E → ℝ} {z : E} {r : ℝ}

structure Test (D : Set E) (f : E → ℝ) : Prop where
  regular : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ D

def diff (f : E → ℝ) (z x : E) := fderiv ℝ f x z

/-- A distributional derivative. Only values on D enter, so jumps of
the chosen representative across the boundary are not differentiated. -/
structure DerivIn (D : Set E) (u : E → ℝ) (z : E) (d : E → ℝ) : Prop where
  mem : MemLp d 2 volume
  parts : ∀ f : E → ℝ, Test D f → (∫ x, f x * d x) = -(∫ x, diff f z x * u x)

structure Gradient (D : Set E) (u : E → ℝ) (g : E → E) : Prop where
  mem : MemLp g 2 volume
  deriv : ∀ z, DerivIn D u z (fun x => ⟪z,g x⟫)

theorem Test.mem (hf : Test D f) : MemLp f 2 volume :=
  hf.regular.continuous.memLp_of_hasCompactSupport hf.compact

theorem Test.direction (hf : Test D f) (z : E) : MemLp (diff f z) 2 volume := by
  have hm : Continuous (fderiv ℝ f) := hf.regular.continuous_fderiv (by simp)
  have hi : MemLp (fderiv ℝ f) 2 volume :=
    hm.memLp_of_hasCompactSupport (hf.compact.fderiv ℝ)
  exact (hi.norm.const_mul ‖z‖).mono' (hm.clm_apply continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [mul_comm]; exact (fderiv ℝ f x).le_opNorm z)

theorem test_eq (hd : IsOpen D) (h1 : MemLp d 2 volume) (h2 : MemLp e 2 volume)
    (he : ∀ f, Test D f → (∫ x, f x * d x) = ∫ x, f x * e x) :
    ∀ᵐ x ∂volume, x ∈ D → d x = e x := by
  have hi := ((h1.sub h2).locallyIntegrable (by norm_num)).locallyIntegrableOn D
  suffices ∀ᵐ x ∂volume, x ∈ D → (d-e) x = 0 by
    exact this.mono fun x hx hd' => sub_eq_zero.mp (hx hd')
  apply hd.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
  intro f hf hs ht
  have h : Test D f := ⟨hf,hs,ht⟩
  simp only [smul_eq_mul,Pi.sub_apply,mul_sub]
  rw [integral_sub (f:=fun x => f x * d x) (g:=fun x => f x * e x) (h.mem.integrable_mul h1) (h.mem.integrable_mul h2),he f h,sub_self]

theorem DerivIn.same (hd : IsOpen D) (h1 : DerivIn D u z d) (h2 : DerivIn D u z e) :
    ∀ᵐ x ∂volume, x ∈ D → d x = e x :=
  test_eq hd h1.mem h2.mem fun f hf => (h1.parts f hf).trans (h2.parts f hf).symm

theorem DerivIn.scale (h : DerivIn D u z d) (c : ℝ) :
    DerivIn D u (c • z) (fun x => c*d x) := by
  refine ⟨h.mem.const_mul c,fun f hf => ?_⟩
  simp only [diff,map_smul,smul_eq_mul,mul_left_comm (f _) c, mul_assoc c]
  rw [integral_const_mul,integral_const_mul,h.parts f hf,mul_neg]
  rfl

theorem DerivIn.subtract (hu : Square u) (h1 : DerivIn D u z d) (h2 : DerivIn D u k e) :
    DerivIn D u (z-k) (d-e) := by
  refine ⟨h1.mem.sub h2.mem,fun f hf => ?_⟩
  simp only [Pi.sub_apply,mul_sub,diff,map_sub,sub_mul]
  rw [integral_sub (f:=fun x => f x * d x) (g:=fun x => f x * e x) (hf.mem.integrable_mul h1.mem) (hf.mem.integrable_mul h2.mem),
    h1.parts f hf,h2.parts f hf]
  change _ = -(∫ x, diff f z x * u x - diff f k x * u x)
  rw [integral_sub (f:=fun x => diff f z x * u x) (g:=fun x => diff f k x * u x) ((hf.direction z).integrable_mul hu.memLp)
    ((hf.direction k).integrable_mul hu.memLp)]
  ring

#print axioms Test.mem
#print axioms Test.direction
#print axioms test_eq
#print axioms DerivIn.same
#print axioms DerivIn.scale
#print axioms DerivIn.subtract

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open scoped ContDiff
open NonLocalLib.Kernel.BondScale
variable {f d e v : E → ℝ} {z : E} {r : ℝ}

/-- Two good directions suffice for any prescribed direction after
rescaling. No exceptional set has to avoid the coordinate axes. -/
theorem all_directions (hu : Square u) (hr : 0 < r)
    (h : ∀ᵐ z ∂volume, ‖z‖ ≤ r → ∃ d, DerivIn D u z d)
    (z : E) : ∃ d, DerivIn D u z d := by
  let t := r/2 / (‖z‖+1)
  have ht : 0 < t := by unfold t; positivity
  have hs : ‖t • z‖ ≤ r/2 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  have hv := (measurePreserving_add_right volume (t • z)).quasiMeasurePreserving.ae h
  obtain ⟨x,hx,h1,h2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0:E) (half_pos hr)).ne' (ae_restrict_of_ae (h.and hv))
  have hx' : ‖x‖ < r/2 := by simpa using hx
  obtain ⟨d,hd⟩ := h1 (by linarith only [hr,hx'])
  obtain ⟨e,he⟩ := h2 ((norm_add_le _ _).trans (by linarith only [hx',hs]))
  have he' := (DerivIn.subtract hu he hd).scale t⁻¹
  rw [add_sub_cancel_left,inv_smul_smul₀ ht.ne'] at he'
  exact ⟨_,he'⟩

theorem assemble {ι : Type*} [Fintype ι] (hu : Square u)
    (A : OrthonormalBasis ι ℝ E) {d : ι → E → ℝ}
    (h : ∀ i, DerivIn D u (A i) (d i)) :
    Gradient D u (fun x => ∑ i, d i x • A i) := by
  have hm : MemLp (fun x => ∑ i, d i x • A i) 2 volume := by
    refine memLp_finsetSum _ (f:=fun i x => d i x • A i) fun i _ => ?_
    refine ((h i).mem.norm.mul_const ‖A i‖).mono'
      ((h i).mem.aestronglyMeasurable.smul aestronglyMeasurable_const) ?_
    exact Eventually.of_forall fun x => (norm_smul (d i x) (A i)).le
  refine ⟨hm,fun z => ⟨hm.const_inner (𝕜:=ℝ) z,fun f hf => ?_⟩⟩
  let c := fun i => ⟪A i,z⟫
  have hz : ∑ i, c i • A i = z := by
    simpa only [c,A.repr_apply_apply] using A.sum_repr z
  have h1 (x : E) : f x * ⟪z,∑ i, d i x • A i⟫ = ∑ i, c i * (f x * d i x) := by
    rw [inner_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right,real_inner_comm]
    unfold c
    ring
  have h2 (x : E) : diff f z x * u x = ∑ i, c i * (diff f (A i) x * u x) := by
    conv_lhs => rw [← hz,diff,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_assoc]
    rfl
  simp_rw [h1,h2]
  rw [integral_finsetSum _ (f:=fun i x => c i * (f x * d i x)) (fun i _ => (hf.mem.integrable_mul (h i).mem).const_mul _),
    integral_finsetSum _ (f:=fun i x => c i * (diff f (A i) x * u x)) (fun i _ =>
      ((hf.direction (A i)).integrable_mul hu.memLp).const_mul _),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_const_mul,(h i).parts f hf,mul_neg]

theorem gradient_from_ball (hu : Square u) (hr : 0 < r)
    (h : ∀ᵐ z ∂volume, ‖z‖ ≤ r → ∃ d, DerivIn D u z d) :
    ∃ g, Gradient D u g := by
  let A := stdOrthonormalBasis ℝ E
  choose d hd using fun i => all_directions hu hr h (A i)
  exact ⟨_,assemble hu A hd⟩

theorem Gradient.same (hd : IsOpen D) {g' : E → E}
    (hg : Gradient D u g) (hg' : Gradient D u g') : ∀ᵐ x ∂volume, x ∈ D → g x = g' x := by
  let A := stdOrthonormalBasis ℝ E
  have hs (i : Fin (finrank ℝ E)) := DerivIn.same hd (hg.deriv (A i)) (hg'.deriv (A i))
  filter_upwards [ae_all_iff.mpr hs] with x hx
  intro hx'
  apply A.repr.injective
  ext i
  rw [A.repr_apply_apply,A.repr_apply_apply]
  exact hx i hx'

#print axioms all_directions
#print axioms assemble
#print axioms gradient_from_ball
#print axioms Gradient.same

end NonLocalLib.Application.G6.Physical
