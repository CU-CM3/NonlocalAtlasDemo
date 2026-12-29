module
public import NonLocalLib.Application.I6PhysicalEnergy
public import NonLocalLib.Kernel.PrimitiveTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · weighted fields, prescribed top trace and reconstruction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Cylinder
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

variable {t r : ℝ}

/-- The energy weight is incorporated in both components before passing to L².
The first component takes values in the base Dirichlet space. -/
def weighted (s : ℝ) (u : ℝ → F) (v : ℝ → H) (y : ℝ) : Pair F H :=
  factor s y • WithLp.toLp 2 (u y,v y)

theorem unweight (S : Scale s Y) {u : ℝ → F} {v : ℝ → H} {z : Space F H Y}
    (he : ⇑z =ᵐ[measure Y] weighted s u v) :
    ∀ᵐ y ∂measure Y, slice s z y = u y ∧ velocity s z y = v y := by
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with y h hy
  rw [slice,velocity,h,weighted]
  change reciprocal s y • factor s y • u y = u y ∧ reciprocal s y • factor s y • v y = v y
  rw [smul_smul,smul_smul,cancellation S.order hy.1,one_smul,one_smul]
  exact ⟨rfl,rfl⟩

theorem reweight (S : Scale s Y) (z : Space F H Y) :
    ⇑z =ᵐ[measure Y] weighted s (slice s z) (velocity s z) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hc : factor s y * reciprocal s y = 1 := (mul_comm _ _).trans (cancellation S.order hy.1)
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (z y).fst = factor s y • reciprocal s y • (z y).fst
    rw [smul_smul,hc,one_smul]
  · change (z y).snd = factor s y • reciprocal s y • (z y).snd
    rw [smul_smul,hc,one_smul]

/-- The trace is characterized by a path in the pivot space. A representative
has an absolutely continuous vertical path, zero top and the stated derivative. -/
def Physical (B : Base H F) (Y : ℝ) (u : ℝ → F) (v : ℝ → H) (x : H) : Prop :=
  ∃ f : ℝ → H, AbsolutelyContinuousOnInterval f 0 Y ∧ f Y = 0 ∧ f 0 = x ∧
    ∀ᵐ y ∂measure Y, B.inc (u y) = f y ∧ HasDerivAt f (v y) y

variable [CompleteSpace H] [CompleteSpace F]

theorem weighted_iff (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    {u : ℝ → F} {v : ℝ → H} {z : Space F H Y} {x : H}
    (he : ⇑z =ᵐ[measure Y] weighted s u v) :
    (z ∈ energy B S ∧ bottom S z = x) ↔ Physical B Y u v x := by
  rw [energy_iff B S hinj]
  have h := unweight S he
  constructor
  · rintro ⟨hc,hb⟩
    refine ⟨path z s,path_ac S z,path_top _ _,(path_bottom S z).trans hb,?_⟩
    filter_upwards [hc,h,path_velocity S z] with y hh hf hd
    rw [← hf.1,← hf.2]
    exact ⟨hh,hd⟩
  rintro ⟨f,hac,ht,hb,hd⟩
  have hf : EqOn f (path z s) (Icc 0 Y) := by
    apply NonLocalLib.Kernel.Primitive.anchored S.height.le hac (velocity_int S z) ht
    filter_upwards [hd,h] with y hy hv
    rw [hv.2]
    exact hy.2
  refine ⟨?_,(path_bottom S z).symm.trans ((hf (left_mem_Icc.mpr S.height.le)).symm.trans hb)⟩
  filter_upwards [hd,h,ae_restrict_mem measurableSet_Ioc] with y hy hv hm
  rw [hv.1,hy.1,hf (Ioc_subset_Icc_self hm)]

-- claim: I6-t5-3@1
/-- In (4.3), (5.6) the weighted product of a horizontal Dirichlet section
and its vertical velocity parametrizes the entire completed slab. The
trace is its actual value at zero. The horizontal form is an input. -/
theorem physical_iff (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (u : ℝ → F) (v : ℝ → H) (x : H) :
    (MemLp (weighted s u v) 2 (measure Y) ∧ Physical B Y u v x) ↔
    ∃ z : energy B S, ⇑(z : Space F H Y) =ᵐ[measure Y] weighted s u v ∧
      (cylinder B S hinj).J z = x := by
  constructor
  · rintro ⟨hm,hp⟩
    have hz := ((weighted_iff B S hinj hm.coeFn_toLp).mpr hp)
    exact ⟨⟨_,hz.1⟩,hm.coeFn_toLp,hz.2⟩
  rintro ⟨z,hz,hx⟩
  exact ⟨(Lp.memLp (z : Space F H Y)).ae_eq hz,
    (weighted_iff B S hinj hz).mp ⟨z.property,hx⟩⟩

#print axioms unweight
#print axioms reweight
#print axioms weighted_iff
#print axioms physical_iff

end NonLocalLib.Application.I6.Graded.Cylinder
