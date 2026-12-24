module

public import NonLocalLib.Application.N3EnergyAbsolute
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Criteria for absolute interior integrability

Translation invariance gives the required two-variable
bounds from a single full-line integral. Integrable profiles
work for L¹ fields. A finite first moment suffices when the
field is Lipschitz, even if the kernel itself has infinite mass.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {k : ℝ → ℝ≥0} {v z g : ℝ → ℝ} {δ : ℝ}

theorem translated_product (m : Measurable g) (i : Integrable g) (j : Integrable v μ) :
    Integrable (fun t : ℝ × ℝ => g (t.2-t.1) * v t.1) (Measure.prod μ μ) := by
  let F := fun t : ℝ × ℝ => g (t.2-t.1) * v t.1
  have a : AEStronglyMeasurable F (Measure.prod μ volume) :=
    (m.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable.mul
      (j.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have b : Integrable F (Measure.prod μ volume) := by
    rw [← (measurePreserving_prod_add_swap volume μ).integrable_comp a]
    simpa only [comp_def,F,add_sub_cancel_left] using i.mul_prod j
  exact b.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

def MassFinite (k : ℝ → ℝ≥0) : Prop := Integrable (fun s : ℝ => (k |s| : ℝ))

theorem absolute_of_mass (p : Radial k δ) (m : MassFinite k) (i : Integrable v μ) :
    Absolute k v := by
  have hk := p.measurable
  have h := translated_product (g := fun s : ℝ => (k |s| : ℝ)) (by fun_prop) m i
  have j : Integrable (fun t : ℝ × ℝ => (k |t.1-t.2| : ℝ) * v t.2) (Measure.prod μ μ) := h.swap
  refine ⟨i.aemeasurable,((h.sub j).const_mul 2).congr ?_⟩
  filter_upwards with t
  simp only [uncurry,Pi.sub_apply,interaction]
  rw [abs_sub_comm t.1 t.2]
  ring

theorem Absolute.combine (hv : Absolute k v) (hz : Absolute k z) (σ : ℝ) :
    Absolute k (fun x => σ*v x + z x) := by
  refine ⟨(aemeasurable_const.mul hv.meas).add hz.meas,
    ((hv.finite.const_mul σ).add hz.finite).congr ?_⟩
  filter_upwards with t
  simp only [uncurry,Pi.add_apply,interaction]
  ring

theorem BodyRegular.absolute (h : BodyRegular δ z)
    (p : Radial k δ) (hd : 0 < δ) (hi : MomentOne k) : Absolute k z := by
  have m : AEMeasurable z μ := (h.cont.mono (Ioo_subset_Ico_self.trans (left_subset hd))).aemeasurable
    measurableSet_Ioo
  have hk := p.measurable
  have i := translated_product (g := fun s : ℝ => (k |s| : ℝ) * |s|) (by fun_prop) hi
    (show Integrable (fun _ => (1:ℝ)) μ from integrable_const _)
  obtain ⟨M,_,lip⟩ := h.lip
  have b : AEMeasurable (uncurry (interaction k z)) (Measure.prod μ μ) :=
    (show Measurable (fun t : ℝ × ℝ => 2*(k |t.2-t.1| : ℝ)) by fun_prop).aemeasurable.mul
      ((m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
        (m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  refine ⟨m,(i.const_mul (2*M)).mono' b.aestronglyMeasurable ?_⟩
  have ae : ∀ᵐ t ∂μ, t ∈ body δ := (ae_restrict_mem measurableSet_Ioo).mono
    (fun _ ht => left_subset hd (Ioo_subset_Ico_self ht))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae,
    Measure.quasiMeasurePreserving_snd.ae ae] with t hx hy
  simp only [uncurry,interaction,mul_one,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*(k |t.2-t.1| : ℝ))]
  rw [abs_sub_comm (z t.1)]
  exact (mul_le_mul_of_nonneg_left (lip t.1 hx t.2 hy)
    (by positivity : 0 ≤ 2*(k |t.2-t.1| : ℝ))).trans_eq (by ring)

#print axioms BodyRegular.absolute
#print axioms absolute_of_mass

end NonLocalLib.Application.N3.Mixed
