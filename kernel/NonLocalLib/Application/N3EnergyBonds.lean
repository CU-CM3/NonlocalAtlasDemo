module

public import NonLocalLib.Application.N3EnergyInterval
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The energy space on (0,1)

Tao, Tian and Du (2017), §2.3–2.4. Finiteness of the printed
energy means ordinary integrability on the product measure.
A change of variables (z,x) ↦ (x,x+z) identifies it with
the displacement formulation, including singular kernels.
No finite integral is inferred merely from evaluating a
totalized integral.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ


variable {k f g : ℝ → ℝ} {δ : ℝ}

def integrand (k : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (a : ℝ × ℝ) :=
  k (|a.2-a.1| / δ) / δ^3 * (u a.2-u a.1)^2

def FiniteBonds (k : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) : Prop :=
  Integrable (integrand k δ u) (Measure.prod μ μ)

/-- Sδ as a subset of L²((0,1)), directly on equivalence classes. -/
def Member (k : ℝ → ℝ) (δ : ℝ) (u : Y) : Prop :=
  FiniteBonds k δ u ∧ (∫ x in J, u x) = 0

theorem bonds_congr (h : f =ᵐ[μ] g) : FiniteBonds k δ f ↔ FiniteBonds k δ g := by
  apply integrable_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with a hx hy
  rw [integrand,integrand,hx,hy]

theorem finite_iff_bonds (p : Profile ℝ k) (hd : 0 < δ) (hf : Square f) :
    FiniteEnergy J f k δ ↔ FiniteBonds k δ f := by
  let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let T (a : ℝ × ℝ) := (a.2, a.2+a.1)
  let U := (J ×ˢ J).indicator (integrand k δ f)
  have hs : MeasurePreserving T ν ν := measurePreserving_prod_add_swap volume volume
  have he : MeasurableSet (J ×ˢ J) := measurableSet_Ioo.prod measurableSet_Ioo
  have hu : Measurable U := by
    apply Measurable.indicator _ he
    have hk := p.measurable
    have h := hf.measurable
    unfold integrand
    fun_prop
  have eq : U ∘ T = fun a => gradient J k δ f a ^ 2 := by
    funext a
    change U (a.2,a.2+a.1) = gradient J k δ f (a.1,a.2)^2
    rw [gradient_sq p hd]
    simp only [U, indicator, mem_prod, integrand, increment, scaled, Module.finrank_self,
      Real.norm_eq_abs, add_sub_cancel_left]
    split <;> simp
  rw [finite_iff_gradient measurableSet_Ioo p hd hf,
    memLp_two_iff_integrable_sq (gradient_meas measurableSet_Ioo p hf δ).aestronglyMeasurable,
    ← eq, hs.integrable_comp hu.aestronglyMeasurable]
  unfold U FiniteBonds
  rw [integrable_indicator_iff he, Measure.prod_restrict]
  rfl

theorem trial_cut (p : Profile ℝ k) (hd : 0 < δ) (u : Y) :
    Trial k δ (cut u) ↔ Member k δ u := by
  have hi := (finite_iff_bonds p hd (cut_square u)).trans (bonds_congr (cut_ae u))
  have he := integral_congr_ae (cut_ae u)
  exact ⟨fun h => ⟨hi.mp h.finite, he.symm.trans h.zero⟩,
    fun h => ⟨cut_square u, cut_zero u, he.trans h.2, hi.mpr h.1⟩⟩

theorem cut_form (u : Y) : form J J (cut u) k δ = bilinear J k δ u u := by
  rw [BondScale.diagonal]
  exact energy_ae (cut_ae u)

#print axioms finite_iff_bonds
#print axioms trial_cut

end NonLocalLib.Application.N3.Energy
