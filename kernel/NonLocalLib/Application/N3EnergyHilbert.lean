module

public import NonLocalLib.Application.N3EnergyCoercive
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Completeness in the energy norm

Tao, Tian and Du (2017), pp. 284–285. The closed graph of
the weighted bond gradient has a norm controlling both
the state and the derivative. On the mean-zero subspace,
Poincaré gives a bounded inverse for the projection onto
the gradient. Its closed range is a Hilbert realization of
the physical space with the energy inner product.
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


open NonLocalLib.Kernel.BondGraph
open scoped NNReal

variable {k : ℝ → ℝ} {δ : ℝ}

/-- Restriction of an L² state to (0,1). -/
def restrictL : X →L[ℝ] Y where
  toFun := onBar
  map_add' u v := by
    apply Lp.ext
    refine (onBar_ae (u+v)).trans ?_
    refine ((Lp.coeFn_add u v).filter_mono (ae_mono Measure.restrict_le_self)).trans ?_
    exact ((onBar_ae u).add (onBar_ae v)).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' a u := by
    apply Lp.ext
    refine (onBar_ae (a • u)).trans ?_
    refine ((Lp.coeFn_smul a u).filter_mono (ae_mono Measure.restrict_le_self)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul a (onBar u)).symm
    exact (onBar_ae u).symm.mono (fun _ h => congrArg (a • ·) h)
  cont := onBar_lipschitz.continuous

abbrev graphSpace (k : ℝ → ℝ) (δ : ℝ) := space J J True measure_Ioo_lt_top.ne k δ

abbrev gradSpace (k : ℝ → ℝ) (δ : ℝ) := (field (graphSpace k δ)).range

theorem graph_complete : CompleteSpace (graphSpace k δ) :=
  (space_closed J measurableSet_Ioo True measure_Ioo_lt_top.ne k δ).completeSpace_coe

theorem grad_embedding (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : 0 < δ) :
    ∃ A : ℝ≥0, AntilipschitzWith A (field (graphSpace k δ)) := by
  obtain ⟨C,hC,ctrl⟩ := fixed_control p mono hd
  refine ⟨⟨Real.sqrt (C+1),Real.sqrt_nonneg _⟩,
    ContinuousLinearMap.antilipschitz_of_bound _ (fun u => ?_)⟩
  change ‖u‖ ≤ Real.sqrt (C+1) * ‖field _ u‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [graph_norm, mul_pow, Real.sq_sqrt (by positivity), add_mul, one_mul,
    ← real_inner_self_eq_norm_sq (field _ u), ← operator_apply]
  exact add_le_add_left
    (control measurableSet_Ioo measurableSet_Ioo p hd (controls_graph ctrl) u) _

theorem gradient_closed (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : 0 < δ) :
    IsClosed (range (field (graphSpace k δ))) := by
  let _ : CompleteSpace (graphSpace k δ) := graph_complete
  obtain ⟨_,h⟩ := grad_embedding p mono hd
  exact h.isClosed_range (field _).uniformContinuous

theorem energy_complete (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : 0 < δ) : CompleteSpace (gradSpace k δ) :=
  (gradient_closed p mono hd).completeSpace_coe

theorem existence_equiv (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : 0 < δ) :
    ∃ T : graphSpace k δ ≃L[ℝ] gradSpace k δ,
      ∀ x, (T x).val = field (graphSpace k δ) x := by
  let _ : CompleteSpace (graphSpace k δ) := graph_complete
  obtain ⟨_,h⟩ := grad_embedding p mono hd
  exact ⟨(field _).equivRange h.injective (gradient_closed p mono hd), fun _ => rfl⟩

#print axioms energy_complete
#print axioms existence_equiv

end NonLocalLib.Application.N3.Energy
