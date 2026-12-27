module

public import NonLocalLib.Application.B7FlowWeight
public import NonLocalLib.Application.B7FlowFactor
public import NonLocalLib.Application.B7FlowCoercive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Product rule for a dual derivative in integral form
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}

variable {u d : Paths T V} {x : H}


theorem projected_past (d : Paths T V) (v : V) {t : ℝ} (ht : t ≤ T) :
    ⟪v,past d t⟫ = ∫ r in Ioc 0 t, ⟪v,d r⟫ := by
  rw [past,← integral_inner (path_int d).integrableOn,integral_until ht]

theorem Primitive.change (hu : Primitive J x u d) {e : Paths T V}
    (h : ∀ᵐ t ∂clock T, e t = exp (L*t) • (L • gram J (u t) + d t)) :
    Primitive J x (weight L u) e := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hu,weight_ae L u] with t ht hq hw
  rw [hw,map_smul,hq]
  apply ext_inner_left ℝ
  intro v
  let g (r : ℝ) := ⟪v,d r⟫
  let c := ⟪v,adjoint J x⟫
  let Q (r : ℝ) := c + ∫ p in Ioc 0 r, g p
  have hx : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hg : IntegrableOn g (Ioc 0 t) := IntegrableOn.mono_set
    (show IntegrableOn g (Ioc 0 T) volume from (path_int d).const_inner (𝕜 := ℝ) v) hx
  have he : (∫ r in Ioc 0 t, ⟪v,e r⟫) = exp (L*t) * Q t - c := by
    refine Eq.trans (integral_congr_ae ?_) (scalar_factor ht.1.le hg L c)
    apply ae_mono (Measure.restrict_mono hx le_rfl)
    filter_upwards [h,hu,ae_restrict_mem measurableSet_Ioc] with r hr hr' hh
    rw [hr,hr',real_inner_smul_right,inner_add_right,real_inner_smul_right,
      inner_add_right,projected_past d v hh.2]
  rw [real_inner_smul_right,inner_add_right,inner_add_right,
    projected_past d v ht.2,projected_past e v ht.2,he,add_sub_cancel]

end NonLocalLib.Application.B7.Flow
