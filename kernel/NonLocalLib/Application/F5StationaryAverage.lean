module

public import NonLocalLib.Application.F5StationaryTranslations
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, averaging translations over a ball

The first integral counts translated scalar tests. The second
counts the fraction of each nearby ball occupied by the phase.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def overlap (E : Set X) (f : X → ℝ) (h z : X) :=
  if z-h ∈ E then f z else 0

theorem overlap_integrable (he : MeasurableSet E) (hi : Integrable f) (δ : ℝ) :
    Integrable (Function.uncurry (overlap E f))
      (((vol).restrict (closedBall (0:X) δ)).prod vol) := by
  let μ := (vol).restrict (closedBall (0:X) δ)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hs : MeasurableSet {z : X × X | z.2-z.1 ∈ E} :=
    he.preimage (measurable_snd.sub measurable_fst)
  exact (hi.comp_snd μ).indicator hs

theorem overlap_inner (he : MeasurableSet E) (f : X → ℝ) (h : X) :
    (∫ z, overlap E f h z) = ∫ y in E, f (y+h) := by
  rw [← integral_add_right_eq_self (overlap E f h) h,← integral_indicator he]
  apply integral_congr_ae
  filter_upwards with y
  simp [overlap,indicator]

theorem overlap_outer (he : MeasurableSet E) (f : X → ℝ) (δ : ℝ) (z : X) :
    (∫ h in closedBall (0:X) δ, overlap E f h z) = diskMass E z δ * f z := by
  let T (h : X) := z-h
  have ht : Measurable T := measurable_const.sub measurable_id
  have hp : MeasurePreserving T vol vol := Measure.measurePreserving_sub_left vol z
  have heq : T ⁻¹' E ∩ closedBall 0 δ = T ⁻¹' (E ∩ closedBall z δ) := by
    ext h
    simp [T,dist_eq_norm]
  have hfun : (fun h => overlap E f h z) = (T ⁻¹' E).indicator (fun _ => f z) := by
    ext h
    simp [overlap,T,indicator]
  rw [hfun,integral_indicator (he.preimage ht),Measure.restrict_restrict (he.preimage ht),
    heq,setIntegral_const,smul_eq_mul,hp.measureReal_preimage
      (he.inter measurableSet_closedBall).nullMeasurableSet]
  rfl

theorem Approx.averaged (m : Approx b Ω E) (he : MeasurableSet E)
    (hsub : tsupport f ⊆ closedBall x r)
    (hf : WeightFn f) (hf' : ∀ z, |f z| ≤ 1)
    (hg : WeightFn g) (hg' : ∀ z, 0 ≤ g z) (h1 : ∀ z ∈ closedBall x (r+δ), 1 ≤ g z)
    (ho : closedBall x (r+δ) ⊆ Ω) :
    Integrable (fun z => diskMass E z δ * f z) ∧
    volume.real (closedBall (0:X) δ) * ((∫ y in E, f y) - δ*m.area g) ≤
      ∫ z, diskMass E z δ * f z := by
  have hcmp : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsub
  have hi := overlap_integrable he (hf.smooth.continuous.integrable_of_hasCompactSupport hcmp) δ
  have heq : (fun z => diskMass E z δ * f z) =
      fun z => ∫ h in closedBall (0:X) δ, overlap E f h z :=
    funext (fun z => (overlap_outer he f δ z).symm)
  rw [heq]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi,← smul_eq_mul,← setIntegral_const]
  have hc : vol (closedBall 0 δ) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  refine setIntegral_mono_on (integrableOn_const hc) hi.integral_prod_left
    measurableSet_closedBall ?_
  intro h hh
  rw [overlap_inner he]
  exact sub_le_iff_le_add.mpr (m.translate hsub hf hf' hg hg' h1 ho (by simpa using hh))

#print axioms Approx.averaged

end NonLocalLib.Application.F5.ClassicalArea
