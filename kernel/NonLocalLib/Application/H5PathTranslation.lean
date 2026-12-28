module

public import NonLocalLib.Application.H5PathAverages
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Time translation on space–time paths

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1710–1711.
DOI 10.1214/13-AOP905.
Use the trace of the cylinder sigma field on càdlàg paths. In
particular the path space is restricted before a law is chosen.
The action on test functions translates just the clock value.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

abbrev Coordinates (X : Type*) := ℝ≥0 → X × ℝ

structure Cadlag {X : Type*} [TopologicalSpace X] (p : Coordinates X) : Prop where
  right : ∀ u, Tendsto p (𝓝[>] u) (𝓝 (p u))
  left : ∀ u, 0 < u → ∃ z, Tendsto p (𝓝[<] u) (𝓝 z)

abbrev Path (X : Type*) [TopologicalSpace X] := {p : Coordinates X // Cadlag p}

instance pathFun {Y : Type*} [TopologicalSpace Y] :
    CoeFun (Path Y) (fun _ => Coordinates Y) := ⟨Subtype.val⟩

section
variable {Y Ω : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]

theorem slot_meas (u : ℝ≥0) : Measurable (fun p : Path Y => p.val u) :=
  (measurable_pi_apply u).comp measurable_subtypeVal

theorem measurable_paths {f : Ω → Path Y} (h : ∀ u, Measurable (fun x => (f x).val u)) :
    Measurable f :=
  (show Measurable (fun x => (f x).val) from Measurable.of_eval h).subtype_mk

end
abbrev Phase (X : Type*) [TopologicalSpace X] := ZeroAtInftyContinuousMap (X × ℝ) ℝ
abbrev Family (X : Type*) [TopologicalSpace X] [MeasurableSpace X] := X × ℝ → Measure (Path X)

def move (c : ℝ) (z : X × ℝ) := (z.1,z.2+c)
def shift {X : Type*} [TopologicalSpace X] (c : ℝ) (p : Path X) : Path X := by
  have hm : Continuous (move (X:=X) c) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  refine ⟨fun u => move c (p u),⟨fun u => (hm.tendsto _).comp (p.property.right u),?_⟩⟩
  intro u hu
  obtain ⟨z,hz⟩ := p.property.left u hu
  exact ⟨_,(hm.tendsto z).comp hz⟩

omit [ProperSpace X] [NormedAddCommGroup X] [BorelSpace X] in
theorem move_meas (c : ℝ) : Measurable (move (X:=X) c) :=
  measurable_fst.prodMk (measurable_snd.add measurable_const)

omit [ProperSpace X] [BorelSpace X] in
theorem shift_meas (c : ℝ) : Measurable (shift (X:=X) c) :=
  measurable_paths fun i => (move_meas c).comp (slot_meas i)

def translate (c : ℝ) : Phase X →L[ℝ] Phase X := by
  let h : (X × ℝ) ≃ₜ (X × ℝ) :=
    (Homeomorph.refl X).prodCongr (Homeomorph.addRight c)
  let k : CocompactMap (X × ℝ) (X × ℝ) := ⟨h.toContinuousMap,h.map_cocompact.le⟩
  let L : Phase X →ₗ[ℝ] Phase X := ZeroAtInftyContinuousMap.compLinearMap k
  refine L.mkContinuous 1 (fun f => ?_)
  rw [one_mul,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro z
  exact f.toBCF.norm_coe_le_norm (h z)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem translate_eval (c : ℝ) (f : Phase X) (z : X × ℝ) :
    translate c f z = f (move c z) := rfl

end NonLocalLib.Application.H5Path
