module

public import NonLocalLib.Application.I6FifthWeierstrass
public import NonLocalLib.Application.I6FifthJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing uniform approximation on the closure to the physical L² space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
namespace Axes
variable (E : Axes d)

variable {V : Submodule ℝ (Lp ℝ 2 (baseVol T))}

theorem read_packet (hm : ∀ k, readField T (E.atom_cont k) ∈ V)
    {f : C(↥(body T),ℝ)} (hf : f ∈ E.packet T) :
    ∃ g : Plane d → ℝ, ∃ hc : Continuous g,
      (∀ x : body T, g x.1 = f x) ∧ readField T hc ∈ V := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    exact ⟨E.atom k,E.atom_cont k,fun _ => rfl,hm k⟩
  | zero =>
    refine ⟨fun _ => 0,continuous_const,fun _ => rfl,?_⟩
    rw [read_zero T continuous_const (fun _ => rfl)]
    exact V.zero_mem
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨f,hf,he,hv⟩ := h₁
    obtain ⟨g,hg,he',hv'⟩ := h₂
    refine ⟨_,hf.add hg,fun x => ?_,?_⟩
    · rw [Pi.add_apply,he,he']
      rfl
    rw [read_add T hf hg]
    exact V.add_mem hv hv'
  | smul r _ _ h₁ =>
    obtain ⟨f,hf,he,hv⟩ := h₁
    refine ⟨_,(continuous_const (y := r)).smul hf,fun x => ?_,?_⟩
    · change r • f x.1 = _
      rw [he]
      rfl
    rw [read_smul T r hf]
    exact V.smul_mem r hv

theorem uniform_cost {T : Board d h C N ι σ} {f g : Plane d → ℝ}
    (hf : Continuous f) (hg : Continuous g) {r : ℝ} (h : ∀ x ∈ body T, ‖g x - f x‖ ≤ r) :
    ‖readField T hg - readField T hf‖^2 ≤ (baseVol T).real univ * r^2 := by
  rw [norm_sq_int]
  apply (integral_mono_ae (l2_sq _) (integrable_const (r^2)) ?_).trans_eq
  · rw [integral_const,smul_eq_mul]
  have he : ∀ᵐ x ∂baseVol T, x ∈ body T := ae_restrict_mem (compact_body T).measurableSet
  filter_upwards [he,read_ae T hf,read_ae T hg,
    Lp.coeFn_sub (readField T hg) (readField T hf)] with x hx he hg' hs
  rw [hs,Pi.sub_apply,he,hg']
  exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2

theorem reads (hx : E.region T) (hm : ∀ k, readField T (E.atom_cont k) ∈ V)
    {f : Plane d → ℝ} (hc : Continuous f) (hf : tsupport f ⊆ interior (body T)) :
    readField T hc ∈ V.topologicalClosure := by
  let _ : CompactSpace (body T) := isCompact_iff_compactSpace.mp (compact_body T)
  let f' : C(↥(body T),ℝ) := ⟨fun x => f x.1,hc.comp continuous_subtypeVal⟩
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (E.sine_closure hx hc hf)
  choose g hg he hv using fun n => E.read_packet hm (hz n)
  have hl : Tendsto (fun n => readField T (hg n)) atTop (𝓝 (readField T hc)) := by
    have hh (n : ℕ) : ‖readField T (hg n) - readField T hc‖^2 ≤
        (baseVol T).real univ * ‖z n - f'‖^2 := by
      apply uniform_cost hc (hg n)
      intro x hx'
      let y : body T := ⟨x,hx'⟩
      change ‖g n y.1 - f' y‖ ≤ _
      rw [he]
      exact ContinuousMap.norm_coe_le_norm (z n - f') y
    have hh' : Tendsto (fun n => ‖readField T (hg n) - readField T hc‖^2) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => sq_nonneg _) hh
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2).const_mul
        ((baseVol T).real univ)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hh'.sqrt
  exact mem_closure_of_tendsto hl (Eventually.of_forall hv)

#print axioms reads

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
