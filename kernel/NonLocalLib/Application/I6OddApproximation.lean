module

public import NonLocalLib.Application.I6AlternatingWaves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Completeness on the ordered simplex

Pull the zero extension of a compactly supported test to the entire angle cube. Uniform sine approximation, followed by alternation, gives convergence on the actual base. No permutation Jacobian is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Metric NonLocalLib.Kernel BoxFlux
open H7Continue Reference
open scoped NNReal ContDiff

variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
namespace Axes.Chamber
open SineSpan
variable {E : Axes d} (S : E.Chamber T)

variable {V : Submodule ℝ (Lp ℝ 2 (baseVol T))}

theorem to_packet (hm : ∀ k, readField T (cont E k) ∈ V)
    {f : C(Cube (Fin d),ℝ)} (hf : f ∈ SineSpan.packet proj) :
    ∃ g : Plane d → ℝ, ∃ hc : Continuous g,
      (∀ x : body T, g x.1 = alt f (S.encode x.2)) ∧ readField T hc ∈ V := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    exact ⟨alternant E k,cont E k,fun x => S.encode_wave k x.2,hm k⟩
  | zero =>
    refine ⟨fun _ => 0,continuous_const,fun x => by simp [alt],?_⟩
    rw [read_zero T continuous_const (fun _ => rfl)]
    exact V.zero_mem
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨f,hf,he,hv⟩ := h₁
    obtain ⟨g,hg,he',hv'⟩ := h₂
    refine ⟨_,hf.add hg,fun x => ?_,?_⟩
    · simp only [Pi.add_apply,he,he',alt,add_apply,mul_add,Finset.sum_add_distrib]
    rw [read_add T hf hg]
    exact V.add_mem hv hv'
  | smul r _ _ h₁ =>
    obtain ⟨f,hf,he,hv⟩ := h₁
    refine ⟨_,(continuous_const (y := r)).smul hf,fun x => ?_,?_⟩
    · change r • f x.1 = _
      rw [he,alt,alt,Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [smul_apply,smul_eq_mul,smul_eq_mul]; ring
    rw [read_smul T r hf]
    exact V.smul_mem r hv

include S in
theorem complete (hm : ∀ k, readField T (cont E k) ∈ V)
    {f : Plane d → ℝ} (hc : Continuous f) (hf : tsupport f ⊆ interior (body T)) :
    readField T hc ∈ V.topologicalClosure := by
  let g : C(Cube (Fin d),ℝ) := ⟨fun y => f (E.back y.1),
    hc.comp (E.continuous_back.comp continuous_subtypeVal)⟩
  have hs : tsupport g ⊆ (fun y : Cube (Fin d) => E.back y.1) ⁻¹' tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport f).preimage
      (E.continuous_back.comp continuous_subtypeVal))
    exact fun y hy => subset_tsupport f (show E.back y.1 ∈ Function.support f from hy)
  have hi (y : Cube (Fin d)) (hy : y ∈ tsupport g) :
      (∀ i, y.1 i ∈ Ioo 0 Real.pi) ∧ StrictMono y.1 := by
    have he := S.open_point (x:=E.back y.1) (hf (hs hy))
    simpa only [angle_back] using he
  have ht (x : body T) : alt g (S.encode x.2) = f x.1 := by
    rw [SineSpan.recover (y := S.encode x.2) (g:=g) (S.constraints x.2).2
      (fun y h => (hi y (subset_tsupport g h)).2)]
    change f (E.back (fun i => E.angle i x.1)) = _
    rw [back_angle]
  have hp := SineSpan.approximate proj SineSpan.internal
    (fun y z h => Subtype.ext (funext h)) g (fun y hy => (hi y hy).1)
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp hp
  choose v hv he hh using fun n => S.to_packet hm (hz n)
  let a := (Fintype.card (Equiv.Perm (Fin d)):ℝ)
  have hb (n : ℕ) : ‖readField T (hv n) - readField T hc‖^2 ≤
      (baseVol T).real univ * (a * ‖z n-g‖)^2 := by
    apply uniform_cost hc (hv n)
    intro x hx
    let y : body T := ⟨x,hx⟩
    change ‖v n y.1 - f y.1‖ ≤ _
    rw [he,← ht y]
    exact alt_bound _ _ _
  have ht' : Tendsto (fun n => ‖readField T (hv n) - readField T hc‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) hb
    simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hl).const_mul a).pow 2).const_mul
      ((baseVol T).real univ)
  have hlim : Tendsto (fun n => readField T (hv n)) atTop (𝓝 (readField T hc)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using ht'.sqrt
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hh)

#print axioms complete

end Axes.Chamber

end NonLocalLib.Application.I6.Graded.Fifth
