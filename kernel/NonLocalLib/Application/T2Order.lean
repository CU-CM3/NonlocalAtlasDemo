module

public import NonLocalLib.Application.T2Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# T2 · Order, constant barriers and spatial variation

For the revised strong class, translations solve the same equation.
No order principle, translation estimate at positive times, or
invariance of the initial interval is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Flow
open MeasureTheory Set Filter Topology Function Entropy

variable {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℝ → ℝ} {L T a b s t : ℝ}
  {U V : Field} {u v : ℝ → ℝ}

omit [SFinite μ] in
lemma constant (μ : Measure ℝ) (g : ℝ → ℝ → ℝ) (T c : ℝ) :
    Solution μ g T c (fun _ _ => c) := by
  refine ⟨fun _ _ => ⟨measurable_const, ?_⟩, ?_, ?_, ?_⟩
  · simp
  · intro t _
    simp
    exact tendsto_const_nhds
  · intro t _
    change Integrable (fun _z : ℝ × ℝ => g c c - g c c) (μ.prod volume)
    simp
  · intro t _
    simp [defect, rate, jump, bond]

theorem order_preserving (f : Flux g L) (p : Solution μ g T a U) (q : Solution μ g T b V)
    (ab : a ≤ b) (ht : t ∈ Icc 0 T) (h : U 0 ≤ᵐ[volume] V 0) :
    U t ≤ᵐ[volume] V t := by
  have he : cost U V 0 = 0 := by
    unfold cost
    have heq : excess (U 0) (V 0) =ᵐ[volume] fun _ => (0:ℝ) := by
      filter_upwards [h] with x hx
      exact max_eq_right (sub_nonpos.mpr hx)
    rw [integral_congr_ae heq, integral_zero]
  have le := positive_part f p q ab ht
  rw [he] at le
  have hpos : 0 ≤ excess (U t) (V t) := fun _ => le_max_right _ _
  have z := (integral_eq_zero_iff_of_nonneg hpos
    (pos_int (p.space _ ht) (q.space _ ht) ab)).mp
      (le_antisymm le (integral_nonneg hpos))
  filter_upwards [z] with x hx
  exact sub_nonpos.mp ((le_max_left _ _).trans (le_of_eq hx))

lemma jump_shift (g : ℝ → ℝ → ℝ) (U : Field) (t k h x : ℝ) :
    jump g (translate U k t) h x = jump g (U t) h (x+k) := by
  simp only [jump, bond, translate]
  rw [show x + h + k = x+k+h by ring, show x-h+k = x+k-h by ring]
  simp

lemma translate_solution (p : Solution μ g T a U) (k : ℝ) :
    Solution μ g T a (translate U k) := by
  constructor
  · intro t h
    exact ⟨(p.space _ h).meas.comp (measurable_id.add measurable_const),
      (p.space _ h).tail.comp_add_right k⟩
  · intro t h
    have he : ∀ s, (∫ x, |translate U k s x - translate U k t x|) = ∫ x, |U s x - U t x| :=
      fun s => integral_add_right_eq_self (fun x => |U s x - U t x|) k
    simpa only [he] using p.trace t h
  · intro t h
    have hp : MeasurePreserving (Prod.map id (fun x : ℝ => x+k))
        (μ.prod volume) (μ.prod volume) :=
      (MeasurePreserving.id μ).prod (measurePreserving_add_right volume k)
    have he : uncurry (jump g (translate U k t)) =
        uncurry (jump g (U t)) ∘ (Prod.map id (fun x : ℝ => x+k)) := by
      ext z
      exact jump_shift _ _ _ _ _ _
    unfold FiniteJump
    rw [he]
    exact hp.integrable_comp_of_integrable (p.joint _ h)
  · intro t h
    have he : ∀ s x, defect μ g (translate U k) s t x = defect μ g U s t (x+k) := by
      intro s x
      simp only [defect, rate, jump_shift]
      rfl
    have eq : ∀ s, (∫ x, |defect μ g (translate U k) s t x|) =
        ∫ x, |defect μ g U s t x| := by
      intro s
      simp_rw [he]
      exact integral_add_right_eq_self (fun x => |defect μ g U s t x|) k
    simp_rw [eq]
    exact p.equation _ h

lemma variation (f : Flux g L) (p : Solution μ g T 0 U) (ht : t ∈ Icc 0 T)
    {C : ℝ} (hc : variationBound U 0 C) : variationBound U t C :=
  fun k => (strong_contraction f p (translate_solution p k) ht).1.trans (hc k)

end NonLocalLib.Application.T2.Flow
