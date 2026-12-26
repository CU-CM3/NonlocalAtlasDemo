module

public import NonLocalLib.Application.F5ContinueTouching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, smooth vector fields and localized perimeter flux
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

def flux (b : OrthonormalBasis (Fin n) ℝ X) (E : Set X) (V : X → X) :=
  ∫ x in E, div b V x

structure Regular (Ω : Set X) (V : X → X) : Prop where
  smooth : ContDiff ℝ 1 V
  compact : HasCompactSupport V
  inside : tsupport V ⊆ Ω

theorem Field.regular (h : Field Ω V) : Regular Ω V :=
  ⟨h.smooth,h.compact,h.inside⟩

theorem Regular.field (h : Regular Ω V) (hV : ∀ x, ‖V x‖ ≤ 1) : Field Ω V :=
  ⟨h.smooth,h.compact,h.inside,hV⟩

theorem Regular.add (h : Regular Ω V) (h' : Regular Ω W) : Regular Ω (V+W) :=
  ⟨h.smooth.add h'.smooth,h.compact.add h'.compact,
    (tsupport_add _ _).trans (union_subset h.inside h'.inside)⟩

theorem Regular.neg (h : Regular Ω V) : Regular Ω (-V) :=
  ⟨h.smooth.neg,h.compact.neg,by simpa using h.inside⟩

theorem Regular.smul (h : Regular Ω V) (hf : ContDiff ℝ 1 f) : Regular Ω (f • V) :=
  ⟨hf.smul h.smooth,h.compact.smul_left,(tsupport_smul_subset_right f V).trans h.inside⟩

theorem Regular.const (h : Regular Ω V) (c : ℝ) : Regular Ω (c • V) :=
  h.smul (contDiff_const (c := c))

theorem Regular.flux_add (h : Regular Ω V) (h' : Regular Ω W) (b : OrthonormalBasis (Fin n) ℝ X)
    (E : Set X) : flux b E (V+W) = flux b E V + flux b E W := by
  have he : div b (V+W) = fun x => div b V x + div b W x := by
    ext x
    exact div_sum b (h.smooth.differentiable one_ne_zero x) (h'.smooth.differentiable one_ne_zero x)
  unfold flux
  rw [he,integral_add (int_div _ h.smooth h.compact).integrableOn
    (int_div _ h'.smooth h'.compact).integrableOn]

theorem flux_neg (b : OrthonormalBasis (Fin n) ℝ X) (E : Set X) (V : X → X) :
    flux b E (-V) = -flux b E V := by
  have hh : div b (-V) = fun x => -div b V x := by ext x; simp [div,inner_neg_right]
  rw [flux,flux,hh,integral_neg]

theorem Regular.flux_const (h : Regular Ω V) (b : OrthonormalBasis (Fin n) ℝ X)
    (E : Set X) (c : ℝ) : flux b E (c • V) = c * flux b E V := by
  have he : div b (c • V) = fun x => c * div b V x := by
    ext x
    rw [show c • V = (fun _ : X => c) • V from funext fun _ => rfl,
      div_smul b (differentiableAt_const c) (h.smooth.differentiable one_ne_zero _)]
    simp
  unfold flux
  rw [he,integral_const_mul]

theorem regular_zero (Ω : Set X) : Regular Ω 0 := by
  exact ⟨contDiff_const,by simp [HasCompactSupport],by simp⟩

theorem flux_zero (b : OrthonormalBasis (Fin n) ℝ X) (E : Set X) :
    flux b E 0 = 0 := by simp [flux,div]

theorem Bounds.nonneg (h : Bounds b Ω E P) : 0 ≤ P := by
  rw [← flux_zero b E]
  exact h _ ((regular_zero Ω).field (by simp))

theorem Bounds.scale (h : Bounds b Ω E P) (hv : Regular Ω V) (hc : 0 < c)
    (hb : ∀ z, ‖V z‖ ≤ c) : flux b E V ≤ c*P := by
  have he := (hv.const c⁻¹).field (fun z => by
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hc,mul_one]
    exact hb z)
  have hh : flux b E (c⁻¹ • V) ≤ P := h _ he
  rwa [hv.flux_const,inv_mul_le_iff₀ hc] at hh

structure Approx (b : OrthonormalBasis (Fin n) ℝ X) (Ω E : Set X) where
  total : ℝ
  seq : ℕ → X → X
  bound : Bounds b Ω E total
  fields : ∀ i, Field Ω (seq i)
  limit : Tendsto (fun i => flux b E (seq i)) atTop (𝓝 total)
  compare : ∀ F : Set X, MeasurableSet F →
    (∃ K : Set X, IsCompact K ∧ K ⊆ Ω ∧ ∀ x ∉ K, x ∈ F ↔ x ∈ E) →
      ∀ Q : ℝ, Bounds b Ω F Q → total ≤ Q

theorem Minimal.approx (hm : Minimal b Ω E) (he : MeasurableSet E) :
    Nonempty (Approx b Ω E) := by
  obtain ⟨P,hP,hmin⟩ := hm
  let δ (i : ℕ) := (1/2:ℝ)^i
  have hδ (i : ℕ) : 0 < δ i := by unfold δ; positivity
  have hδ' : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h (i : ℕ) : ∃ V, Field Ω V ∧ P-δ i < flux b E V := by
    by_contra! hh
    have hl := hmin E he ⟨∅,isCompact_empty,empty_subset _,fun _ _ => Iff.rfl⟩ _ hh
    linarith [hδ i]
  choose W hW hW' using h
  refine ⟨⟨P,W,hP,hW,?_,hmin⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := P)).sub hδ') tendsto_const_nhds
    (fun i => (hW' i).le) (fun i => hP _ (hW i))

#print axioms Minimal.approx

end NonLocalLib.Application.F5.ClassicalArea
