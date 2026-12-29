module
public import NonLocalLib.Kernel.SliceFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a basis with all pairwise sums outside a null set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

variable {P : E → Prop}

theorem extend_good {l : ℕ} {v : Fin l → E}
    (hv : LinearIndependent ℝ v) (hl : l < finrank ℝ E) (hp : ∀ᵐ x ∂volume, P x) :
    ∃ x : E, x ∉ Submodule.span ℝ (range v) ∧ P (x+x) ∧ ∀ i, P (x+v i) := by
  have hn : Submodule.span ℝ (range v) ≠ ⊤ := by
    intro h
    have he := finrank_span_eq_card hv
    rw [h,finrank_top,Fintype.card_fin] at he
    exact hl.ne he.symm
  have ha : ∀ᵐ x : E ∂volume, x ∉ Submodule.span ℝ (range v) := by
    rw [ae_iff]
    simpa only [not_not,SetLike.setOfPred_mem_eq] using Measure.addHaar_submodule volume _ hn
  have hb : ∀ᵐ x : E ∂volume, P (x+x) := by
    have hh := (Measure.quasiMeasurePreserving_smul (volume : Measure E)
      (by norm_num : (2:ℝ) ≠ 0)).tendsto_ae.eventually hp
    simpa only [two_smul] using hh
  have hc : ∀ᵐ x : E ∂volume, ∀ i, P (x+v i) := ae_all_iff.mpr fun i =>
    (measurePreserving_add_right volume (v i)).quasiMeasurePreserving.tendsto_ae.eventually hp
  exact (ha.and (hb.and hc)).exists

theorem good_system (hp : ∀ᵐ x ∂volume, P x) (l : ℕ) (hl : l ≤ finrank ℝ E) :
    ∃ v : Fin l → E, LinearIndependent ℝ v ∧ ∀ i j, P (v i + v j) := by
  induction l with
  | zero => exact ⟨fun i => Fin.elim0 i,linearIndependent_empty_type,fun i => Fin.elim0 i⟩
  | succ l ih =>
    obtain ⟨v,hv,hs⟩ := ih (Nat.le_of_succ_le hl)
    obtain ⟨x,hx,hxx,hp⟩ := extend_good hv hl hp
    refine ⟨Fin.cons x v,hv.finCons hx,?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact hxx
    · exact hp _
    · simp only [Fin.cons_succ,Fin.cons_zero,add_comm _ x]; exact hp _
    exact hs _ _

theorem good_basis (hp : ∀ᵐ x ∂volume, P x) (hd : finrank ℝ E = k) [NeZero k] :
    ∃ B : Module.Basis (Fin k) ℝ E, ∀ i j, P (B i + B j) := by
  obtain ⟨v,hv,hs⟩ := good_system hp k hd.symm.le
  have he := hv.span_eq_top_of_card_eq_finrank ((Fintype.card_fin _).trans hd.symm)
  refine ⟨Module.Basis.mk hv he.ge,?_⟩
  simpa only [Module.Basis.coe_mk] using hs

#print axioms extend_good
#print axioms good_system
#print axioms good_basis

end NonLocalLib.Kernel.Slicing
