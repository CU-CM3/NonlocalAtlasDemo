module

public import NonLocalLib.Application.B7FlowTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Equivalence with the scalar variational formulation (5.5)

The exceptional time set may depend on the test vector. Integrating each test first
restores a common identity at all times without intersecting uncountably many sets.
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


def Weak (J : V →L[ℝ] H) (x : H) (u : Paths T V) (G : ℝ → V → ℝ) :=
  ∃ U : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0 = x ∧
    (∀ᵐ t ∂clock T, U t = J (u t)) ∧
      ∀ v : V, Test T (fun t => ⟪J v,U t⟫) (fun t => G t v)

theorem weak_iff (ht : 0 < T) (hj : Function.Injective J) (hx : x ∈ closure (range J))
    {G : ℝ → V → ℝ} (hg : ∀ v, ∀ᵐ t ∂clock T, G t v = ⟪v,d t⟫) :
    Weak J x u G ↔ Primitive J x u d := by
  have htest (U : ℝ → H) (h₀ : U 0 = x) (v : V) :
      Test T (fun t => ⟪J v,U t⟫) (fun t => G t v) ↔
        ∀ t ∈ Icc 0 T, ⟪v,adjoint J (U t)⟫ = ⟪v,adjoint J x + past d t⟫ := by
    have hi : Integrable (fun t => G t v) (clock T) :=
      ((path_int d).const_inner (𝕜 := ℝ) v).congr ((hg v).mono fun _ h => h.symm)
    rw [scalar_test ht hi]
    apply forall_congr'
    intro t
    apply forall_congr'
    intro hh
    have he : (∫ r in Ioc 0 t, G r v) = ∫ r in Ioc 0 t, ⟪v,d r⟫ :=
      integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hh.2) le_rfl) (hg v))
    rw [he,inner_add_right,projected_past d v hh.2,h₀,adjoint_inner_right,adjoint_inner_right]
  constructor
  · rintro ⟨U,_,h₀,he,hd⟩
    filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with t h hh
    change adjoint J (J (u t)) = _
    rw [← h]
    apply ext_inner_left ℝ
    exact fun v => (htest U h₀ v).mp (hd v) t (Ioc_subset_Icc_self hh)
  intro hu
  obtain ⟨U,hc,h₀,he⟩ := hu.trace hj hx
  have he' : EqOn (fun t => adjoint J (U t)) (fun t => adjoint J x + past d t) (Icc 0 T) := by
    apply Measure.eqOn_Icc_of_ae_eq volume ht.ne _ ((adjoint J).continuous.comp_continuousOn hc)
      (continuousOn_const.add (past_cont d))
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hu,he] with t h h' using (congrArg (adjoint J) h').trans h
  exact ⟨U,hc,h₀,he,fun v => (htest U h₀ v).mpr fun t hh =>
    congrArg (fun z => ⟪v,z⟫) (he' hh)⟩

#print axioms weak_iff

end NonLocalLib.Application.B7.Flow
