module

public import NonLocalLib.Application.A7FifthStrict
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Separation outside any fixed frequency ball

Combine strict loss at each nonzero frequency with compactness of an
intermediate annulus and decay of the transform at infinity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

theorem Law.gap (h : Law J) (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ ∀ ξ : X, r ≤ ‖ξ‖ → b ≤ loss J ξ := by
  have ht : Tendsto (loss J) (cocompact X) (𝓝 1) := by
    have ht := (Complex.continuous_re.tendsto (0:ℂ)).comp (infinity J)
    have hh := ht.const_sub 1
    rw [Complex.zero_re,sub_zero] at hh
    exact hh
  obtain ⟨K,hK,he⟩ := mem_cocompact.mp (ht.eventually
    (Ici_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)))
  let L := K ∩ {ξ : X | r ≤ ‖ξ‖}
  have hl : IsCompact L := hK.inter_right (isClosed_le continuous_const continuous_norm)
  by_cases hn : L.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hl.exists_isMinOn hn h.continuous.continuousOn
    have hx' : 0 < ‖x‖ := hr.trans_le hx.2
    refine ⟨min (1/2) (loss J x),lt_min (by norm_num) (h.strict (norm_pos_iff.mp hx')),?_⟩
    intro ξ hξ
    by_cases hk : ξ ∈ K
    · exact (min_le_right _ _).trans (hmin (show ξ ∈ L from ⟨hk,hξ⟩))
    exact (min_le_left _ _).trans (he hk)
  refine ⟨1/2,by norm_num,fun ξ hξ => he ?_⟩
  exact fun hk => hn ⟨ξ,hk,hξ⟩

#print axioms Law.gap

end NonLocalLib.Application.A7.Fifth
