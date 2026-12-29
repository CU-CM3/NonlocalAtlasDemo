module
public import NonLocalLib.Kernel.ThinComplement
public import NonLocalLib.Kernel.StrongHalfTrace
public import NonLocalLib.Kernel.ProjectionAgreement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded scalar traces lifted from almost all lines on a transverse chart
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {L K σ δ η ε t s u : ℝ} {P : Set E} {z y : Screen e}

variable {v : E → ℝ} {M : ℝ}

def traceUp (J : Set E) (v : E → ℝ) (e : E) (σ : ℝ) (z : Screen e) :=
  ∀ t : ℝ, point e z t ∈ J → ∀ n : E, flatAt J (point e z t) n → 0 < σ * ⟪n,e⟫ →
    ∀ a : ℝ, Tendsto (fun s => v (point e z s)) (sideAt σ t) (𝓝 a) →
      capTrace v (point e z t) n a

theorem recover_line (he : ‖e‖ = 1) (hg : graphControl J e L) (hL : 0 < L)
    (hσ : σ = 1 ∨ σ = -1) (hv : Measurable v) (hi : Integrable v volume)
    (hM : 0 ≤ M) (hb : ∀ᵐ y ∂volume, ‖v y‖ ≤ M) :
    ∀ᵐ z : Screen e ∂volume, traceUp J v e σ z := by
  have hd := ae_all_iff.mpr fun a : ℚ => ae_all_iff.mpr fun b : ℚ =>
    ae_all_iff.mpr fun r : ℚ =>
      fullBase_ae (footprint J (v ⁻¹' Ioo (a:ℝ) b) e σ r)
  filter_upwards [hd] with z hz t ht n hf hn l hl
  apply trace_of_thin hi hM hb
  intro ε hε
  obtain ⟨a,h1,h2⟩ := exists_rat_btwn (sub_lt_self l hε)
  obtain ⟨b,h3,h4⟩ := exists_rat_btwn (lt_add_of_pos_right l hε)
  obtain ⟨δ,hδ,hg'⟩ := side_event hσ (hl.eventually (Ioo_mem_nhds h2 h3))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hδ
  have hP : MeasurableSet (v ⁻¹' Ioo (a:ℝ) b) := measurableSet_Ioo.preimage hv
  refine ⟨_,hP,?_,thin_complement he hσ hn hL hq hP hg ht hf (hz a b q ?_)⟩
  · intro y hy
    have ha : (a:ℝ) < v y := hy.1
    have hb' : v y < b := hy.2
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  · exact ⟨t,ht,hg'.mono fun _ h h0 hq'' => h h0 (hq''.trans hq')⟩

#print axioms recover_line

end NonLocalLib.Kernel.Slicing
