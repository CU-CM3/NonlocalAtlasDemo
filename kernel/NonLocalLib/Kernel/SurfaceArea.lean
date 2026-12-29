module
public import NonLocalLib.Kernel.CriticalSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular integral of line counts over one surface patch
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

abbrev Directions (E : Type*) [NormedAddCommGroup E] := ↥(sphere (0:E) 1)
abbrev angular (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  (volume : Measure E).toSphere

def normalFactor (k : ℕ) := ENNReal.ofReal (2 * omega k)
def counts (J : Set E) (e : Directions E) := total e.val J

theorem Tangent.sfinite (h : Tangent J N) (hd : finrank ℝ E = k+1) :
    SFinite ((surface k E).restrict J) := by
  obtain ⟨C,hm,hp,hf,hu⟩ := h.finite_pieces hd
  rw [← hu,Measure.restrict_iUnion hp hm]
  let : ∀ i, IsFiniteMeasure ((surface k E).restrict (C i)) :=
    fun i => isFiniteMeasure_restrict.mpr (hf i).ne
  infer_instance

theorem angular_factor (hd : finrank ℝ E = k+1) (hk : 0 < k) (hn : ‖n‖ = 1) :
    (∫⁻ e : Directions E, ENNReal.ofReal |⟪n,e.val⟫| ∂angular E) = normalFactor k := by
  let : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank ℝ E)
  have hc : Continuous (fun e : Directions E => |⟪n,e.val⟫|) := by fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ:=angular E) (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => abs_nonneg _),
    cosine_normalization hd hk hn,normalFactor]

theorem tangent_formula (h : Tangent J N) (hd : finrank ℝ E = k+1) :
    counts J = fun e : Directions E =>
    ∫⁻ x in J, ENNReal.ofReal |⟪J.indicator N x,e.val⟫| ∂surface k E := by
  funext e
  rw [counts,(h.coarea hd (mem_sphere_zero_iff_norm.mp e.property)).2,weighted]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem h.borel] with x hx
  rw [indicator_of_mem hx]

theorem measurable_cosine (h : Tangent J N) :
    Measurable (fun p : Directions E × E =>
      ENNReal.ofReal |⟪J.indicator N p.2,p.1.val⟫|) := by
  have hc : Continuous (fun p : E × E => ENNReal.ofReal |⟪p.1,p.2⟫|) :=
    ENNReal.continuous_ofReal.comp (show Continuous (fun p : E × E => |⟪p.1,p.2⟫|) by fun_prop)
  exact hc.measurable.comp ((h.measurable_normal.comp measurable_snd).prodMk
    (measurable_subtypeVal.comp measurable_fst))

def CosineLaw (k : ℕ) (σ : Measure (Directions E)) : Prop :=
  ∀ n : E, ‖n‖ = 1 → (∫⁻ e, ENNReal.ofReal |⟪n,e.val⟫| ∂σ) = normalFactor k

theorem Tangent.crofton (h : Tangent J N) (hd : finrank ℝ E = k+1)
    {σ : Measure (Directions E)} [SFinite σ] (hs : CosineLaw k σ) :
    Measurable (counts J) ∧
    (∫⁻ e, counts J e ∂σ) = normalFactor k * surface k E J := by
  let := h.sfinite hd
  rw [tangent_formula h hd]
  refine ⟨(measurable_cosine h).lintegral_prod_right',?_⟩
  rw [lintegral_lintegral_swap (measurable_cosine h).aemeasurable,← setLIntegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem h.borel] with x hx
  simp_rw [indicator_of_mem hx]
  exact hs _ (h.unit x hx)

#print axioms Tangent.sfinite
#print axioms angular_factor
#print axioms tangent_formula
#print axioms measurable_cosine
#print axioms Tangent.crofton

end NonLocalLib.Kernel.Slicing
