module
public import NonLocalLib.Kernel.FullBase
public import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A transverse integrable envelope on a finite height box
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

variable {a b t : ℝ} {v : E → ℝ} {G : Screen e → ℝ} {z : Screen e}

theorem box_average (he : ‖e‖ = 1) (hg : IntegrableOn G (closedBall z r)) (t : ℝ)
    (hr : 0 < r) :
    IntegrableOn (fun x => G (screenMap e x)) (screenBox e z t r) ∧
    (∫ x in screenBox e z t r, G (screenMap e x)) =
      2*r * ∫ y in closedBall z r, G y := by
  let V := Ioo (t-r) (t+r)
  have hp : frame he ⁻¹' screenBox e z t r = V ×ˢ closedBall z r := by
    ext ⟨u,y⟩
    simp only [mem_preimage,screenBox,mem_ofPred_eq,frame_apply,height he,screen_point,mem_prod,V]
  have hm := (frame_volume he).restrict_preimage_emb (frame he).measurableEmbedding (screenBox e z t r)
  rw [hp,← Measure.prod_restrict] at hm
  have hh : (fun x => G (screenMap e x)) ∘ (frame he) = fun q => G q.2 := by
    ext ⟨u,y⟩
    simp only [Function.comp_apply,frame_apply,screen_point]
  have hV : volume V < ∞ := by unfold V; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hV.ne
  constructor
  · apply (hm.integrable_comp_emb (frame he).measurableEmbedding).mp
    rw [hh]
    exact hg.comp_snd _
  rw [← hm.integral_comp (frame he).measurableEmbedding (fun x => G (screenMap e x))]
  change (∫ q, ((fun x => G (screenMap e x)) ∘ frame he) q ∂_) = _
  rw [hh,integral_fun_snd,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
  simp only [V,Real.volume_Ioo,show t+r-(t-r) = 2*r by ring,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)]

#print axioms box_average

end NonLocalLib.Kernel.Slicing
