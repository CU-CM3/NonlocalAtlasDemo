module

public import NonLocalLib.Application.I6FifthSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity of the face moments in the value-gradient norm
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def onCell (T : Board d h C N ι σ) (i : ι) {f : Plane d → G} (hf : Continuous f) :=
  ((mem_base T hf).indicator (compact_piece T i).measurableSet.nullMeasurableSet).toLp _

theorem inner_cell (T : Board d h C N ι σ) (i : ι) {f g : Plane d → G}
    (hf : Continuous f) (hg : Continuous g) :
    ⟪onCell T i hf,readField T hg⟫ = ∫ x in piece T i, ⟪f x,g x⟫ := by
  have hc : ⇑(onCell T i hf) =ᵐ[baseVol T] (piece T i).indicator f :=
    ((mem_base T hf).indicator (compact_piece T i).measurableSet.nullMeasurableSet).coeFn_toLp
  rw [L2.inner_def,← baseVol_piece,← integral_indicator (compact_piece T i).measurableSet]
  apply integral_congr_ae
  filter_upwards [hc,read_ae T hg] with x hv hw
  rw [hv,hw]
  by_cases hx : x ∈ piece T i <;> simp [hx]

variable {i : ι} {v : Plane d}

def functional (T : Board d h C N ι σ) (i : ι) (M : Moment (T.K i) C v)
    (u : PairSpace T) : ℝ := (volume.real (piece T i))⁻¹ *
      (⟪onCell T i M.ca,u.1⟫ + ⟪onCell T i M.cb,u.2⟫)

theorem functional_cont (T : Board d h C N ι σ) (i : ι) (M : Moment (T.K i) C v) :
    Continuous (functional T i M) :=
  continuous_const.mul ((continuous_const.inner continuous_fst).add
    (continuous_const.inner continuous_snd))

theorem Physical.functional_eval (P : Physical T A ρ) (i : ι) (M : Moment (T.K i) C v)
    (f : Field d) : functional T i M (smoothPair T f) = M.eval f := by
  rw [functional,smoothPair,inner_cell,inner_cell,Moment.eval,Region.avg,smul_eq_mul,
    ← integral_add (M.ca.inner f.cont |>.continuousOn.integrableOn_compact (compact_piece T i))
      (M.cb.inner f.cgrad |>.continuousOn.integrableOn_compact (compact_piece T i))]
  apply congrArg ((volume.real (piece T i))⁻¹ * ·)
  apply setIntegral_congr_fun (compact_piece T i).measurableSet
  intro x hx
  change ⟪M.a x,f.u x⟫ + ⟪M.b x,f.grad x⟫ =
    M.a x * f.u ((T.K i).loc x) + ⟪M.b x,f.grad ((T.K i).loc x)⟫
  rw [P.local_id i hx,id_eq,Real.inner_apply,mul_comm]

#print axioms Physical.functional_eval

end NonLocalLib.Application.I6.Graded.Fifth
