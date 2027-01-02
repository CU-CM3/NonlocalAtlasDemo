module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierFactors
public import NonLocalLib.Application.G8PowerBarrierScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# G8 · absorption for the full subcritical exponent range
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

variable {b B : ℝ} {η : ℝ → ℝ} {f : Vec d → ℝ}

theorem main_term (hx : dist x o = r) (hr : 0 < r) (p α β : ℝ) :
    let a := axis o x r
    r^2 * Debias.limit (weighted o p r α x) (f x)
      (slope a r (-α)) (fun _ => 0) (slope a r β) (shape a r β) =
      -(f x*β*margin d α β p r) := by
  intro a
  have ha : ‖a‖ = 1 := unit hx hr
  rw [Debias.limit,diag ha,pair ha,central hx hr]
  simp only [zero_mul,Finset.sum_const_zero,mul_zero,add_zero]
  unfold margin
  field_simp
  ring

theorem absorption (ha : 0 ≤ α) (hb : 0 < β) (he : β < α + 2 - d)
    (hm : 0 < b) (o' : Fin d) (hη : 0 < moment η o') (p K A F D C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/16 ∧
      ∀ r s : ℝ, 0 < r → r ≤ δ → 0 < s → s ≤ δ →
        0 < margin d α β p r ∧
        scaled d K A F D C r s < moment η o' * (b*β*margin d α β p r) := by
  let L := fun u : ℝ × ℝ => scaled d K A F D C u.1 u.2
  let M := fun u : ℝ × ℝ => margin d α β p u.1
  have hL : Continuous L := by unfold L scaled; fun_prop
  have hM : Continuous M := by
    have hw : Continuous (fun u : ℝ × ℝ => (u.1/p)^α) :=
      (continuous_fst.div_const p).rpow_const fun _ => .inr ha
    unfold M margin
    exact continuous_const.sub ((continuous_const.add hw).mul continuous_const)
  have hm' : 0 < M 0 := margin_pos ha he p
  have hz : L 0 < moment η o' * (b*β*M 0) := by
    have h0 : L 0 = 0 := by simp [L,scaled]
    rw [h0]
    positivity
  have hu : {u | 0 < M u ∧ L u < moment η o' * (b*β*M u)} ∈ 𝓝 0 :=
    inter_mem (isOpen_lt continuous_const hM |>.mem_nhds hm')
      ((isOpen_lt hL (continuous_const.mul (continuous_const.mul hM))).mem_nhds hz)
  obtain ⟨t,ht,hs⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min (t/2) (1/16),by positivity,min_le_right _ _,?_⟩
  intro r s hr hr' hs' hs''
  apply hs (a := (r,s))
  rw [mem_ball,Prod.dist_eq]
  simp only [Prod.fst_zero,Prod.snd_zero,dist_zero_right,Real.norm_eq_abs,
    abs_of_pos hr,abs_of_pos hs',max_lt_iff]
  constructor <;> linarith [(le_min_iff.mp hr').1,(le_min_iff.mp hs'').1]

end NonLocalLib.Application.G8.PowerBarrier
