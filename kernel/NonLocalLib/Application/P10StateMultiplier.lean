module

public import NonLocalLib.Application.P10StateDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded coefficients with a vanishing diagonal error
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {Ω : Set X} [IsFiniteMeasure (m.restrict Ω)] {ε : ℕ → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => m.restrict Ω

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]
  {S : Scales Ω Y}


/-- This includes the spatially varying weighted volume, the material
moduli and the diagonal losses of the long and short interactions. -/
structure Multiplier (m : Measure X) (S : Scales Ω Y) where
  a : ℕ → X → ℝ
  b : X → C(Y,ℝ)
  am : ∀ n, StronglyMeasurable (a n)
  bm : StronglyMeasurable b
  cap : ℝ
  pos : 0 ≤ cap
  bound : ∀ n, ∀ᵐ x ∂m.restrict Ω, ‖a n x‖ ≤ cap
  regular : ∀ᵐ x ∂m.restrict Ω, ‖b x‖ ≤ cap
  error : ∀ᵐ x ∂m.restrict Ω, Tendsto (fun n => a n x - b x (S.P.phase (S.e n) x))
    atTop (𝓝 0)

namespace Multiplier
variable (M : Multiplier m S)

def physical (n : ℕ) := times μ (M.a n) (M.am n) M.pos (M.bound n)
def cell := times μ M.b M.bm M.pos M.regular

omit [m.IsAddHaarMeasure] [FiniteDimensional ℝ X] [IsFiniteMeasure (m.restrict Ω)]
    [MeasurableSpace Y] [BorelSpace Y] [IsTopologicalAddGroup Y] in
theorem strong (hp : p ≠ ∞) (u : Lp C(Y,ℝ) p μ) :
    Tendsto (fun n => (M.physical n).applyLp (reconstruct μ S.P (S.e n) u) -
      reconstruct μ S.P (S.e n) (M.cell.applyLp u)) atTop (𝓝 0) := by
  let r := fun n => reconstruct μ S.P (S.e n) (p := p)
  let d := fun n => (M.physical n).applyLp (r n u) - r n (M.cell.applyLp u)
  let y := fun n x => S.P.phase (S.e n) x
  have he (n) : ⇑(d n) =ᵐ[μ] fun x =>
      (M.a n x - M.b x (y n x)) * u x (y n x) := by
    filter_upwards [Lp.coeFn_sub ((M.physical n).applyLp (r n u)) (r n (M.cell.applyLp u)),
      (M.physical n).coe (r n u), reconstruct_coe μ S.P (S.e n) u,
      reconstruct_coe μ S.P (S.e n) (M.cell.applyLp u), M.cell.coe u] with x hs ha hu hv hb
    change (r n u) x = _ at hu
    change r n (M.cell.applyLp u) x = _ at hv
    dsimp only [d]
    rw [hs,Pi.sub_apply,ha,hu,hv,hb,sub_mul]
    rfl
  apply dominated (U := d) hp ((Lp.memLp u).norm.const_smul (M.cap + M.cap))
  · intro n
    filter_upwards [he n,M.bound n,M.regular] with x h hx hy
    rw [h,norm_mul,Pi.smul_apply,smul_eq_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add hx
      (((M.b x).norm_coe_le_norm _).trans hy))) ((u x).norm_coe_le_norm _)
        (norm_nonneg _) (add_nonneg M.pos M.pos)
  · filter_upwards [ae_all_iff.mpr he,M.error] with x h hx
    apply squeeze_zero_norm _ (show Tendsto
      (fun n => ‖M.a n x - M.b x (y n x)‖ * ‖u x‖) atTop (𝓝 0) from by
        simpa only [norm_zero,zero_mul] using hx.norm.mul_const ‖u x‖)
    intro n
    rw [h,norm_mul]
    exact mul_le_mul_of_nonneg_left ((u x).norm_coe_le_norm _) (norm_nonneg _)

variable (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]

def action (hp : p ≠ ∞) : Consistent (S.bridge m ν hp) where
  micro n := (M.physical n).applyLp
  regular := M.cell.applyLp
  uniform := ⟨M.cap,fun n => (M.physical n).boundLp p⟩
  strong := M.strong hp

def entry (hp : p ≠ ∞) (hq : q ≠ ∞) : Entry (S.pairing m ν hp hq) where
  direct := M.action ν hp
  dual := M.action ν hq
  adjoint n := mul_adjoint (M.am n) M.pos (M.bound n)

def periodic (m : Measure X) (S : Scales Ω Y) (g : C(Y,ℝ)) : Multiplier m S where
  a n x := g (S.P.phase (S.e n) x)
  b _ := g
  am n := (g.continuous.comp (S.P.phase_cont (S.e n))).stronglyMeasurable
  bm := stronglyMeasurable_const
  cap := ‖g‖
  pos := norm_nonneg _
  bound _ := Eventually.of_forall fun _ => g.norm_coe_le_norm _
  regular := Eventually.of_forall fun _ => le_rfl
  error := Eventually.of_forall fun _ => by simp

end Multiplier

end NonLocalLib.Application.P10.Periodic.State
