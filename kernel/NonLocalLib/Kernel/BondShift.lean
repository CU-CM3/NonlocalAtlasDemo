module
public import NonLocalLib.Kernel.StressChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation along a measured bond and finite chain averages
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U D : Set (Body d)} {q x ξ : Body d} {δ : ℕ → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w u : Body d → V} {z : ℕ → Body d → V}
variable {μ : Measure (Body d)} (P : Projection (Body d) V)

abbrev Pair (d : ℕ) := Body d × Body d

def step (t : ℝ) : Pair d ≃ᵐ Pair d where
  toFun z := (z.1,z.2+t • z.1)
  invFun z := (z.1,z.2-t • z.1)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add ((measurable_const (a := t)).smul measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub ((measurable_const (a := t)).smul measurable_fst))

theorem step_preserves (μ : Measure (Body d)) [SFinite μ] (t : ℝ) :
    MeasurePreserving (step t) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).skew_product (g := fun ξ x => x + t • ξ)
    (measurable_snd.add ((measurable_const (a := t)).smul measurable_fst))
    (.of_forall fun ξ => (measurePreserving_add_right volume (t • ξ)).map_eq)

def chainAverage (m : ℕ) (ε : ℝ) (F : Pair d → ℝ) (z : Pair d) :=
  blend m (fun i => F (step (i*ε) z))

theorem chain_meas {F : Pair d → ℝ} (h : Measurable F) (m : ℕ) (ε : ℝ) :
    Measurable (chainAverage m ε F) := by
  unfold chainAverage blend
  exact (Finset.measurable_fun_sum _ fun i _ => h.comp (step _).measurable).div_const _

theorem chain_integral [SFinite μ] {F : Pair d → ℝ} (h : Integrable F (μ.prod volume))
    (hm : 0 < m) (ε : ℝ) :
    Integrable (chainAverage m ε F) (μ.prod volume) ∧
    (∫ z, chainAverage m ε F z ∂μ.prod volume) = ∫ z, F z ∂μ.prod volume := by
  have hi (i : ℕ) (_ : i ∈ Finset.range m) :
      Integrable (fun z => F (step (i*ε) z)) (μ.prod volume) :=
    (step_preserves μ _).integrable_comp_of_integrable h
  unfold chainAverage blend
  refine ⟨(integrable_finsetSum _ hi).div_const _,?_⟩
  rw [integral_div, integral_finsetSum _ hi]
  simp_rw [(step_preserves μ _).integral_comp' F]
  rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

#print axioms step_preserves
#print axioms chain_meas
#print axioms chain_integral

end NonLocalLib.Kernel.BondPassage
