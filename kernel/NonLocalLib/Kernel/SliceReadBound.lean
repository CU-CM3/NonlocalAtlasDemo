module
public import NonLocalLib.Kernel.SliceRetained
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded scalar reading preserves the limit and decreases every retained energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
variable {w : Body d → V} {z : ℕ → Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

def Projection.capRead (hM : 0 ≤ M) : Projection (Body d) V where
  read p := clip M (P.read p)
  meas := measurable_const.max (measurable_const.min P.meas)
  zero i := by rw [P.zero,clip_id (by simpa using hM)]
  lipschitz i x y := by
    refine le_trans ?_ (P.lipschitz i x y)
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact clip_dist _ _ _

theorem Projection.capRead_le (hM : 0 ≤ M) (i : Body d) (v : V) :
    ‖(P.capRead hM).read (i,v)‖ ≤ M := by
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem Projection.capRead_exact (hM : 0 ≤ M) (hw : ∀ x, ‖w x‖ ≤ M)
    (e : Body d → Body d) :
    (P.capRead hM).sectionAt e w = P.sectionAt e w := by
  funext p t
  exact clip_id ((Real.norm_eq_abs _).symm.trans_le ((P.bound p.1 _).trans (hw _)))

theorem Projection.cap_density (H : Potential f a b) (hM : 0 ≤ M) (he : 0 < ε)
    (hC : 0 ≤ C) (hJ : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t) {ξ : Body d}
    (hξ : ξ ∈ ball (0:Body d) 1) (x : Body d) :
    (P.capRead hM).density C J f ε w (ξ,x) ≤ P.density C J f ε w (ξ,x) := by
  have hj := hJ ‖ξ‖ ⟨norm_nonneg _,by simpa using hξ⟩
  simp only [density,capRead]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine H.mono (show 0 ≤ _ by positivity) (show 0 ≤ _ by positivity) ?_
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr (clip_dist _ _ _)) (by positivity)

theorem Projection.cap_paired (H : Potential f a b) (hM : 0 ≤ M) (he : 0 < ε)
    (hC : 0 ≤ C) (hJ : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t) :
    (P.capRead hM).paired U C J f ε w ≤ P.paired U C J f ε w := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hy : x+ε • ξ ∈ U
  · rw [indicator_of_mem hy,indicator_of_mem hy]
    exact P.cap_density H hM he hC hJ hξ x
  rw [indicator_of_notMem hy,indicator_of_notMem hy]

#print axioms Projection.capRead_le
#print axioms Projection.capRead_exact
#print axioms Projection.cap_density
#print axioms Projection.cap_paired

end NonLocalLib.Kernel.SliceLimit
