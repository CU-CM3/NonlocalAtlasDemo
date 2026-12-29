module
public import NonLocalLib.Kernel.SliceCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-dimensional increments on a set of allowed starting points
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

variable {D : Set ℝ} {u : ℝ → ℝ} {s : ℝ}

open scoped Classical in
def copyBack (D : Set ℝ) (s : ℝ) (u : ℝ → ℝ) :=
  D.piecewise u (fun t => u (t-s))

def starts (D : Set ℝ) (s : ℝ) := D ∩ (fun t => t+s) ⁻¹' D

theorem copyBack_meas (hD : MeasurableSet D) (s : ℝ) (hu : Measurable u) :
    Measurable (copyBack D s u) :=
  hu.piecewise hD (hu.comp (measurable_id.sub_const _))

theorem copyBack_mem {t : ℝ} (ht : t ∈ D) (s : ℝ) (u : ℝ → ℝ) :
    copyBack D s u t = u t := by simp [copyBack,ht]

theorem copyBack_exit {t : ℝ} (ht : t+s ∉ D) (u : ℝ → ℝ) :
    copyBack D s u (t+s) = u t := by simp [copyBack,ht]

theorem starts_open (hD : IsOpen D) (s : ℝ) : IsOpen (starts D s) :=
  hD.inter (hD.preimage (by fun_prop))

theorem copyBack_action (H : Potential f a b) (hD : IsOpen D) (s : ℝ) (u : ℝ → ℝ) :
    action D f s (copyBack D s u) = action (starts D s) f s u := by
  rw [action,action,← integral_indicator hD.measurableSet,
    ← integral_indicator (starts_open hD s).measurableSet]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ D
  · rw [indicator_of_mem ht,rate,copyBack_mem ht]
    by_cases hs : t+s ∈ D
    · rw [indicator_of_mem (show t ∈ starts D s from ⟨ht,hs⟩),copyBack_mem hs]; rfl
    rw [indicator_of_notMem (show t ∉ starts D s from fun h => hs h.2),copyBack_exit hs]
    simp [H.origin]
  rw [indicator_of_notMem ht,indicator_of_notMem (show t ∉ starts D s from fun h => ht h.1)]

theorem retained_interval (H : Potential f a b) (ht : ∀ t ≥ 0, f t ≤ a*t)
    (hD : IsOpen D) (hc : D.OrdConnected) {A B : ℝ} (hb : D ⊆ Ioo A B)
    (hm : Measurable u) (hu : IntegrableOn u D) (hs : 0 < s) :
    ENNReal.ofReal (action D f s (copyBack D s u)) ≤ griffith D a b u := by
  rw [copyBack_action H hD,griffith]
  apply le_iInf
  intro R
  refine ENNReal.ofReal_le_ofReal (upper_on_larger R H ht (starts_open hD _) hD
    (fun _ h => hb h.1) hm hu hs ?_)
  exact fun _ hx => .inr (hc.out hx.1 hx.2)

#print axioms copyBack_meas
#print axioms copyBack_mem
#print axioms copyBack_exit
#print axioms starts_open
#print axioms copyBack_action
#print axioms retained_interval

end NonLocalLib.Kernel.SliceLimit
