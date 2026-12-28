module

public import NonLocalLib.Application.P18SectionsProfiles
public import NonLocalLib.Application.P18SectionsFibers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A countable detection rule for one-sided jumps in spacetime
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

variable {u : ℝ → State} {f : State} {d v z w : Plane} {a b : ℝ}

def freeze (u : ℝ → State) (T t : ℝ) := u (max 0 (min T t))

theorem frozen (hu : ContinuousOn u (Icc 0 T)) (ht : 0 ≤ T) : Continuous (freeze u T) := by
  apply hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
  exact fun t => ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩

theorem freeze_eq (u : ℝ → State) (ht : t ∈ Icc 0 T) : freeze u T t = u t := by
  rw [freeze,min_eq_right ht.2,max_eq_right ht.1]

theorem samples (hu : Continuous u) (b : Plane) (r : ℝ) :
    Continuous fun z : ℝ × Plane => sample (u z.1) (z.2+b) r := by
  simp_rw [sample_eq]
  exact (((disk_continuous r).comp (continuous_snd.add continuous_const)).inner
    (hu.comp continuous_fst)).div_const _

theorem delta_cont (hu : Continuous u) (d : Plane) (r : ℝ) :
    Continuous fun z : ℝ × Plane => delta (u z.1) z.2 d r :=
  (samples hu ((2*r) • d) r).sub (samples hu ((2*r) • -d) r)

def radius (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem shrinking : Tendsto radius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall radius_pos⟩

def detects (u : ℝ → State) (D : Set Plane) : Set (ℝ × Plane) :=
  ⋃ (i : Fin 2) (k : ℕ) (m : ℕ), (Prod.snd ⁻¹' D) ∩
    ⋂ (n : ℕ) (_ : m ≤ n), {z | radius k ≤ |delta (u z.1) z.2 (axes i) (radius n)|}

theorem detected_sigma (hu : Continuous u) (hd : IsOpen D) :
    IsSigmaCompact (detects u D) := by
  apply isSigmaCompact_iUnion
  intro i
  apply isSigmaCompact_iUnion
  intro k
  apply isSigmaCompact_iUnion
  intro m
  obtain ⟨K,hK,h⟩ := sigma_open (ho := hd.preimage
    (continuous_snd : Continuous (Prod.snd : ℝ × Plane → Plane)))
  rw [← h,iUnion_inter]
  apply isSigmaCompact_iUnion
  intro n
  exact ((hK n).inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (delta_cont hu _ _).abs)).isSigmaCompact

theorem detected_iff : (t,x) ∈ detects u D ↔ x ∈ D ∧
    ∃ (i : Fin 2) (k : ℕ), ∀ᶠ n in atTop, radius k ≤ |delta (u t) x (axes i) (radius n)| := by
  simp only [detects,mem_iUnion,mem_inter_iff,mem_preimage,mem_iInter,mem_ofPred_eq,
    eventually_atTop]
  constructor
  · rintro ⟨i,k,m,h,hv⟩
    exact ⟨h,i,k,m,hv⟩
  rintro ⟨h,i,k,m,hv⟩
  exact ⟨i,k,m,h,hv⟩

end NonLocalLib.Application.P18.Sections
