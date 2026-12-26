module

public import NonLocalLib.Application.F5StationaryFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a positive functional on smooth scalar weights

The variation of a set is localized using a sequence of test fields
approaching its perimeter. Convex combinations show that the local
fluxes are Cauchy, without any regularity assumption on the boundary.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

namespace Approx

variable (m : Approx b Ω E)

def localized (m : Approx b Ω E) (f : X → ℝ) (i : ℕ) := flux b E (f • m.seq i)

def area (m : Approx b Ω E) (f : X → ℝ) := limUnder atTop (m.localized f)

theorem localized_le (hf : ContDiff ℝ 1 f) (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1)
    (i j : ℕ) :
    m.localized f i - m.localized f j ≤ m.total - flux b E (m.seq j) := by
  let V := f • m.seq i
  let W := f • m.seq j
  have hv : Regular Ω V := (m.fields i).regular.smul hf
  have hw : Regular Ω W := (m.fields j).regular.smul hf
  have hh : Regular Ω (V + (-W) + m.seq j) := (hv.add hw.neg).add (m.fields j).regular
  have hb : ∀ z, ‖(V+(-W)+m.seq j) z‖ ≤ 1 := by
    intro z
    have he : (V+(-W)+m.seq j) z = f z • m.seq i z + (1-f z) • m.seq j z := by
      change f z • m.seq i z + -(f z • m.seq j z) + m.seq j z = _
      module
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul_of_nonneg (h0 z),norm_smul_of_nonneg (sub_nonneg.mpr (h1 z))]
    linarith [mul_le_mul_of_nonneg_left ((m.fields i).bound z) (h0 z),
      mul_le_mul_of_nonneg_left ((m.fields j).bound z) (sub_nonneg.mpr (h1 z))]
  have ha : flux b E (V+(-W)+m.seq j) ≤ m.total := m.bound _ (hh.field hb)
  rw [(hv.add hw.neg).flux_add (m.fields j).regular,hv.flux_add hw.neg,flux_neg] at ha
  change flux b E V - flux b E W ≤ _
  linarith

theorem local_limit (hf : ContDiff ℝ 1 f) (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1) :
    Tendsto (m.localized f) atTop (𝓝 (m.area f)) := by
  have hc : CauchySeq (m.localized f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (m.limit.eventually (lt_mem_nhds
      (sub_lt_self m.total hε)))
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [m.localized_le hf h0 h1 i j,m.localized_le hf h0 h1 j i,
      hN i hi,hN j hj]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

theorem localized_add (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : ℕ) :
    m.localized (f+g) i = m.localized f i + m.localized g i := by
  simp only [localized,add_smul]
  exact ((m.fields i).regular.smul hf).flux_add ((m.fields i).regular.smul hg) _ _

theorem localized_const (c : ℝ) (i : ℕ) :
    m.localized (fun _ => c) i = c * flux b E (m.seq i) :=
  (m.fields i).regular.flux_const _ _ _

theorem localized_scale (hf : ContDiff ℝ 1 f) (c : ℝ) (i : ℕ) :
    m.localized (c • f) i = c * m.localized f i := by
  unfold localized
  rw [smul_assoc]
  exact ((m.fields i).regular.smul hf).flux_const _ _ _

end Approx

structure WeightFn (f : X → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  bound : ∃ C > (0:ℝ), ∀ z, |f z| ≤ C

theorem weight_const (n : ℕ) (c : ℝ) : WeightFn (fun _ : Space n => c) :=
  ⟨contDiff_const,|c|+1,by positivity,fun _ => by linarith⟩

theorem weight_compact (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    WeightFn f := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf.continuous
  refine ⟨hf,max B 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro z
  rw [← Real.norm_eq_abs]
  exact (hB _).trans (le_max_left _ _)

theorem WeightFn.add (hf : WeightFn f) (hg : WeightFn g) : WeightFn (f+g) := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  obtain ⟨D,hD,hg'⟩ := hg.bound
  exact ⟨hf.smooth.add hg.smooth,C+D,add_pos hC hD,fun z =>
    (abs_add_le _ _).trans (add_le_add (hf' z) (hg' z))⟩

theorem WeightFn.scale (hf : WeightFn f) (c : ℝ) : WeightFn (c • f) := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  refine ⟨contDiff_const.smul hf.smooth,|c| * C+1,by positivity,fun z => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  linarith [mul_le_mul_of_nonneg_left (hf' z) (abs_nonneg c)]

theorem WeightFn.sub (hf : WeightFn f) (hg : WeightFn g) : WeightFn (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

namespace Approx

variable (m : Approx b Ω E)

theorem area_limit (hf : WeightFn f) :
    Tendsto (m.localized f) atTop (𝓝 (m.area f)) := by
  obtain ⟨C,hC,hb⟩ := hf.bound
  let u : X → ℝ := f + fun _ => C
  let q := (2*C)⁻¹ • u
  have hq : ContDiff ℝ 1 q := contDiff_const.smul (hf.smooth.add contDiff_const)
  have hq' (z : X) : q z ∈ Icc (0:ℝ) 1 := by
    have hh := abs_le.mp (hb z)
    change (2*C)⁻¹*(f z + C) ∈ Icc (0:ℝ) 1
    exact ⟨mul_nonneg (by positivity) (by linarith),
      (inv_mul_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hg := m.local_limit hq (fun z => (hq' z).1) (fun z => (hq' z).2)
  apply tendsto_nhds_limUnder
  refine ⟨_,((hg.const_mul (2*C)).sub (m.limit.const_mul C)).congr' ?_⟩
  filter_upwards with i
  unfold q u
  rw [m.localized_scale (f := f + fun _ => C) (hf.smooth.add contDiff_const),mul_inv_cancel_left₀ (by positivity),
    m.localized_add (g := fun _ => C) hf.smooth contDiff_const,m.localized_const,add_sub_cancel_right]

theorem area_const (c : ℝ) : m.area (fun _ => c) = c * m.total := by
  exact tendsto_nhds_unique (m.area_limit (weight_const n c)) (m.limit.const_mul c |>.congr'
    (Eventually.of_forall fun i => (m.localized_const c i).symm))

theorem area_scale (hf : WeightFn f) (c : ℝ) : m.area (c • f) = c * m.area f :=
  tendsto_nhds_unique (m.area_limit (hf.scale c))
    (((m.area_limit hf).const_mul c).congr' (Eventually.of_forall
      fun i => (m.localized_scale hf.smooth c i).symm))

theorem area_add (hf : WeightFn f) (hg : WeightFn g) : m.area (f+g) = m.area f + m.area g :=
  tendsto_nhds_unique (m.area_limit (hf.add hg))
    (((m.area_limit hf).add (m.area_limit hg)).congr' (Eventually.of_forall
      fun i => (m.localized_add hf.smooth hg.smooth i).symm))

theorem area_sub (hf : WeightFn f) (hg : WeightFn g) : m.area (f-g) = m.area f - m.area g := by
  rw [show f-g = f + (-1:ℝ) • g by simp [sub_eq_add_neg],
    m.area_add hf (hg.scale _),m.area_scale hg]
  ring

#print axioms area_limit

end Approx

end NonLocalLib.Application.F5.ClassicalArea
