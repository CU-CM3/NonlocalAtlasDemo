module

public import NonLocalLib.Application.N2CellShift
public import NonLocalLib.Application.N2FirstMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

/-- A shape regular convex partition, up to null sets. Cells may be
open interiors and may have very different sizes. d is an individual
diameter bound and r is the radius of an inscribed ball. -/
structure Cells (Ω : Set E) (L h : ℝ) where
  count : ℕ
  cell : Fin count → Set E
  center : Fin count → E
  d : Fin count → ℝ
  r : Fin count → ℝ
  measurable : ∀ i, MeasurableSet (cell i)
  convex : ∀ i, Convex ℝ (cell i)
  inside : ∀ i, cell i ⊆ Ω
  apart : Pairwise fun i j => Disjoint (cell i) (cell j)
  cover : ∀ᵐ x ∂volume, x ∈ Ω → ∃ i, x ∈ cell i
  inball : ∀ i, ball (center i) (r i) ⊆ cell i
  positive : ∀ i, 0 < r i
  diameter : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, dist x y ≤ d i
  size : ∀ i, d i ≤ h
  shape : ∀ i, d i ≤ L * r i

namespace Cells

variable {L h : ℝ} (M : Cells Ω L h)

omit [Nontrivial E] in
section

def constant (q : Fin M.count → ℝ) (x : E) :=
  ∑ i, (M.cell i).indicator (fun _ => q i) x

def sample (v : E → ℝ) := M.constant (fun i => v (M.center i))

theorem constant_on (q : Fin M.count → ℝ) {x : E} (i) (hx : x ∈ M.cell i) :
    M.constant q x = q i := by
  rw [constant, Finset.sum_eq_single i]
  · rw [indicator_of_mem hx]
  · intro j _ hj
    exact indicator_of_notMem (show x ∉ M.cell j from
      fun hy => Set.disjoint_left.mp (M.apart hj) hy hx) _
  · simp

theorem outside (q : Fin M.count → ℝ) (x : E) (hx : x ∉ Ω) : M.constant q x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact indicator_of_notMem (mt (@M.inside i x) hx) _

theorem flag_eq : M.constant (fun _ => 1) =ᵐ[volume] flag Ω := by
  filter_upwards [M.cover] with x hx
  by_cases h : x ∈ Ω
  · obtain ⟨i, hi⟩ := hx h
    rw [M.constant_on _ i hi, flag, indicator_of_mem h]
  · rw [M.outside _ _ h, flag, indicator_of_notMem h]

/-- The full space of constants per cell is contained in W. -/
def Conforming {μ : volume Ω ≠ ⊤}
    (W : Submodule ℝ (BondGraph.space univ Ω False μ k δ)) : Prop :=
  ∀ q, Represents W (M.constant q)

theorem sample_trial {μ : volume Ω ≠ ⊤}
    {W : Submodule ℝ (BondGraph.space univ Ω False μ k δ)} (s : MeasurableSet Ω)
    (p : Profile E k) (pos : 0 < δ) (full : M.Conforming W) (v : E → ℝ) :
    Trial Ω k δ (M.sample v) :=
  trial_of_represents s p pos
    (Finset.measurable_fun_sum Finset.univ fun i _ =>
      (measurable_const (a := v (M.center i))).indicator (M.measurable i))
    (M.outside _) (full _)

theorem flag_trial {μ : volume Ω ≠ ⊤}
    {W : Submodule ℝ (BondGraph.space univ Ω False μ k δ)} (s : MeasurableSet Ω)
    (p : Profile E k) (pos : 0 < δ) (full : M.Conforming W) :
    Trial Ω k δ (flag Ω) := by
  obtain ⟨x,e⟩ := full (fun _ => 1)
  exact trial_of_represents s p pos (measurable_const.indicator s)
    (fun x hx => indicator_of_notMem hx _) ⟨x, e.trans M.flag_eq⟩

def cost (z x : E) := ∑ i,
  ((M.cell i).indicator (fun _ => h * ‖z‖) x +
    (leaving (M.cell i) z).indicator (fun _ => M.d i ^ 2) x)

theorem base (i : Fin M.count) : M.center i ∈ M.cell i :=
  M.inball i (mem_ball_self (M.positive i))

theorem dpos (i : Fin M.count) : 0 ≤ M.d i :=
  dist_nonneg.trans (M.diameter i _ (M.base i) _ (M.base i))

theorem cost_nonneg (hp : 0 ≤ h) (z x : E) : 0 ≤ M.cost z x := by
  apply Finset.sum_nonneg
  exact fun i _ => add_nonneg
    (indicator_nonneg (fun _ _ => by positivity) _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)

theorem cost_cell (hp : 0 ≤ h) (z x : E) (i : Fin M.count) (hx : x ∈ M.cell i) :
    h * ‖z‖ + (leaving (M.cell i) z).indicator (fun _ => M.d i ^ 2) x ≤ M.cost z x := by
  unfold cost
  refine le_trans ?_ (Finset.single_le_sum (a := i) (fun j _ => add_nonneg
    (indicator_nonneg (fun _ _ => by positivity) _) (indicator_nonneg (fun _ _ => sq_nonneg _) _))
    (Finset.mem_univ i))
  rw [indicator_of_mem hx]


theorem cost_integral (μ : volume Ω ≠ ⊤) (hp : 0 ≤ h) (lp : 0 ≤ L) (z : E) :
    Integrable (M.cost z) ∧ (∫ x, M.cost z x) ≤
      (1 + 2 * (finrank ℝ E + 1 : ℝ) * L) * h * ‖z‖ * volume.real Ω := by
  let C := (1 + 2 * (finrank ℝ E + 1 : ℝ) * L) * h * ‖z‖
  have m (i : Fin M.count) : volume (M.cell i) ≠ ⊤ :=
    measure_ne_top_of_subset (M.inside i) μ
  have mf (i) : volume (leaving (M.cell i) z) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset (m i)
  have a i : Integrable ((M.cell i).indicator (fun _ => h * ‖z‖)) :=
    (integrableOn_const (m i)).integrable_indicator (M.measurable i)
  have b i : Integrable ((leaving (M.cell i) z).indicator (fun _ => M.d i ^ 2)) :=
    (integrableOn_const (mf i)).integrable_indicator (leaving_meas (M.measurable i) z)
  have ab i : Integrable (fun x => (M.cell i).indicator (fun _ => h * ‖z‖) x +
      (leaving (M.cell i) z).indicator (fun _ => M.d i ^ 2) x) := (a i).add (b i)
  constructor
  · exact integrable_finsetSum _ fun i _ => ab i
  · unfold cost
    rw [integral_finsetSum _ (fun i _ => ab i)]
    calc
      _ ≤ ∑ i, C * volume.real (M.cell i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_add (a i) (b i), integral_indicator (M.measurable i),
          integral_indicator (leaving_meas (M.measurable i) z), setIntegral_const,
          setIntegral_const, smul_eq_mul, smul_eq_mul]
        have bound := leaving_bound (M.measurable i) (m i) (M.convex i) (M.inball i)
          (M.positive i) hp lp (M.dpos i) (M.size i) (M.shape i) z
        unfold C
        linarith only [bound]
      _ ≤ C * volume.real Ω := by
        rw [← Finset.mul_sum, ← measureReal_iUnion_fintype M.apart M.measurable m]
        exact mul_le_mul_of_nonneg_left (measureReal_mono (iUnion_subset M.inside) μ)
          (by unfold C; positivity)

variable {B : ℝ}

/-- Cellwise constants are obtained by sampling a smooth test at the
inball centers. For a bond leaving the cell only its diameter matters. -/
theorem sample_edge (hp : 0 ≤ h) (lip : ∀ x y, |v x - v y| ≤ B * dist x y)
    (off : ∀ x ∉ Ω, v x = 0) (x z : E) (hx : x ∈ Ω → ∃ i, x ∈ M.cell i)
    (out : ∀ i, x ∈ M.cell i → x + z ∉ M.cell i) :
    (v x - M.sample v x) ^ 2 ≤ B ^ 2 * M.cost z x := by
  by_cases inside : x ∈ Ω
  · obtain ⟨i, hi⟩ := hx inside
    rw [sample, M.constant_on _ i hi]
    have hd := M.diameter i _ hi _ (M.base i)
    have a := pow_le_pow_left₀ (abs_nonneg _) (lip x (M.center i)) 2
    rw [sq_abs, mul_pow] at a
    have b := M.cost_cell hp z x i hi
    rw [indicator_of_mem (show x ∈ leaving (M.cell i) z from ⟨hi,out i hi⟩)] at b
    exact a.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ dist_nonneg hd 2).trans
        (le_trans (le_add_of_nonneg_left (mul_nonneg hp (norm_nonneg z))) b)) (sq_nonneg _))
  · rw [off x inside, sample, M.outside _ _ inside, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (M.cost_nonneg hp _ _)

theorem sample_increment (hp : 0 ≤ h) (lip : ∀ x y, |v x - v y| ≤ B * dist x y)
    (off : ∀ x ∉ Ω, v x = 0) (z : E) :
    ∀ᵐ x ∂volume, increment univ (v - M.sample v) z x ^ 2 ≤
      2 * B ^ 2 * (M.cost z x + M.cost (-z) (x+z)) := by
  filter_upwards [M.cover, (measurePreserving_add_right volume z).quasiMeasurePreserving.ae
    M.cover] with x hx hy
  simp only [increment, mem_univ, and_self, ↓reduceIte, Pi.sub_apply]
  have cx := M.cost_nonneg hp z x
  have cy := M.cost_nonneg hp (-z) (x+z)
  by_cases same : ∃ i, x ∈ M.cell i ∧ x+z ∈ M.cell i
  · obtain ⟨i, hi, hj⟩ := same
    rw [sample, M.constant_on _ i hi, M.constant_on _ i hj, sub_sub_sub_cancel_right]
    have a := pow_le_pow_left₀ (abs_nonneg _) (lip (x+z) x) 2
    rw [sq_abs, mul_pow] at a
    have h₁ := (M.diameter i _ hj _ hi).trans (M.size i)
    have h₂ := M.cost_cell hp z x i hi
    have h₃ : h * ‖z‖ ≤ M.cost z x :=
      (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => sq_nonneg _) _)).trans h₂
    apply a.trans
    rw [mul_comm 2, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [sq]
    refine (mul_le_mul_of_nonneg_right h₁ dist_nonneg).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith only [cx,cy,h₃]
  · push Not at same
    have p := M.sample_edge hp lip off x z hx same
    have q := M.sample_edge hp lip off (x+z) (-z) hy
      (fun i h₁ h₂ => same i (by simpa using h₂) h₁)
    linarith only [p,q,sq_nonneg ((v (x+z)-M.sample v (x+z)) + (v x-M.sample v x))]

theorem sample_shift (μ : volume Ω ≠ ⊤) (hp : 0 ≤ h) (lp : 0 ≤ L)
    (sq : Square (v - M.sample v)) (lip : ∀ x y, |v x - v y| ≤ B * dist x y)
    (off : ∀ x ∉ Ω, v x = 0) (z : E) :
    shift univ (v - M.sample v) z ≤
      (4 * B ^ 2 * (1 + 2 * (finrank ℝ E + 1 : ℝ) * L) * volume.real Ω) * h * ‖z‖ := by
  obtain ⟨a, ba⟩ := M.cost_integral μ hp lp z
  obtain ⟨b, bb⟩ := M.cost_integral μ hp lp (-z)
  have ab : Integrable (fun x => M.cost z x + M.cost (-z) (x+z)) := a.add (b.comp_add_right z)
  have est := integral_mono_ae (sq.integrable MeasurableSet.univ z)
    (ab.const_mul (2 * B ^ 2)) (M.sample_increment hp lip off z)
  rw [integral_const_mul, integral_add a (b.comp_add_right z), integral_add_right_eq_self] at est
  rw [norm_neg] at bb
  refine est.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add ba bb) (by positivity : 0 ≤ 2 * B ^ 2)).trans_eq ?_
  ring

#print axioms sample_shift

end

end Cells

end NonLocalLib.Application.N2
