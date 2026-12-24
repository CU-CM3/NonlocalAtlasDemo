module

public import NonLocalLib.Application.N3EnergyTranslation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Oscillation on a neighborhood up to a null set

A separate exceptional set for each displacement need
not be a common null set. A measure-preserving shear
and Fubini give the needed comparison for almost every
pair of points before a reference value is chosen.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {x d B ε M δ : ℝ} {v k F : ℝ → ℝ}

def SmallOscillation (v : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (U : Set ℝ), IsOpen U ∧ x ∈ U ∧
    ∀ᵐ y ∂volume, y ∈ U → dist (v y) c ≤ ε

theorem comparison_pairs (m : Measurable v)
    (le : ∀ h, |h| < d → ∀ᵐ y ∂volume, v (y+h)-v y ≤ ε+B*(y-x)^2) :
    ∀ᵐ y ∂volume, ∀ᵐ z ∂volume, |z-y| < d →
      v z-v y ≤ ε+B*(y-x)^2 ∧ v y-v z ≤ ε+B*(z-x)^2 := by
  let W := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let P (t : ℝ × ℝ) := d ≤ |t.2-t.1| ∨ v t.2 - v t.1 ≤ ε+B*(t.1-x)^2
  have mp : MeasurableSet {t | P t} :=
    (measurableSet_le (show Measurable (fun _ : ℝ × ℝ => d) from measurable_const)
      (show Measurable (fun t : ℝ × ℝ => |t.2-t.1|) by fun_prop)).union
      (measurableSet_le (show Measurable (fun t : ℝ × ℝ => v t.2-v t.1) by fun_prop)
        (by fun_prop : Measurable (fun t : ℝ × ℝ => ε+B*(t.1-x)^2)))
  have ht : MeasurePreserving (fun t : ℝ × ℝ => (t.2,t.2+t.1)) W W :=
    measurePreserving_prod_add_swap volume volume
  have a : ∀ᵐ t ∂W, P t := by
    rw [← ht.map_eq,ae_map_iff ht.measurable.aemeasurable mp]
    apply (Measure.ae_prod_iff_ae_ae (ht.measurable mp)).mpr
    filter_upwards with h
    by_cases hh : |h| < d
    · filter_upwards [le h hh] with y hy
      exact Or.inr hy
    filter_upwards with y
    exact Or.inl (by simpa only [add_sub_cancel_left] using le_of_not_gt hh)
  have b : ∀ᵐ t ∂W, P t.swap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae a
  filter_upwards [Measure.ae_ae_of_ae_prod a,Measure.ae_ae_of_ae_prod b] with y hy hy'
  filter_upwards [hy,hy'] with z hz hz'
  intro h
  have h' : |y-z| < d := by rw [abs_sub_comm];exact h
  exact ⟨hz.resolve_left h.not_ge,hz'.resolve_left h'.not_ge⟩

theorem oscillation (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : δ ∈ Ioc (0:ℝ) 1) (sol : WeakEquation δ k v F)
    (cont : ContinuousOn F J) (bound : ∃ C : ℝ, ∀ y ∈ J, |F y| ≤ C)
    (hv : ∀ y, |v y| ≤ M) (hx : x ∈ J) : SmallOscillation v x := by
  intro ε he
  obtain ⟨d,B,hd',_,b⟩ := translation_upper p mono hd sol cont bound hv hx (half_pos he)
  have h := comparison_pairs sol.square.measurable b
  let U := Metric.ball x (d/2) ∩ {y : ℝ | ε/2+B*(y-x)^2 < ε}
  have ho : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)
  have hu : x ∈ U := ⟨Metric.mem_ball_self (half_pos hd'),by simpa using half_lt_self he⟩
  have pos := (volume : Measure ℝ).measure_pos_of_mem_nhds (ho.mem_nhds hu)
  obtain ⟨y,hy,a⟩ := ((frequently_ae_mem_iff.mpr pos.ne').and_eventually h).exists
  refine ⟨v y,U,ho,hu,?_⟩
  filter_upwards [a] with z hz
  intro hzu
  have le : |z-y| < d := by
    rw [← Real.dist_eq]
    have t := dist_triangle_right z y x
    have m := Metric.mem_ball.mp hy.1
    have n := Metric.mem_ball.mp hzu.1
    linarith only [t,m,n]
  obtain ⟨i,j⟩ := hz le
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith only [j.trans hzu.2.le],i.trans hy.2.le⟩

#print axioms oscillation

end NonLocalLib.Application.N3.Mixed
