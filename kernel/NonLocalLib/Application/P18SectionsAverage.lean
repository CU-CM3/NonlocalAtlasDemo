module

public import NonLocalLib.Application.P18Length
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous sampling of an L² trajectory by moving disks
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

abbrev State := Lp ℝ 2 (volume : Measure Plane)
variable {u : ℝ → State} {f : State} {d v : Plane} {a : ℝ}

def disk (x : Plane) (r : ℝ) : State :=
  indicatorConstLp 2 (measurableSet_ball (x := x) (ε := r)) (measure_ball_lt_top (μ := volume)).ne (1 : ℝ)

theorem disk_continuous (r : ℝ) : Continuous fun x : Plane => disk x r := by
  let q : C(Plane × Plane,Plane) := ⟨fun t => t.2-t.1,continuous_snd.sub continuous_fst⟩
  let K := disk 0 r
  have he (x : Plane) : disk x r =
      Lp.compMeasurePreserving (fun y => y-x) (measurePreserving_sub_right volume x) K := by
    apply Lp.ext
    have hx : ⇑(disk x r) =ᵐ[volume] (ball x r).indicator (fun _ => (1:ℝ)) :=
      indicatorConstLp_coeFn
    apply hx.trans
    apply EventuallyEq.trans _ (Lp.coeFn_compMeasurePreserving K _).symm
    have h : ⇑K =ᵐ[volume] (ball (0:Plane) r).indicator (fun _ => (1:ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [(measurePreserving_sub_right volume x).quasiMeasurePreserving.ae h]
      with y hy
    simp only [Function.comp_apply,hy,indicator,mem_ball,sub_zero,dist_eq_norm]
  simp_rw [he]
  exact (continuous_const (y := K)).compMeasurePreservingLp q.curry.continuous
    (fun x => measurePreserving_sub_right volume x) ENNReal.ofNat_ne_top

def sample (f : State) (x : Plane) (r : ℝ) :=
  (∫ y in ball x r, f y) / volume.real (ball (0:Plane) r)

theorem sample_eq (f : State) (x : Plane) (r : ℝ) :
    sample f x r = ⟪disk x r, f⟫ / volume.real (ball (0:Plane) r) := by
  rw [disk,L2.inner_indicatorConstLp_one,sample]

theorem sample_continuous (hu : ContinuousOn u (Icc 0 T)) (b : Plane) (r : ℝ) :
    ContinuousOn (fun z : ℝ × Plane => sample (u z.1) (z.2+b) r)
      (Icc 0 T ×ˢ univ) := by
  simp_rw [sample_eq]
  have h : ContinuousOn (fun z : ℝ × Plane => u z.1) (Icc 0 T ×ˢ univ) :=
    hu.comp continuous_fst.continuousOn (show MapsTo Prod.fst (Icc 0 T ×ˢ (univ : Set Plane)) _
      from fun _ hz => hz.1)
  exact (((disk_continuous r).comp (continuous_snd.add continuous_const)).continuousOn.inner
    h).div_const _

theorem on_disk (f : State) (x : Plane) (r : ℝ) : IntegrableOn (⇑f) (ball x r) volume := by
  let _ : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact ((Lp.memLp f).restrict _).integrable (by norm_num)

end NonLocalLib.Application.P18.Sections
