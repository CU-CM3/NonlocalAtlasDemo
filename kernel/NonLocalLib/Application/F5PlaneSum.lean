module

public import NonLocalLib.Application.F5PlanePeaks
public import NonLocalLib.Application.F5PlanePeakBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Addition of one-sided viscosity inequalities on the entire plane
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)


variable [Nontrivial H]

theorem sum_contact (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Continuous f) (pf : Grows α f) (lf : Sub s f)
    (hg : Continuous g) (pg : Grows α g) (lg : Sub s g)
    (hA : 0 < A) (hu : Above (f+g) 0 v A) {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), -e ≤ tail s t (f+g) 0 := by
  obtain ⟨r,hr,p,hp,pk⟩ := peaks hf hg hA hu
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), 4*A*(t^(1-s)*charge H s) < e/2 :=
    ((cost_vanishes (H:=H) hs').const_mul (4*A)).eventually
      (eventually_lt_nhds (by linarith : 4*A*0 < e/2))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [pos,small,(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds]
    with t ht hc htr
  have fy : Continuous (fun a : H × H => tail s t f a.1) :=
    (continuous_tail hs hs' ha ha' hf pf ht).comp continuous_fst
  have gz : Continuous (fun a : H × H => tail s t g a.2) :=
    (continuous_tail hs hs' ha ha' hg pg ht).comp continuous_snd
  have b : -(2*(e/4)) ≤ tail s t f 0 + tail s t g 0 + 4*A*(t^(1-s)*charge H s) := by
    apply ge_of_tendsto (((fy.add gz).continuousAt.tendsto.comp hp).add_const
      (4*A*(t^(1-s)*charge H s)))
    filter_upwards [pk] with i hi
    obtain ⟨k,hk,m⟩ := hi
    exact Peak.bound hs hs' ha ha' hf pf lf hg pg lg hA hk ht htr (by positivity) m
  rw [tail_add hs hs' ha ha' hf pf hg pg ht]
  linarith

theorem Sub.add (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Continuous f) (pf : Grows α f) (lf : Sub s f)
    (hg : Continuous g) (pg : Grows α g) (lg : Sub s g) :
    Sub s (f+g) := by
  intro x v A hA u e he
  let F : H → ℝ := fun w => f (x+w)
  let G : H → ℝ := fun w => g (x+w)
  have h : Above (F+G) 0 v A := by simpa [Above,F,G] using u
  have l : α ≤ 1 := (ha'.trans hs').le
  have m := sum_contact hs hs' ha ha'
    (show Continuous F by unfold F; fun_prop) (pf.shift ha l x) (lf.shift x)
    (show Continuous G by unfold G; fun_prop) (pg.shift ha l x) (lg.shift x) hA h he
  change ∀ᶠ t in 𝓝[>] (0:ℝ), -e ≤ tail s t (fun w => (f+g) (x+w)) 0 at m
  simpa only [tail_shift,add_zero] using m

end NonLocalLib.Application.F5.Planar
