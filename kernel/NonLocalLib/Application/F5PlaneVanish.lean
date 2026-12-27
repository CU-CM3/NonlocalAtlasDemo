module

public import NonLocalLib.Application.F5PlaneScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four differences have negative growth order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}

theorem power_vanish {K b : ℝ} (hb : b < 0) :
    Tendsto (fun R : ℝ => K*R^b) atTop (𝓝 0) := by
  simpa only [neg_neg,mul_zero] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr hb)).const_mul K

theorem Scale.vanish (hf : Scale b f) (hb : b < 0) (x : H) : f x = 0 := by
  obtain ⟨K,_,p⟩ := hf
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto (power_vanish (K:=K) hb)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ‖x‖] with R hR hx
  exact p R hR x hx

variable [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H]
    [BorelSpace H] [Nontrivial H]

theorem fourth (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Harmonic s α f) (x h : H) :
    diff h (diff h (diff h (diff h f))) x = 0 := by
  have p := hf.growth.scale ha
  have g := hf.delta hs hs' ha ha' h
  have m := g.delta hs hs' ha ha' h
  have n := m.delta hs hs' ha ha' h
  have q := p.delta hs hs' ha ha' hf le_rfl h
  have r := q.delta hs hs' ha ha' g (by linarith) h
  have t := r.delta hs hs' ha ha' m (by linarith) h
  exact (t.delta hs hs' ha ha' n (by linarith) h).vanish (by linarith) x

end NonLocalLib.Application.F5.Planar
