module
public import NonLocalLib.Kernel.SurfaceTube
public import NonLocalLib.Kernel.TubeZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local weak derivatives along almost every line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}
open NonLocalLib.Kernel.SliceLimit (Test jumps)
open scoped ContDiff
variable {a b : ℝ} {D : Set E} {w f g : E → ℝ}

theorem Directional.probe (h : Directional k D J N e w f g)
    (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) (q : Test (Icc a b)) :
    ∀ᵐ z : Screen e ∂volume, z ∈ tube D e a b →
      testsAs (w ∘ point e z) (f ∘ point e z) (fiber J e z) (g ∘ point e z) q := by
  apply test_zero _ (tube_open h.domain e a b)
    (pairing_int he h.fun_int q.continuous (derivative_compact q))
    (pairing_int he h.vol_int q.cont q.compact)
    (surface_pair_int h.oriented hd he h.meas h.surf_int q.cont q.compact)
  intro v hv hc hs
  have hh := h.product he q hv hc hs
  rwa [pairing_eq he h.fun_int q.continuous (derivative_compact q) hv.continuous hc,
    pairing_eq he h.vol_int q.cont q.compact hv.continuous hc,
    surface_pair_eq h.oriented hd he h.meas h.surf_int q.cont q.compact hv.continuous hc] at hh

theorem Directional.on_interval (h : Directional k D J N e w f g)
    (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) (a b : ℝ) :
    ∀ᵐ z : Screen e ∂volume, z ∈ tube D e a b → ∀ t ∈ Ioo a b,
      represented (w ∘ point e z) (f ∘ point e z) (fiber J e z) (g ∘ point e z) a b := by
  obtain ⟨S,hS,hp⟩ := probes a b
  have hh := (ae_ball_iff hS).mpr (fun q _ => h.probe hd he q)
  filter_upwards [hh,h.oriented.covered.countable_lines hd he,
    (split_integrable he h.fun_int).prod_left_ae,(split_integrable he h.vol_int).prod_left_ae,
    h.oriented.lines_integrable hd he h.meas h.surf_int] with z hz hc hw hf hg ht
  let : SigmaFinite (fiber J e z) := counting_finite hc
  exact hp hw hf hg (fun q hq => hz q hq ht)

theorem Directional.on_line (h : Directional k D J N e w f g)
    (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    ∀ᵐ z : Screen e ∂volume, ∀ t ∈ chord D e z, ∃ a b : ℝ, t ∈ Ioo a b ∧
      represented (w ∘ point e z) (f ∘ point e z) (fiber J e z) (g ∘ point e z) a b := by
  have hh := ae_all_iff.mpr fun a : ℚ => ae_all_iff.mpr fun b : ℚ =>
    h.on_interval hd he a b
  filter_upwards [hh] with z hz t ht
  obtain ⟨a,b,hs,hu⟩ := rational_tube h.domain ht
  exact ⟨a,b,hu,hz a b hs t hu⟩

#print axioms Directional.probe
#print axioms Directional.on_interval
#print axioms Directional.on_line

end NonLocalLib.Kernel.Slicing
