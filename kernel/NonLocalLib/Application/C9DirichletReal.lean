module

public import NonLocalLib.Application.C9DirichletSymmetry
public import NonLocalLib.Kernel.L2Multiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real L² action of multipliers with Hermitian symmetry
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n


def decode (n : ℕ) := part n ∘L back n

theorem trans_herm (u : Field n) : Herm (trans n u) := by
  apply (real_iff (embed n u)).mp
  apply Lp.ext
  filter_upwards [cj_ae (embed n u),embed_ae u] with x hc hu
  rw [hc,hu,Complex.conj_ofReal]

theorem decode_right {u : Spectrum n} (h : Herm u) : trans n (decode n u) = u := by
  have hc : cj n (back n u) = back n u := (real_iff _).mpr (by rwa [forward])
  have he : embed n (part n (back n u)) = back n u := by
    apply Lp.ext
    filter_upwards [embed_ae (part n (back n u)),part_ae (back n u),cj_ae (back n u)]
      with x ha hb hh
    rw [hc] at hh
    rw [ha,hb]
    exact Complex.conj_eq_iff_re.mp hh.symm
  change wave n (embed n (part n (back n u))) = u
  rw [he,forward]

def act {n : ℕ} (m : Space n → ℂ) : Field n →L[ℝ] Field n :=
  decode n ∘L ((L2Multiplier.op volume 1 m).restrictScalars ℝ) ∘L trans n

structure Symbol (m : X → ℂ) : Prop extends L2Multiplier.Bound 1 m where
  symmetry : ∀ ξ, m ξ = conj (m (-ξ))

theorem Symbol.apply {m : X → ℂ} (hm : Symbol m) (u : Field n) :
    ∀ᵐ ξ ∂volume, trans n (act m u) ξ = m ξ * trans n u ξ := by
  let w := L2Multiplier.op volume 1 m (trans n u)
  have hw : ∀ᵐ ξ ∂volume, w ξ = m ξ * trans n u ξ := hm.apply_ae _
  have hh : Herm w := by
    filter_upwards [hw,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hw,
      trans_herm u] with ξ hx hy hv
    rw [hx,hy,map_mul,← hm.symmetry,← hv]
  change ∀ᵐ ξ ∂volume, trans n (decode n w) ξ = _
  rw [decode_right hh]
  exact hw

theorem sq_real {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u : Lp V 2 (volume : Measure X)) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem trans_sq (u : Field n) : ‖trans n u‖^2 = ‖u‖^2 := by
  change ‖(Lp.fourierTransformₗᵢ X ℂ) (embed n u)‖^2 = _
  rw [LinearIsometryEquiv.norm_map,sq_real,sq_real]
  apply integral_congr_ae
  filter_upwards [embed_ae u] with x hx
  rw [hx,Complex.norm_real]

end NonLocalLib.Application.C9.Dirichlet
