module

public import NonLocalLib.Application.C9DirichletPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissibility depends only on exterior data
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

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}


theorem integrable_diff (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {w u : X → ℝ} (hw : MemLp w 2 volume) (hu : MemLp u 2 volume)
    (he : w =ᵐ[volume.restrict Ωᶜ] u) : Integrable (w-u) := by
  have h := ((hw.sub hu).locallyIntegrable (by norm_num)).integrableOn_isCompact
    hb.isCompact_closure
  apply ((integrable_indicator_iff isClosed_closure.measurableSet).mpr h).congr
  filter_upwards [(ae_restrict_iff' ho.measurableSet.compl).mp he] with x hx
  by_cases hx' : x ∈ closure Ω
  · rw [indicator_of_mem hx']
  rw [indicator_of_notMem hx',Pi.sub_apply,hx (fun h => hx' (subset_closure h)),sub_self]

theorem Admits.exterior [NeZero n] (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {w u : Field n} (hu : Admits s u)
    (he : (w : X → ℝ) =ᵐ[volume.restrict Ωᶜ] (u : X → ℝ)) : Admits s w := by
  have hd := integrable_diff ho hb (Lp.memLp w) (Lp.memLp u) he
  filter_upwards [(potentialLocal hs hl hd).2,hu] with y hy h
  apply (hy.add h).congr
  filter_upwards with x
  simp [mul_sub]

theorem admits_zero [NeZero n] (hs : 0 < s) (hl : s < 1)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {w : Field n} (he : (w : X → ℝ) =ᵐ[volume.restrict Ωᶜ] 0) : Admits s w := by
  have hd := integrable_diff ho hb (Lp.memLp w) MemLp.zero he
  rw [sub_zero] at hd
  exact (potentialLocal hs hl hd).2

end NonLocalLib.Application.C9.Dirichlet
