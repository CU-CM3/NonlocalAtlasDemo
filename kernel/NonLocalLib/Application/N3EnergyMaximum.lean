module

public import NonLocalLib.Application.N3EnergyStrict
public import NonLocalLib.Application.N3EnergySpatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The maximum principle on the open bar

Tao, Tian and Du (2017), pp. 289–290, Lemma 3.7. The
function has a continuous extension to the closed bar and
its right constraint layer, as in the Atlas reading. The
row inequality is imposed strictly in the open bar. Neither
the first moment nor the kernel mass is assumed finite.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {δ x b : ℝ} {w : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem barrier_positive (hx : 0 ≤ x) : 0 ≤ barrier x := by
  unfold barrier
  positivity

theorem barrier_max (hd : 0 < δ) (hx : x ∈ Icc 0 (1+δ)) :
    barrier x ≤ barrier (1+δ) := by
  unfold barrier
  nlinarith [hx.1,hx.2]

/-- A version with any pointwise upper bound on the collar. -/
theorem collar_bound (p : Radial k δ) (mono : AntitoneOn k (Ioi 0))
    (hd : 0 < δ) (hc : ContinuousOn w (Icc 0 (1+δ)))
    (hr : FiniteRows δ k w) (h : ∀ x ∈ J, action δ k w x ≤ 0)
    (hb : ∀ y ∈ Icc 1 (1+δ), w y ≤ b) (hx : x ∈ J) : w x ≤ b := by
  by_contra! gap
  have h1 := hb 1 ⟨le_rfl,le_add_of_nonneg_right hd.le⟩
  have hm := contact_moment p hd
    (hc.mono (Icc_subset_Icc le_rfl (le_add_of_nonneg_right hd.le))) hx
    (h1.trans_lt gap) hr
  let R := barrier (1+δ)
  have hR : 0 < R := by unfold R barrier; positivity
  let c := (w x-b)/(2*R)
  have hp : 0 < c := div_pos (sub_pos.mpr gap) (by positivity)
  have small : c*R < w x - b := by
    unfold c
    field_simp
    linarith
  let v := fun y => 1*w y + c*barrier y
  have hv : ContinuousOn v (Icc 0 (1+δ)) :=
    (continuousOn_const.mul hc).add (by unfold barrier; fun_prop)
  have hs (z : ℝ) (hz : z ∈ J) :
      Integrable (spatial δ k v z) ∧ action δ k v z ≤ -c := by
    obtain ⟨hi,le⟩ := barrier_rows p hm hd hz
    obtain ⟨hi',e⟩ := combine_row 1 c (hr z hz) hi
    refine ⟨hi',?_⟩
    unfold v
    rw [e,one_mul]
    linarith only [h z hz,mul_le_mul_of_nonneg_left le hp.le]
  refine strict_comparison p.measurable hm mono hd hv hp hs hx ?_
  intro y hy
  have hlo : c*barrier y ≤ c*R :=
    mul_le_mul_of_nonneg_left (barrier_max hd ⟨zero_le_one.trans hy.1,hy.2⟩) hp.le
  unfold v
  linarith only [small,hlo,hb y hy,mul_nonneg hp.le (barrier_positive hx.1.le)]

-- claim: N3-l3-7@1
/-- Lemma 3.7, (24). For a nonincreasing normalized radial
interaction and a continuous extension to [0,1+δ], an ordinary
integrable subsolution on (0,1) cannot exceed the supremum on
[1,1+δ]. No maximum or equation at the free endpoint is used. -/
theorem maximum_principle (p : Radial k δ) (mono : AntitoneOn k (Ioi 0))
    (hd : 0 < δ) (hc : ContinuousOn w (Icc 0 (1+δ)))
    (hr : FiniteRows δ k w) (h : ∀ x ∈ J, action δ k w x ≤ 0) :
    sSup (w '' J) ≤ sSup (w '' Icc 1 (1+δ)) := by
  have sub : Icc 1 (1+δ) ⊆ Icc 0 (1+δ) := Icc_subset_Icc zero_le_one le_rfl
  have bdd := (isCompact_Icc.image_of_continuousOn (hc.mono sub)).bddAbove
  apply csSup_le ((nonempty_Ioo.mpr zero_lt_one).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact collar_bound p mono hd hc hr h (fun _ hy => le_csSup bdd (mem_image_of_mem _ hy)) hx

#print axioms maximum_principle

end NonLocalLib.Application.N3.Mixed
