module

public import NonLocalLib.Application.F5SlabFrontier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, first variation restricted to the actual interface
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

variable {K G I : Set (Space n)}
open NonLocalLib.Application.F5Density (Boundary)

theorem Approx.mono_edge (m : Approx b Ω E) (he : MeasurableSet E) (hk : IsCompact K)
    (hf : WeightFn f) (hg : WeightFn g) (hs : ∀ y ∉ K, f y ≤ g y)
    (hh : ∀ y ∈ K, y ∈ frontier E → f y ≤ g y) : m.area f ≤ m.area g := by
  rw [← sub_nonneg,← m.area_sub hg hf]
  exact m.nonneg_edge he hk (hg.sub hf) (fun y hy => sub_nonneg.mpr (hs y hy))
    (fun y hy h => sub_nonneg.mpr (hh y hy h))

theorem Approx.edge_stationary [NeZero n] (m : Approx b Ω E)
    (he : MeasurableSet E) (hk : IsCompact K) (hs : K ⊆ Ω)
    (hu : ContDiff ℝ 2 U) (hsub : tsupport U ⊆ K)
    (hf : WeightFn f) (h₁ : ∀ y ∉ K, ∀ v, ‖v‖ = 1 → divPlane b U y v ≤ f y)
    (h₂ : ∀ y ∈ K, y ∈ frontier E → ∀ v, ‖v‖ = 1 → divPlane b U y v ≤ f y) :
    0 ≤ m.area f := by
  let G (z : X × X) := divPlane b U z.1 z.2 - f z.1
  have hu' : ContDiff ℝ 1 U := hu.of_le (by norm_num)
  have hd : Continuous (div b U) := continuous_iff_continuousAt.mpr
    (fun _ => continuous_div _ hu'.contDiffAt)
  have hg : Continuous G :=
    ((hd.comp continuous_fst).sub (continuous_snd.inner
      (((hu'.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd))).sub
      (hf.smooth.continuous.comp continuous_fst)
  have hprod := hk.prod (isCompact_sphere (0:X) 1)
  obtain ⟨A,hA⟩ := hprod.exists_bound_of_continuousOn hg.continuousOn
  by_contra! hneg
  let δ := -m.area f/(m.total+1)
  have hm : 0 < m.total+1 := by linarith [m.bound.nonneg]
  have hd' : 0 < δ := div_pos (neg_pos.mpr hneg) hm
  let S := (K ×ˢ sphere (0:X) 1) ∩ {z | δ ≤ G z}
  have hc : IsCompact S := hprod.inter_right (isClosed_le continuous_const hg)
  obtain ⟨g,hg',hn,hg₁,hg₀⟩ := m.zero_cover he (hc.image continuous_fst) (by
    rintro y ⟨⟨z,v⟩,⟨⟨hz,hv⟩,hh⟩,rfl⟩ hy
    have h : δ ≤ divPlane b U z v - f z := hh
    linarith [h₂ z hz hy v (by simpa using hv)])
  have hp := m.stationary he hk hs hu hsub
    ((hf.add (weight_const n δ)).add (hg'.scale |A|)) (by
      intro y v hv
      change divPlane b U y v ≤ f y + δ + |A| *g y
      have hn' := mul_nonneg (abs_nonneg A) (hn y)
      by_cases hy : y ∈ K
      · have h : (y,v) ∈ K ×ˢ sphere (0:X) 1 := ⟨hy,by simpa using hv⟩
        by_cases h' : δ ≤ divPlane b U y v - f y
        · have hB : divPlane b U y v - f y ≤ |A| :=
            (le_abs_self _).trans ((hA _ h).trans (le_abs_self A))
          linarith [le_mul_of_one_le_right (abs_nonneg A) (hg₁ y ⟨(y,v),⟨h,h'⟩,rfl⟩)]
        linarith
      linarith [h₁ y hy v hv])
  rw [m.area_add (hf.add (weight_const n δ)) (hg'.scale _),m.area_add hf (weight_const n δ),
    m.area_const,m.area_scale hg',hg₀,mul_zero,add_zero] at hp
  have ht : δ*(m.total+1) = -m.area f := div_mul_cancel₀ _ hm.ne'
  linarith

#print axioms Approx.edge_stationary

end NonLocalLib.Application.F5.ClassicalArea
