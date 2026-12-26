module

public import NonLocalLib.Application.F4CoverTiling
public import NonLocalLib.Application.F4CoverBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the ABP covering with the non-strict contact inequality

The conclusion for positive local maxima also gives the strict
inequality. The estimates use only the maximum over a single closed
cube, and the tiling does not depend on how the right side is
continued outside the unit ball.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

open Cube

/-- Constants and a family chosen before any local upper bounds.
In particular, bounds on the contact points of a cube suffice. -/
theorem cover_with_bounds (n : ℕ) [NeZero n] (ha : 0 < a) :
    ∃ C > (0:ℝ), ∃ μ > (0:ℝ), ∀ σ ∈ Ioo (0:ℝ) 2, ∀ b : ℝ,
    ∀ u f : Space n → ℝ, Hyp a b σ u f →
    ∃ 𝒬 : Set (Cube n), 𝒬.Finite ∧ 𝒬.PairwiseDisjoint body ∧
      (∀ x ∈ contacts u, ∃ Q ∈ 𝒬, x ∈ closure Q.body) ∧
      ∀ Q ∈ 𝒬, (closure Q.body ∩ contacts u).Nonempty ∧
        diam Q.body ≤ initial n σ ∧ closure Q.body ⊆ ball (0:Space n) 2 ∧
        ∀ F : ℝ, (∀ x ∈ closure Q.body ∩ contacts u, f x ≤ F) →
        0 ≤ F ∧ IsCompact (gradients u Q.body) ∧
        volume.real (gradients u Q.body) ≤ C*F^n*volume.real Q.body ∧
        μ*volume.real Q.body ≤ volume.real (Q.band u C F) ∧
        (0 < F → μ*volume.real Q.body ≤ volume.real (Q.strictBand u C F)) := by
  obtain ⟨L,hL,hg⟩ := all_good n ha
  let C := (32*L*Real.sqrt n)^n + 16*L + 1
  have hC : (32*L*Real.sqrt n)^n ≤ C := by unfold C; linarith
  have hC' : 16*L < C := by
    unfold C
    linarith [show 0 ≤ (32*L*Real.sqrt n)^n by positivity]
  refine ⟨C,by unfold C; positivity,_,div_pos (mass_pos n) (V_pos n),?_⟩
  intro σ hσ b u f hu
  obtain ⟨N,hN⟩ := hg σ hσ
  have hr := (initial_bounds n hσ.1 hσ.2).1
  obtain ⟨𝒬,hf,hd,hcov,he⟩ := finite_tiling hr.1 N (hN b u f hu)
  refine ⟨𝒬,hf,hd,hcov,?_⟩
  intro Q hQ
  obtain ⟨x,hx,r,hr',hw,hfx,p,hp,hcap⟩ := he Q hQ
  have hh : Q.width ≤ initial n σ := by linarith [hr'.1,hr'.2]
  have ht : x ∈ closure Q.body ∩ contacts u := ⟨by rw [Q.closure_body]; exact hx,hp.contact⟩
  refine ⟨⟨x,ht⟩,Q.diameter.trans_le hh,?_,?_⟩
  · rw [Q.closure_body]
    exact lid_small hx hp.contact (hh.trans hr.2)
  intro F hF
  have hf' := hF x ht
  have hs : r ∈ Ioc (0:ℝ) (1/8) := ⟨hr'.1,hr'.2.trans hr.2⟩
  obtain ⟨hk,hm⟩ := slope_measure hp hu hcap hL hfx hf' hs hw hx hC
  exact ⟨hfx.trans hf',hk,hm,band_full hp hu hcap hL hfx hf' hs hw hx hC'⟩

-- claim: F4-t8-7@2
/-- Theorem 8.7 with the non-strict inequality used on PDF p. 26.
The source is continuous as stipulated on PDF p. 6. Only its values
on the selected cubes enter the maxima. The family is finite, the
open cubes are pairwise disjoint, and their closures meet and cover
the contact set. The final clause is strict whenever F is positive. -/
theorem abp_cover (n : ℕ) [NeZero n] (ha : 0 < a) (_hab : a ≤ b) :
    ∃ C > (0:ℝ), ∃ μ > (0:ℝ), ∀ σ ∈ Ioo (0:ℝ) 2,
    ∀ u f : Space n → ℝ, Hyp a b σ u f → ContinuousOn f (ball 0 2) →
    ∃ 𝒬 : Set (Cube n), 𝒬.Finite ∧ 𝒬.PairwiseDisjoint body ∧
      (∀ x ∈ contacts u, ∃ Q ∈ 𝒬, x ∈ closure Q.body) ∧
      ∀ Q ∈ 𝒬, (closure Q.body ∩ contacts u).Nonempty ∧
        diam Q.body ≤ initial n σ ∧
        ∃ F : ℝ, IsGreatest (f '' closure Q.body) F ∧
        0 ≤ F ∧ IsCompact (gradients u Q.body) ∧
        volume.real (gradients u Q.body) ≤ C*F^n*volume.real Q.body ∧
        μ*volume.real Q.body ≤ volume.real (Q.band u C F) ∧
        (0 < F → μ*volume.real Q.body ≤ volume.real (Q.strictBand u C F)) := by
  obtain ⟨C,hC,μ,hμ,hh⟩ := cover_with_bounds n ha
  refine ⟨C,hC,μ,hμ,?_⟩
  intro σ hσ u f hu hf
  obtain ⟨𝒬,hfin,hdis,hcov,hq⟩ := hh σ hσ b u f hu
  refine ⟨𝒬,hfin,hdis,hcov,?_⟩
  intro Q hQ
  obtain ⟨hne,hw,hsub,hest⟩ := hq Q hQ
  have hk : IsCompact (closure Q.body) := by rw [Q.closure_body]; exact Q.compact_lid
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn (hne.mono inter_subset_left) (hf.mono hsub)
  refine ⟨hne,hw,f x,⟨mem_image_of_mem _ hx,?_⟩,hest _ (fun _ hz => hm hz.1)⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hm hy

#print axioms cover_with_bounds
#print axioms abp_cover

end NonLocalLib.Application.F4.ABP
