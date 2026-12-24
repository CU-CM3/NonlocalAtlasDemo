module

public import NonLocalLib.Application.N3EnergyWindowCont
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Small translations of weak solutions

The support comparison forces each small translated excess
to vanish almost everywhere. The almost-everywhere quantifier
is inside the quantifier over shifts. It may depend on h.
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

variable {x R h ε M B δ r : ℝ} {k v G P F : ℝ → ℝ}

theorem Setup.translation (a : Setup v x R ε B M)
    (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (law : NearLaw δ k v G P r) (hv : EnergyField δ k v)
    (hr : r ≤ R) (small : 2*B*nearMass (kernel k δ) r < ε/4) :
    ∃ d : ℝ, 0 < d ∧ ∀ h, |h| < d →
      ∀ᵐ y ∂volume, v (y+h) - v y ≤ ε+B*(y-x)^2 := by
  obtain ⟨d,hd',hR,gap⟩ := a.gap law
  refine ⟨d,hd',fun h hh => ?_⟩
  let η := probe v x ε B h
  let D := reduced v G P
  have m := probe_meas hv.square.measurable x ε B h
  have i : Integrable η μ := by
    apply (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable
    filter_upwards with y
    unfold probe
    rw [Real.norm_of_nonneg (clip_nonneg _)]
    exact clip_le _
  obtain ⟨j,l,t⟩ := translated_comparison a p hd law hv (hh.le.trans hR) hr rfl
  have g : (∫ y in J, η y * D (y+h)) ≤
      (∫ y in J, η y * D y) - ε/4 * ∫ y in J, η y := by
    rw [← integral_const_mul,← integral_sub j (i.const_mul (ε/4))]
    exact integral_mono l (j.sub (i.const_mul _)) (gap _ hh)
  have n : 0 ≤ᵐ[μ] η := Eventually.of_forall (fun y => clip_nonneg _)
  have z : (∫ y in J, η y) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae n)
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr small)
    unfold η D at g
    unfold η
    linarith only [t,g]
  have e := (integral_eq_zero_iff_of_nonneg_ae n i).mp z
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp e] with y hy
  have b : η y = 0 := by
    by_cases h' : y ∈ J
    · exact hy h'
    exact a.support h _ (le_of_not_gt fun ht => h' (a.interior _ (by linarith [a.radius])))
  exact sub_nonpos.mp (clip_zero.mp b)

theorem translation_upper (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : δ ∈ Ioc (0:ℝ) 1) (sol : WeakEquation δ k v F)
    (cont : ContinuousOn F J) (bound : ∃ C : ℝ, ∀ y ∈ J, |F y| ≤ C)
    (hv : ∀ y, |v y| ≤ M) (hx : x ∈ J) (he : 0 < ε) :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ h, |h| < d →
      ∀ᵐ y ∂volume, v (y+h)-v y ≤ ε+B*(y-x)^2 := by
  obtain ⟨R,B,a⟩ := setup_exists hx hv he
  have hb := a.curvature
  have lim := near_small (kernel_radial p hd.1)
  have l : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*B*nearMass (kernel k δ) r < ε/4 := by
    exact ((tendsto_const_nhds (x := 2*B)).mul lim).eventually
      (Iio_mem_nhds (by rw [mul_zero];positivity : 2*B*0 < ε/4))
  have choose : ∀ᶠ r in 𝓝[>] (0:ℝ),
      0 < r ∧ r < R ∧ nearMass (kernel k δ) r < 1/2 ∧ 2*B*nearMass (kernel k δ) r < ε/4 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds a.radius),
      lim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)),l]
      with s h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨r,hr,ht,hs,he'⟩ := choose.exists
  have law := split_law p mono hd sol cont bound hv hr (le_of_lt hs)
  obtain ⟨d,hd',t⟩ := a.translation p hd law sol.toEnergyField (le_of_lt ht) he'
  exact ⟨d,B,hd',hb,t⟩

#print axioms translation_upper

end NonLocalLib.Application.N3.Mixed
