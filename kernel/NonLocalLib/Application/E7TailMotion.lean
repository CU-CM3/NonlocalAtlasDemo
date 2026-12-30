module

public import NonLocalLib.Application.E7TailIncrements
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Recovering the weak velocity at almost every time
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def farScale (n : ℕ) := (n:ℝ)+1

def clippedRad (α : ℝ) (n : ℕ) (y : E) :=
  (max (scale n) ‖y‖)^(-α) - (max (farScale n) ‖y‖)^(-α)

theorem far_up : Tendsto farScale atTop atTop :=
  tendsto_atTop.2 fun b => (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop b)).mono fun _ hn => hn.trans (le_add_of_nonneg_right zero_le_one)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem clippedRad_bound (ha : 1 ≤ α) (n : ℕ) (hy : y ≠ 0) :
    clippedRad α n y ∈ Icc 0 (radial α y) := by
  have hn : scale n ≤ farScale n := by
    have h : 1 ≤ farScale n := by unfold farScale; simp
    exact (one_div_le_one_div_of_le zero_lt_one h).trans (by simpa)
  have h₁ := norm_pos_iff.mpr hy
  have hp : 0 < max (scale n) ‖y‖ := h₁.trans_le (le_max_right ..)
  have hq := max_le_max hn (le_refl ‖y‖)
  have he : -α ≤ 0 := by linarith
  exact ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hp hq he),
    (sub_le_self _ (Real.rpow_nonneg (hp.le.trans hq) _)).trans
      (Real.rpow_le_rpow_of_nonpos h₁ (le_max_right ..) he)⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem clippedRad_limit (ha : 1 ≤ α) (hy : y ≠ 0) :
    Tendsto (fun n => clippedRad α n y) atTop (𝓝 (radial α y)) := by
  have h := tendsto_const_nhds (x:=radial α y) (f:=atTop (α:=ℕ))
  have he := h.sub ((tendsto_rpow_neg_atTop (by linarith : 0 < α)).comp far_up)
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [scale_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr hy)),
    far_up.eventually (eventually_ge_atTop ‖y‖)] with n hn hv
  simp only [clippedRad,max_eq_right hn.le,max_eq_left hv,radial,Function.comp_apply]

theorem clippedRad_form (h : Fits α φ) (ha : 1 ≤ α) (hu : Integrable u) (hm : Measurable u) :
    Tendsto (fun n => ∫ y, clippedRad α n y * ∫ z, u z * φ z y)
      atTop (𝓝 (volumeBill α u φ)) := by
  obtain ⟨hi,he⟩ := h.transpose hu hm
  rw [← he]
  let g := fun y => ∫ z, u z * φ z y
  have mh : Measurable (fun q : E × E => u q.2 * φ q.2 q.1) :=
    (hm.comp measurable_snd).mul (h.cont.measurable.comp measurable_swap)
  have mg : Measurable g := mh.stronglyMeasurable.integral_prod_right'.measurable
  have hout : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  refine tendsto_integral_of_dominated_convergence _ ?_ hi.norm ?_ ?_
  · intro n
    have mc : Measurable (clippedRad (E:=E) α n) := by unfold clippedRad; fun_prop
    exact (mc.mul mg).aestronglyMeasurable
  · intro n
    filter_upwards [hout] with y hy
    obtain ⟨hn,hv⟩ := clippedRad_bound ha n hy
    simp only [norm_mul,Real.norm_of_nonneg hn,Real.norm_of_nonneg (hn.trans hv)]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  · exact hout.mono fun y hy => (clippedRad_limit ha hy).mul_const _

#print axioms far_up
#print axioms clippedRad_bound
#print axioms clippedRad_limit
#print axioms clippedRad_form

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def sampleAt (α : ℝ) (n : ℕ) (u : E → ℝ) (e : E) :=
  across (patch α (scale n) (farScale n) e) u

theorem sample_form (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (hu : Integrable u) (hm : Measurable u) (hp : WeakGradient (potentialAt b D u) Z)
    (hf : ContDiff ℝ 1 f) (hh : HasCompactSupport f) (e : E) :
    Tendsto (fun n => (D*(b/2))*(2*∫ x, f x * sampleAt (b+2) n u e x))
      atTop (𝓝 (∫ x, f x * ⟪Z x,e⟫)) := by
  rw [coordinate_value hi hb hu hm hp hf hh e]
  have ha : 1 ≤ b+2 := by linarith
  apply ((clippedRad_form (fits_component hi ha hf hh e) ha hu hm).const_mul (D*(b/2))).congr'
  apply Eventually.of_forall
  intro n
  dsimp only [sampleAt]
  rw [patch_dual hu hm hf.continuous hh (by unfold scale; positivity : 0 < scale n)
    (by unfold farScale; positivity : 0 < farScale n)]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have he (z : E) : u z * (⟪e,y⟫*(f (z-y)-f (z+y))) = ⟪e,y⟫ * (u z * (f (z-y)-f (z+y))) :=
    by ring
  simp_rw [he,integral_const_mul]
  unfold clippedRad patch capped
  ring

theorem sample_limit (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (hu : Integrable u) (hm : Measurable u) (hp : WeakGradient (potentialAt b D u) Z)
    (hz : LocallyIntegrable Z) (j : ℕ) (x e : E) :
    Tendsto (fun n => (D*(b/2))*(2*wash j (sampleAt (b+2) n u e) x))
      atTop (𝓝 ⟪wash j Z x,e⟫) := by
  have hd : ContDiff ℝ 1 (fun z => moll j (x-z)) :=
    ((bump E j).contDiff_normed (n:=1) (μ:=volume)).comp (contDiff_const.sub contDiff_id)
  rw [wash_pair j hz]
  simpa only [wash,smul_eq_mul] using sample_form hi hb hu hm hp hd
    ((tip_probe j).backward x).small e

#print axioms sample_form
#print axioms sample_limit

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

omit [Nontrivial E] in
theorem charge_two (hi : BondEnergy α u) (r : ℝ) :
    MemLp (chargeAt α r u) 2 volume := by
  have hf := hi.center.1
  have hm : AEStronglyMeasurable (chargeAt α r u) volume :=
    aestronglyMeasurable_const.mul hf.aemeasurable.sqrt.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp only [chargeAt,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (localJump_nn ..)]
  exact hf.const_mul _

omit [Nontrivial E] in
theorem sample_local (hu : Integrable u) (α : ℝ) (n : ℕ) (e : E) :
    LocallyIntegrable (sampleAt α n u e) := by
  obtain ⟨hc,hh⟩ := patch_ready (by unfold scale; positivity : 0 < scale n)
    (by unfold farScale; positivity : 0 < farScale n) α e
  have ht := hh.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hc
    hu.comp_neg.locallyIntegrable
  have he : sampleAt α n u e = fun x =>
      convolution (patch α (scale n) (farScale n) e) (fun y => u (-y))
        (ContinuousLinearMap.mul ℝ ℝ) volume (-x) := by
    funext x
    simp only [sampleAt,across,convolution,ContinuousLinearMap.mul_apply',
      neg_sub,sub_neg_eq_add,add_comm _ x]
  rw [he]
  exact (ht.comp continuous_neg).locallyIntegrable

omit [Nontrivial E] in
theorem wash_move_bound {P : E → Prop}
    (hp : ∀ᵐ z : E ∂volume, P z) (hf : LocallyIntegrable f) (hg : LocallyIntegrable p)
    (h : ∀ x z, P x → P z → ‖z-x‖ ≤ r → |f z - f x| ≤ B*(p z+p x))
    (hh : ‖z-x‖ ≤ r) (j : ℕ) :
    |wash j f z - wash j f x| ≤ B*(wash j p z + wash j p x) := by
  have hi (g : E → ℝ) (hg : LocallyIntegrable g) (v : E) :
      Integrable (fun y => moll j y • g (v-y)) := by
    simpa using (wash_section j hg v).comp_sub_left v
  rw [wash_right,wash_right,wash_right,wash_right,
    ← integral_sub (hi _ hf z) (hi _ hf x),← integral_add (hi _ hg z) (hi _ hg x),
    ← integral_const_mul,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((hi _ hf z).sub (hi _ hf x)).norm
    (((hi _ hg z).add (hi _ hg x)).const_mul B)
  filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hp,
    (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hp] with y hx hz
  have ht := h (x-y) (z-y) hx hz (by simpa using hh)
  simp only [Pi.sub_apply,Pi.add_apply,smul_eq_mul,← mul_sub,← mul_add,norm_mul]
  have hn : 0 ≤ moll j y := (bump E j).nonneg_normed _
  rw [Real.norm_of_nonneg hn,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ht hn).trans_eq (by ring)

#print axioms charge_two
#print axioms sample_local
#print axioms wash_move_bound

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

def movement (α c : ℝ) := c * (2 * (1 + 2 * factor α))

theorem move_washed (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (hu : Integrable u) (hm : Measurable u) (hp : WeakGradient (potentialAt b D u) Z)
    (hz : LocallyIntegrable Z) (hj : BondEnergy (b+2) u) (hr : 0 < r)
    (hD : 0 < D) (hh : ‖z-x‖ ≤ r) (he : ‖e‖ ≤ 1) (j : ℕ) :
    |⟪wash j Z z,e⟫-⟪wash j Z x,e⟫| ≤ movement (b+2) (D*(b/2)) *
      (wash j (chargeAt (b+2) r u) z + wash j (chargeAt (b+2) r u) x) := by
  have hx := sample_limit hi hb hu hm hp hz j x e
  have hw := sample_limit hi hb hu hm hp hz j z e
  apply le_of_tendsto (hw.sub hx).abs
  filter_upwards [scale_zero.eventually (gt_mem_nhds hr),far_up.eventually
    (eventually_ge_atTop r)] with n hn hn'
  have hε : scale n ∈ Ioc (0:ℝ) r := ⟨by unfold scale; positivity,hn.le⟩
  have ht := wash_move_bound hj.center.2.2 (sample_local hu (b+2) n e)
    ((charge_two hj r).locallyIntegrable (by norm_num))
    (fun _ _ hx hz hh => patch_shift (by linarith) he hr hn' hε hi hu hx hz hh) hh j
  simp only [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < D*(b/2)),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ D*(b/2))).trans_eq (by unfold movement; ring)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem norm_direction (x : E) : ∃ e : E, ‖e‖ ≤ 1 ∧ ⟪x,e⟫ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0,by simp,by simp [hx]⟩
  have hp := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq]; field_simp

theorem motion_ae (hi : Integrable (gain 2 (b+2) : E → ℝ)) (hb : 0 < b)
    (hu : Integrable u) (hm : Measurable u) (hp : WeakGradient (potentialAt b D u) Z)
    (hz : LocallyIntegrable Z) (hj : BondEnergy (b+2) u) (hr : 0 < r)
    (hD : 0 < D) :
    ∀ᵐ x ∂volume, ∀ᵐ z ∂volume, ‖z-x‖ ≤ r →
      ‖Z z - Z x‖ ≤ movement (b+2) (D*(b/2)) *
        (chargeAt (b+2) r u z + chargeAt (b+2) r u x) := by
  have ht := (wash_ae hz).and
    (wash_ae ((charge_two hj r).locallyIntegrable (by norm_num)))
  filter_upwards [ht] with x hx
  filter_upwards [ht] with z hw
  intro hh
  obtain ⟨e,he,he'⟩ := norm_direction (Z z-Z x)
  have hl := (hw.1.sub hx.1).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=e))
  rw [he'] at hl
  apply le_of_tendsto_of_tendsto' hl ((hw.2.add hx.2).const_mul (movement (b+2) (D*(b/2))))
  intro n
  simp only [inner_sub_left]
  exact (le_abs_self _).trans (move_washed hi hb hu hm hp hz hj hr hD hh he n)

#print axioms move_washed
#print axioms norm_direction
#print axioms motion_ae

end NonLocalLib.Application.E7Fifth.Viscous
