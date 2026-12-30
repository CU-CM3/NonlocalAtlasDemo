module

public import NonLocalLib.Application.E7TailEquation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Uniform exponential tails for energy solutions

Both ranges of s use a single rate independent of the time horizon.
D is fixed by the dimension and the order of the potential. The proof
uses the initial envelope and the equation without a positive-time tail bound.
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

def shrinking (s T : ℝ) (U : ℝ → E → ℝ) (n : ℕ) :=
  ∫ t, shortTotal (order E s) (scale n) (U t) ∂during T

def gauge (s T : ℝ) (U : ℝ → E → ℝ) (n : ℕ) :=
  balanceWeight (lengthCost E (order E s) (scale n)) (shrinking s T U n)

def residual (s D L T B : ℝ) (U : ℝ → E → ℝ) (n : ℕ) :=
  (6*L*(covarianceFactor E L (order E s) (transportFactor E s D) *
    (∫ t, jumpTotal (order E s) (U t) ∂during T) + slopeFactor E B)) *
    √(lengthCost E (order E s) (scale n)+shrinking s T U n)

omit [Nontrivial E] in
theorem gauge_range (hs : 0 < s) (T : ℝ) (U : ℝ → E → ℝ) (n : ℕ) :
    gauge s T U n ∈ Ioc (0:ℝ) 1 := by
  apply balance_pos _ (integral_nonneg fun _ => shortTotal_nn ..)
  refine ⟨lengthCost_pos (scale_pos n) _,?_⟩
  rw [length_eq (scale_pos n)]
  exact Real.rpow_le_one (scale_pos n).le (by unfold scale; field_simp; simp) (by positivity)

theorem Motion.paid (h : Motion s D L M T U Zw)
    (hs : subcritical E s) (hD : 0 < D) (hB : ∀ z : E, ‖tip 0 z‖ ≤ B)
    (ht : t ∈ Icc 0 T) (n : ℕ) :
    3*(L / gauge s T U n)*(∫ p, feeShift (gauge s T U n) n U Zw p ∂strip t E) ≤
      residual s D L T B U n := by
  have hL := ((h.data.raw t ht).average n).nn.1
  have hh := (gauge_range hs.1.1 T U n).1
  have ha : 0 < order E s := by unfold order; linarith only [hs.2]
  have hg := gradient_cost hB h.data ha h.jumps n
  have hv := shift_integral h.data n (gauge s T U n) hg.1
  have hf : 0 ≤ᵐ[strip T E] feeShift (gauge s T U n) n U Zw :=
    Eventually.of_forall fun _ => sq_nonneg _
  apply (mul_le_mul_of_nonneg_left (integral_mono_measure (substrip ht.2) hf hv.1)
    (by positivity : 0 ≤ 3*(L/gauge s T U n))).trans
  apply balance_pay (lengthCost_pos (scale_pos n) (order E s))
    (show 0 ≤ shrinking s T U n from integral_nonneg fun _ => shortTotal_nn ..)
    hL (slopeFactor_nonneg E B) hv.2 _ hg.2
  exact (covariance_bill h.data hs hD h.force h.jumps n).trans_eq (mul_right_comm ..)

theorem Motion.residual_zero (h : Motion s D L M T U Zw)
    (hs : subcritical E s) (B : ℝ) :
    Tendsto (residual s D L T B U) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => lengthCost E (order E s) (scale n)) atTop (𝓝 0) := by
    simp_rw [fun n => length_eq (E:=E) (scale_pos n) s]
    have hp : 0 < 2*s := by linarith only [hs.1.1]
    simpa [Real.zero_rpow hp.ne'] using scale_zero.rpow_const (p:=2*s) (Or.inr hp.le)
  have he := (hl.add (h.jumps.drop h.data.meas)).sqrt
  rw [add_zero,Real.sqrt_zero] at he
  unfold residual shrinking
  simpa only [mul_zero] using he.const_mul
    (6*L*(covarianceFactor E L (order E s) (transportFactor E s D) *
      (∫ t, jumpTotal (order E s) (U t) ∂during T) + slopeFactor E B))

#print axioms gauge_range
#print axioms Motion.paid
#print axioms Motion.residual_zero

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

theorem Motion.stock_limit (h : Motion s D L M T U Zw) (ht : 0 ≤ T)
    (hA : 0 < A) (hη : 0 < η) (hs : subcritical E s) (hD : 0 < D)
    (ha : 0 < a) (he : ‖e‖ ≤ a)
    (hC : Rate E s (transportFactor E s D) (divergenceFactor E s D) a L M C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ A*exp (-a*‖z‖)) :
    ∀ᵐ t ∂during T, (∫ x, stock A η C e U t x) ≤ L^2*0 := by
  obtain ⟨B,hB⟩ := (tip_probe (E:=E) 0).localG.exists_bound_of_continuous
    (tip_probe 0).grad
  obtain ⟨hc,hk⟩ := factors_positive hs hD
  have htrace := ae_all_iff.mpr fun n => (h.path n).by_time ht
  filter_upwards [htrace,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t heq htime
  have ht' := Ioc_subset_Icc_self htime
  have htU := h.data.raw t ht'
  let w := fun n => stock (rising A a n) η C e (blend n U) t
  have hi (n : ℕ) : Integrable (w n) :=
    (h.path n).stock_int ht' (rising_pos hA a n) hη C e
  have hf : Measurable (stock A η C e U t) := by
    have := htU.meas
    unfold stock escalator cap plane; fun_prop
  have hw : ∀ᵐ x ∂volume, Tendsto (fun n => w n x) atTop (𝓝 (stock A η C e U t x)) := by
    filter_upwards [wash_ae htU.int.locallyIntegrable] with x hx
    unfold w stock escalator cap plane growing
    exact tendsto_const_nhds.mul ((((hx.sub (((tendsto_const_nhds.mul (rising_zero A a)).mul_const
      _).add_const _)).max tendsto_const_nhds)).pow 3)
  have hb (n : ℕ) : (∫ x, w n x) ≤ residual s D L T B U n := by
    have h₁ := (h.average hs n (gauge s T U n)).control ht' (gauge_range hs.1.1 T U n)
      ⟨le_rfl,hη.le⟩ (rising_pos hA a n) hη hs.1 hc hk ha he hC (heq n)
    have hu := h.data.raw 0 ⟨le_rfl,ht⟩
    have h₂ := trace_error hu hu hA ha he h₀ hη C n
    have hv := h₁.trans (h.paid hs hD hB ht' n)
    simp only [gap0,sub_self,abs_zero,integral_zero,mul_zero] at h₂
    unfold w
    linarith only [hv,h₂]
  rw [mul_zero]
  exact (Entropy.pass_budget hi (fun _ => stock_nn _ _ _ _ _ _) hf
    (stock_nn _ _ _ _ _ _) hw hb (h.residual_zero hs B)).2

theorem Motion.on_window (h : Motion s D L M T U Zw)
    (hl : 0 < l) (ht : l < T)
    (hA : 0 < A) (hη : 0 < η) (hs : subcritical E s) (hD : 0 < D)
    (ha : 0 < a) (he : ‖e‖ ≤ a)
    (hC : Rate E s (transportFactor E s D) (divergenceFactor E s D) a L M C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ A*exp (-a*‖z‖))
    (hS : S ⊆ closedBall (0:E) R) :
    box U l T S ≤ (T-l) * window A η C L T e S := by
  have hi := box_finite h.data.meas h.data.raw hl S
  have hh := h.stock_limit (hl.trans ht).le hA hη hs hD ha he hC h₀
  have hv : volume.restrict (Icc l T) ≤ during T :=
    Measure.restrict_mono_set _ (fun _ hx => ⟨hl.trans_le hx.1,hx.2⟩)
  have hw : ∀ᵐ t ∂volume.restrict (Icc l T),
      (∫ x in S, U t x) ≤ window A η C L T e S := by
    filter_upwards [ae_mono hv hh,ae_restrict_mem (μ:=volume) measurableSet_Icc] with t hx ht'
    exact compare_window (h.data.raw t ⟨hl.le.trans ht'.1,ht'.2⟩) hA hη hC.pos ht'.2 hS hx (show (0:ℝ) ≤ η^3 by positivity)
  apply (integral_mono_ae hi (integrableOn_const (measure_Icc_lt_top (μ:=volume)).ne) hw).trans_eq
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ht.le),smul_eq_mul]

#print axioms Motion.stock_limit
#print axioms Motion.on_window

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

/-- A solution of (3.1) in the energy class specified in Theorem 4.1.
Only the initial mass bound, the gradient energy, local first derivatives
of the pressure and L¹ continuity at positive times are used. -/
structure EnergySolution (s D L : ℝ) (U : ℝ → E → ℝ) : Prop where
  equation : ∀ T > 0, ∃ Zw, EnergyPath s D L T U Zw
  trace : ∀ t > 0, Tendsto (fun r => gap0 (U r) (U t)) (𝓝 t) (𝓝 0)

omit [Nontrivial E] in
theorem EnergySolution.space (h : EnergySolution s D L U) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (U t) := by
  obtain ⟨_,hv⟩ := h.equation (t+1) (by linarith)
  exact (hv.slices t ⟨ht,le_add_of_nonneg_right zero_le_one⟩).int

theorem EnergySolution.box_plane (h : EnergySolution s D L U) (hs : subcritical E s)
    (hD : 0 < D) (ha : 0 < a) (hA : 0 < A) (hC : Travel E s D L a A C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ A*exp (-a*‖z‖))
    (he : ‖e‖ ≤ a) (hl : 0 < l) (ht : l < T)
    (hS : S ⊆ closedBall (0:E) R) :
    box U l T S ≤ (T-l)*(∫ x in S, exp (C*T)*plane A e x) := by
  obtain ⟨Z,hpath⟩ := h.equation T (hl.trans ht)
  have hi := h.space 0 le_rfl
  have hv := hpath.motion hs hD (sizeCap_nn E hA a) (mass_from_trace hi hi h₀ ha (by simp [gap0]))
  let F := fun η => (T-l)*window A η C L T e S
  have hc : Continuous F := by unfold F window; fun_prop
  have hh : box U l T S ≤ F 0 := by
    refine ge_of_tendsto (hc.continuousAt.continuousWithinAt (s:=Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact hv.on_window hl ht hA hη hs hD ha he hC h₀ hS
  simpa [F,window,integral_const_mul] using hh

theorem EnergySolution.plane_ae (h : EnergySolution s D L U) (hs : subcritical E s)
    (hD : 0 < D) (ha : 0 < a) (hA : 0 < A) (hC : Travel E s D L a A C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ A*exp (-a*‖z‖))
    (he : ‖e‖ ≤ a) (ht : 0 < T) :
    ∀ᵐ x ∂volume, U T x ≤ exp (C*T)*plane A e x := by
  have hn : ∀ᵐ x : E, ∀ n : ℕ, x ∈ closedBall (0:E) n → U T x ≤ exp (C*T)*plane A e x := by
    apply ae_all_iff.mpr
    intro n
    apply (ae_restrict_iff' measurableSet_closedBall).mp
    have hi := (plane_window (S:=closedBall (0:E) n) Subset.rfl A e).const_mul (exp (C*T))
    refine ae_le_of_forall_setIntegral_le (h.space _ ht.le).integrableOn hi ?_
    intro S hm _
    rw [Measure.restrict_restrict hm]
    let D' := S ∩ closedBall (0:E) n
    have hd : D' ⊆ closedBall (0:E) n := inter_subset_right
    exact left_average ht (continuity_of_windows h.space h.trace D')
      (fun l hl hl' => h.box_plane hs hD ha hA hC h₀ he hl hl' hd)
  filter_upwards [hn] with x hx
  obtain ⟨n,hn'⟩ := exists_nat_gt ‖x‖
  exact hx n (by rw [mem_closedBall,dist_zero_right]; exact hn'.le)

theorem EnergySolution.tail (h : EnergySolution s D L U) (hs : subcritical E s)
    (hD : 0 < D) (ha : 0 < a) (hA : 0 < A) (hC : Travel E s D L a A C)
    (h₀ : ∀ᵐ z ∂volume, U 0 z ≤ A*exp (-a*‖z‖)) (ht : 0 < T) (x : E) :
    precise (U T) x ≤ A * exp (C*T-a*‖x‖) := by
  obtain ⟨e,he,he'⟩ := least_direction ha x
  have hn : ∀ y : E, 0 ≤ exp (C*T)*plane A e y :=
    fun y => mul_nonneg (exp_pos _).le (plane_pos hA _ _).le
  have hl := precise_le (g:=fun y => exp (C*T)*plane A e y)
    (h.plane_ae hs hD ha hA hC h₀ he ht) (by unfold plane; fun_prop) hn x
  apply hl.trans_eq
  rw [plane,he',sub_eq_add_neg,exp_add,neg_mul]
  ring

#print axioms EnergySolution.space
#print axioms EnergySolution.box_plane
#print axioms EnergySolution.plane_ae
#print axioms EnergySolution.tail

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

/-- The coefficient D of the potential (4.11) is fixed by n and s.
The same rate works for the whole energy class. -/
theorem energy_tail (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : subcritical E s) (hD : 0 < D) (ha : 0 < a) (hA : 0 < A) (L : ℝ) :
    ∃ C > (0:ℝ), ∀ U : ℝ → E → ℝ, EnergySolution s D L U →
      (∀ᵐ z ∂volume, U 0 z ≤ A*exp (-a*‖z‖)) → ∀ t > 0,
      precise (U t) =ᵐ[volume] U t ∧ ∀ x, precise (U t) x ≤ A*exp (C*t-a*‖x‖) := by
  obtain ⟨C,hp,hC⟩ := travel_exists E hs hD ha L A
  exact ⟨C,hp,fun _ hU h₀ _ ht => ⟨precise_ae _,hU.tail hs hD ha hA hC h₀ ht⟩⟩

-- claim: E7-t4-2@1
/-- Theorem 4.2, arXiv:1001.0410v2 (2010), p. 13, (4.6).
The equation and energy data are taken directly from Theorem 4.1.
The representative is fixed independently of the direction or time horizon. -/
theorem energy42 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : s ∈ Ioo (0:ℝ) (1/2)) (hD : 0 < D) (ha : 0 < a) (hA : 0 < A) (L : ℝ) :
    ∃ C > (0:ℝ), ∀ U : ℝ → E → ℝ, EnergySolution s D L U →
      (∀ᵐ z ∂volume, U 0 z ≤ A*exp (-a*‖z‖)) → ∀ t > 0,
      precise (U t) =ᵐ[volume] U t ∧ ∀ x, precise (U t) x ≤ A*exp (C*t-a*‖x‖) := by
  have hn : 1 ≤ (finrank ℝ E : ℝ) := by exact_mod_cast finrank_pos (R:=ℝ) (M:=E)
  have h : subcritical E s := ⟨⟨hs.1,hs.2.trans (by norm_num)⟩,by linarith only [hn,hs.2]⟩
  obtain ⟨C,hp,hC⟩ := energy_tail E h hD ha hA L
  exact ⟨C,hp,fun U hU => hC U hU⟩

-- claim: E7-t4-4@1
/-- Theorem 4.4, arXiv:1001.0410v2 (2010), p. 18, (4.16).
The exterior integral uses mass. The uniform estimate also gives an
increasing speed on all finite intervals, including at s = 1/2. -/
theorem energy44 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hn : 2 ≤ finrank ℝ E) (hs : s ∈ Ico (1/2:ℝ) 1)
    (hD : 0 < D) (ha : 0 < a) (hA : 0 < A) (L : ℝ) :
    ∃ C > (0:ℝ), ∃ R : ℝ → ℝ, StrictMono R ∧ (∀ t ≥ 0, 0 < R t) ∧
      ∀ U : ℝ → E → ℝ, EnergySolution s D L U →
      (∀ᵐ z ∂volume, U 0 z ≤ A*exp (-a*‖z‖)) → ∀ t > 0,
      precise (U t) =ᵐ[volume] U t ∧ ∀ x,
        precise (U t) x ≤ A*exp (C*t-a*‖x‖) ∧
        precise (U t) x ≤ A*exp (R t*t-a*‖x‖) := by
  have hn' : 2 ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
  have h : subcritical E s :=
    ⟨⟨lt_of_lt_of_le (by norm_num) hs.1,hs.2⟩,by linarith only [hn',hs.2]⟩
  obtain ⟨C,hp,hC⟩ := energy_tail E h hD ha hA L
  refine ⟨C,hp,fun t => t+C,strictMono_id.add_const _,fun _ ht => add_pos_of_nonneg_of_pos ht hp,?_⟩
  intro U hU h₀ t ht
  obtain ⟨hr,hw⟩ := hC U hU h₀ t ht
  refine ⟨hr,fun x => ⟨hw x,(hw x).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [sq_nonneg t])) hA.le

#print axioms energy_tail
#print axioms energy42
#print axioms energy44

end NonLocalLib.Application.E7Fifth.Viscous
