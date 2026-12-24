module

public import NonLocalLib.Kernel.LinearEvolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Block evolution of displacement and velocity

The abstract block generator (u,v) ↦ (v,A u) acts on a product with
the maximum norm. A forcing in the first component also accommodates
displacements with a prescribed velocity correction.
-/

@[expose] public section

open Set MeasureTheory

noncomputable section

namespace NonLocalLib.Kernel.SecondOrder

open LinearEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t L B M : ℝ} {A : E →L[ℝ] E} {x y : E} {u v b c : ℝ → E}

def block (A : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.snd ℝ E E).prod (A.comp (ContinuousLinearMap.fst ℝ E E))

theorem block_norm (hA : ‖A‖ ≤ L) : ‖block A‖ ≤ max 1 L := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left zero_le_one)
  intro z
  change ‖(z.2, A z.1)‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_snd_le z).trans
      (le_mul_of_one_le_left (norm_nonneg z) (le_max_left 1 L))
  · exact (A.le_of_opNorm_le hA z.1).trans
      (mul_le_mul (le_max_right 1 L) (norm_fst_le z) (norm_nonneg _)
        (le_max_of_le_left zero_le_one))

/-- The velocity correction c is zero for a classical second-order equation. -/
structure System (A : E →L[ℝ] E) (c b : ℝ → E) (x y : E) (T : ℝ)
    (u v : ℝ → E) : Prop where
  position : u 0 = x
  velocity : v 0 = y
  first : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t + c t) (Icc 0 T) t
  second : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (A (u t) + b t) (Icc 0 T) t

theorem System.pair (h : System A c b x y T u v) :
    Solves (block A) (fun t => (c t, b t)) (x, y) T (fun t => (u t, v t)) :=
  ⟨Prod.ext h.position h.velocity, fun t ht => (h.first t ht).prodMk (h.second t ht)⟩

theorem System.continuous_position (h : System A c b x y T u v) :
    ContinuousOn u (Icc 0 T) := fun t ht => (h.first t ht).continuousWithinAt

theorem System.continuous_velocity (h : System A c b x y T u v) :
    ContinuousOn v (Icc 0 T) := fun t ht => (h.second t ht).continuousWithinAt

def trajectory (A : E →L[ℝ] E) (c b : ℝ → E) (x y : E) :=
  response (block A) (fun t => (c t, b t)) (x, y)

variable [CompleteSpace E]

theorem trajectory_system (A : E →L[ℝ] E) (hc : ContinuousOn c (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (x y : E) :
    System A c b x y T (fun t => (trajectory A c b x y t).1)
      (fun t => (trajectory A c b x y t).2) := by
  have h := response_solves (block A) (hc.prodMk hb) (x, y)
  exact ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1,
    fun t ht => (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht),
    fun t ht => (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)⟩

theorem System.eq_trajectory (h : System A c b x y T u v)
    (hc : ContinuousOn c (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) :
    EqOn (fun t => (u t, v t)) (trajectory A c b x y) (Icc 0 T) :=
  h.pair.eq_response (hc.prodMk hb)

theorem System.unique {u' v' : ℝ → E} (h : System A c b x y T u v)
    (h' : System A c b x y T u' v')
    (hc : ContinuousOn c (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) :
    EqOn u u' (Icc 0 T) ∧ EqOn v v' (Icc 0 T) := by
  have he := (h.eq_trajectory hc hb).trans (h'.eq_trajectory hc hb).symm
  exact ⟨fun _ ht => congrArg Prod.fst (he ht), fun _ ht => congrArg Prod.snd (he ht)⟩

theorem System.bound (h : System A c b x y T u v)
    (hc : ContinuousOn c (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hA : ‖A‖ ≤ L) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (hf : ∀ r ∈ Icc 0 T, ‖c r‖ ≤ B) (hg : ∀ r ∈ Icc 0 T, ‖b r‖ ≤ B)
    (ht : t ∈ Icc 0 T) :
    max ‖u t‖ ‖v t‖ ≤ Real.exp (max 1 L * T) * (M + T * B) := by
  have h₀ : ‖(x,y)‖ ≤ M := by rw [Prod.norm_def]; exact max_le hx hy
  have h₁ (r : ℝ) (hr : r ∈ Icc 0 T) : ‖(c r,b r)‖ ≤ B := by
    rw [Prod.norm_def]
    exact max_le (hf r hr) (hg r hr)
  have he : (u t, v t) = trajectory A c b x y t := h.eq_trajectory hc hb ht
  change ‖(u t, v t)‖ ≤ _
  rw [he]
  exact response_bound (block_norm hA) (hc.prodMk hb) h₀ h₁ ht

/-- The two position blocks of the homogeneous propagator. -/
def cosine (A : E →L[ℝ] E) (t : ℝ) (x : E) : E := (prop (block A) t (x, 0)).1

def sine (A : E →L[ℝ] E) (t : ℝ) (y : E) : E := (prop (block A) t (0, y)).1

theorem System.displacement (h : System A 0 b x y T u v)
    (hb : ContinuousOn b (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    u t = cosine A t x + sine A t y + ∫ r in (0 : ℝ)..t, sine A (t-r) (b r) := by
  let f := fun s => ((0 : E), b s)
  let g := fun s => prop (block A) (t-s) (f s)
  have hf : ContinuousOn f (Icc 0 T) := continuousOn_const.prodMk hb
  have hi : IntervalIntegrable g volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    have hc : Continuous (fun s : ℝ => prop (block A) (t-s)) :=
      (prop_continuous (block A)).comp
        (show Continuous (fun s : ℝ => t - s) from continuous_const.sub continuous_id)
    exact (hc.continuousOn.clm_apply hf).mono (Icc_subset_Icc_right ht.2)
  have he : (u t, v t) = response (block A) f (x, y) t := h.pair.eq_response hf ht
  rw [duhamel _ hf _ ht, show (x, y) = (x, (0 : E)) + (0, y) by simp, map_add] at he
  have hfirst := congrArg (ContinuousLinearMap.fst ℝ E E) he
  rw [map_add, map_add, ← (ContinuousLinearMap.fst ℝ E E).intervalIntegral_comp_comm hi] at hfirst
  exact hfirst

end NonLocalLib.Kernel.SecondOrder
