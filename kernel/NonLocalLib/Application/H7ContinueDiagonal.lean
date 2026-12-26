module

public import NonLocalLib.Application.H7ContinueSpectral
public import NonLocalLib.Application.H7ContinueDuhamel
public import NonLocalLib.Application.H7ContinueSmoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H7 · The vector discrete response
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  {B : OrthonormalBasis ι ℝ E} {p : ι → ℝ} {α : ℝ} {n : ℕ} {v f : ℕ → E}

def diag (B : OrthonormalBasis ι ℝ E) (c : ι → ℝ) (x : E) : E :=
  ∑ i, (c i * ⟪B i,x⟫) • B i

theorem inner_diag (B : OrthonormalBasis ι ℝ E) (c : ι → ℝ) (x : E) (i : ι) :
    ⟪B i,diag B c x⟫ = c i * ⟪B i,x⟫ := by
  classical
  simp [diag,inner_sum,real_inner_smul_right,B.inner_eq_ite]

theorem ext_modes (B : OrthonormalBasis ι ℝ E) {x y : E} (h : ∀ i, ⟪B i,x⟫ = ⟪B i,y⟫) :
    x = y := by
  apply B.repr.injective
  ext i
  exact (B.repr_apply_apply x i).trans ((h i).trans (B.repr_apply_apply y i).symm)

theorem norm_diag {C : ℝ} {c : ι → ℝ} (B : OrthonormalBasis ι ℝ E)
    (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) (x : E) :
    ‖diag B c x‖ ≤ C * ‖x‖ := by
  apply parseval_bound B hC
  intro i
  rw [inner_diag,abs_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)

theorem norm_diag_pulse (B : OrthonormalBasis ι ℝ E)
    (ha : 0 < α) (ha' : α < 1) (hp : ∀ i, 0 ≤ p i) (hn : 0 < n) (x : E) :
    ‖diag B (fun i => pulse α (p i) n) x‖ ≤ (4 / (n:ℝ)) * ‖x‖ := by
  apply norm_diag B (by positivity)
  intro i
  rw [abs_of_nonneg (pulse_nonneg ha ha' (hp i) n),
    le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n => exact pulse_bound ha ha' (hp i) n

theorem vector_centered (ha : 0 < α) (ha' : α < 1) (hp : ∀ i, 0 ≤ p i)
    (he : ∀ j < n, ∀ i, row α (p i) (fun k => ⟪B i,v k⟫) j = p i * ⟪B i,f j⟫)
    (a : E) :
    v n = diag B (fun i => relax α (p i) n) (v 0) +
      diag B (fun i => 1-relax α (p i) n) a +
      ∑ j ∈ range n, diag B (fun i => pulse α (p i) (n-j)) (f j-a) := by
  apply ext_modes B
  intro i
  simp only [inner_add_right,inner_sum,inner_diag,inner_sub_right]
  exact row_centered (v := fun k => ⟪B i,v k⟫) (f := fun j => ⟪B i,f j⟫)
    ha ha' (hp i) (fun j hj => he j hj i) le_rfl ⟪B i,a⟫

theorem norm_centered (ha : 0 < α) (ha' : α < 1) (hp : ∀ i, 0 ≤ p i)
    (he : ∀ j < n, ∀ i, row α (p i) (fun k => ⟪B i,v k⟫) j = p i * ⟪B i,f j⟫)
    (a : E) :
    ‖v n‖ ≤ ‖v 0‖ + ‖a‖ + ∑ j ∈ range n, (4 / (↑(n-j:ℕ):ℝ)) * ‖f j-a‖ := by
  rw [vector_centered ha ha' hp he a]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    ((norm_sum_le _ _).trans (sum_le_sum ?_)))
  · have h₁ (i : ι) : |relax α (p i) n| ≤ 1 := by
      rw [abs_of_nonneg (relax_nonnegative ha ha' (hp i) _)]
      exact relax_le_one ha ha' (hp i) n
    simpa only [one_mul] using norm_diag B zero_le_one h₁ (v 0)
  · have h₂ (i : ι) : |1-relax α (p i) n| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (relax_le_one ha ha' (hp i) n))]
      exact sub_le_self _ (relax_nonnegative ha ha' (hp i) n)
    simpa only [one_mul] using norm_diag B zero_le_one h₂ a
  · exact fun j hj => norm_diag_pulse B ha ha' hp (Nat.sub_pos_of_lt (mem_range.mp hj)) _

#print axioms norm_centered

end NonLocalLib.Application.H7Continue
