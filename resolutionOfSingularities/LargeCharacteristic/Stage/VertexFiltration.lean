import LargeCharacteristic.Stage.CotangentClasses
import LargeCharacteristic.Stage.Invariant

noncomputable section

open IsLocalRing

namespace LargeCharacteristic

section Monomials

variable {O : Type*} [CommRing O] {m₀ e₀ : ℕ} (x : Fin m₀ → O) (Y : Fin e₀ → O) (N : ℕ)
  (n : Fin e₀ → ℕ)

def vertexFiltrationM (t : ℝ) : Ideal O :=
  Ideal.span {g | ∃ (α : Fin m₀ →₀ ℕ) (β : Fin e₀ →₀ ℕ),
    t ≤ (N : ℝ) * ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (n j : ℝ) ∧
      g = (∏ i, x i ^ α i) * ∏ j, Y j ^ β j}

theorem vertexFiltrationM_antitone {t t' : ℝ} (h : t ≤ t') : vertexFiltrationM x Y N n t' ≤ vertexFiltrationM x Y N n t := by
  refine Ideal.span_mono ?_
  rintro g ⟨α, β, hw, rfl⟩
  exact ⟨α, β, h.trans hw, rfl⟩

theorem vertexFiltrationM_eq_top {t : ℝ} (h : t ≤ 0) : vertexFiltrationM x Y N n t = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, 0, by simpa using h, by simp⟩

theorem vertexFiltrationM_mul (t t' : ℝ) :
    vertexFiltrationM x Y N n t * vertexFiltrationM x Y N n t' ≤ vertexFiltrationM x Y N n (t + t') := by
  unfold vertexFiltrationM
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨_, ⟨α, β, hw, rfl⟩, _, ⟨α', β', hw', rfl⟩, rfl⟩
  refine ⟨α + α', β + β', ?_, ?_⟩
  · simp only [Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
    linarith
  · simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    ring

theorem vertexFiltrationM_x_mem (i : Fin m₀) : x i ∈ vertexFiltrationM x Y N n N := by
  classical
  refine Ideal.subset_span ⟨Finsupp.single i 1, 0, ?_, ?_⟩
  · rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [Ne.symm hi']) (by simp)]
    simp
  · rw [Finset.prod_eq_single i (fun i' _ hi' => by simp [Ne.symm hi']) (by simp)]
    simp

theorem vertexFiltrationM_monomial_mem (β : Fin e₀ →₀ ℕ) :
    ∏ j, Y j ^ β j ∈ vertexFiltrationM x Y N n (∑ j, (β j : ℝ) * (n j : ℝ)) :=
  Ideal.subset_span ⟨0, β, by simp, by simp⟩

theorem vertexFiltrationM_lift_le (w : Fin e₀ → ℝ) (hn : ∀ j, (n j : ℝ) = N * w j) {b : ℝ} (hb1 : b ≤ 1) :
    Ideal.span (Set.range x) ⊔ weightedMonomialIdeal Y w b ≤ vertexFiltrationM x Y N n (N * b) := by
  refine sup_le ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact vertexFiltrationM_antitone x Y N n (mul_le_of_le_one_right (Nat.cast_nonneg _) hb1) (vertexFiltrationM_x_mem x Y N n i)
  · unfold weightedMonomialIdeal
    rw [Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    refine vertexFiltrationM_antitone x Y N n ?_ (vertexFiltrationM_monomial_mem x Y N n β)
    have : ∑ j, (β j : ℝ) * (n j : ℝ) = N * ∑ j, (β j : ℝ) * w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hn j]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _)

end Monomials

section Vertex

variable {O : Type*} [CommRing O] {m₀ e₀ : ℕ} (x : Fin m₀ → O) (Y : Fin e₀ → O) (N : ℕ)
  (n : Fin e₀ → ℕ)

theorem vertexFiltration_single_mul_single (a b : ℤ) (u v : O) :
    (AddMonoidAlgebra.single (fun _ : Fin 1 => a) u : Laurent O 1) *
        AddMonoidAlgebra.single (fun _ => b) v =
      AddMonoidAlgebra.single (fun _ => a + b) (u * v) := by
  rw [AddMonoidAlgebra.single_mul_single]
  rfl

theorem vertexFiltration_T_eq : (vertexT x Y N n : Laurent O 1) = AddMonoidAlgebra.single (fun _ => 1) 1 := by
  change Laurent.monomial (Pi.single 0 1) 1 = _
  congr 1
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem vertexFiltration_single_pow (a : ℤ) (u : O) (m : ℕ) :
    (AddMonoidAlgebra.single (fun _ : Fin 1 => a) u : Laurent O 1) ^ m =
      AddMonoidAlgebra.single (fun _ => (m : ℤ) * a) (u ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ m ih =>
    rw [pow_succ, ih, vertexFiltration_single_mul_single, pow_succ]
    congr 2
    push_cast
    ring

theorem vertexFiltration_prod_single {ι : Type*} (s : Finset ι) (a : ι → ℤ) (u : ι → O) :
    ∏ i ∈ s, (AddMonoidAlgebra.single (fun _ : Fin 1 => a i) (u i) : Laurent O 1) =
      AddMonoidAlgebra.single (fun _ => ∑ i ∈ s, a i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, vertexFiltration_single_mul_single, Finset.sum_insert hi,
      Finset.prod_insert hi]

theorem vertexFiltration_monomial_eq (k : ℤ) (α : Fin m₀ →₀ ℕ) (β : Fin e₀ →₀ ℕ) (m : ℕ)
    (hm : (m : ℤ) = k + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (n j : ℤ)) :
    (AddMonoidAlgebra.single (fun _ => k) ((∏ i, x i ^ α i) * ∏ j, Y j ^ β j) : Laurent O 1) =
      (∏ i, (AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ)) (x i)) ^ α i) *
        (∏ j, (AddMonoidAlgebra.single (fun _ : Fin 1 => -(n j : ℤ)) (Y j)) ^ β j) *
          (AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ℤ)) 1) ^ m := by
  simp only [vertexFiltration_single_pow, vertexFiltration_prod_single, vertexFiltration_single_mul_single, one_pow, mul_one]
  congr 1
  funext _
  rw [hm]
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib]
  rw [Finset.mul_sum]
  have : ∑ i, (α i : ℤ) * (N : ℤ) = ∑ i, (N : ℤ) * (α i : ℤ) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]
  ring

theorem vertexFiltration_single_mem {k : ℤ} {g : O} (hg : g ∈ vertexFiltrationM x Y N n (-k : ℝ)) :
    (AddMonoidAlgebra.single (fun _ => k) g : Laurent O 1) ∈ vertexAlgebra x Y N n := by
  classical
  have hC : ∀ c : O, (AddMonoidAlgebra.single (fun _ : Fin 1 => (0 : ℤ)) c : Laurent O 1) ∈
      vertexAlgebra x Y N n := fun c => (vertexAlgebra x Y N n).algebraMap_mem c
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, β, hw, rfl⟩ := hg
    have hw' : (0 : ℤ) ≤ k + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (n j : ℤ) := by
      have : ((0 : ℤ) : ℝ) ≤ ((k + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (n j : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    set m := (k + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (n j : ℤ)).toNat with hm
    have hmz : (m : ℤ) = k + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (n j : ℤ) := Int.toNat_of_nonneg hw'
    have key : (AddMonoidAlgebra.single (fun _ => k) ((∏ i, x i ^ α i) * ∏ j, Y j ^ β j) :
        Laurent O 1) = (∏ i, (AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ)) (x i)) ^ α i) *
          (∏ j, (AddMonoidAlgebra.single (fun _ : Fin 1 => -(n j : ℤ)) (Y j)) ^ β j) *
            (AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ℤ)) 1) ^ m := by
      simp only [vertexFiltration_single_pow, vertexFiltration_prod_single, vertexFiltration_single_mul_single, one_pow, mul_one]
      congr 1
      funext _
      rw [hmz]
      simp only [mul_neg, mul_one, Finset.sum_neg_distrib]
      rw [Finset.mul_sum]
      have : ∑ i, (α i : ℤ) * (N : ℤ) = ∑ i, (N : ℤ) * (α i : ℤ) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this]
      ring
    rw [key]
    refine mul_mem (mul_mem (prod_mem fun i _ => pow_mem (vertexX x Y N n i).2 _)
      (prod_mem fun j _ => pow_mem (vertexY x Y N n j).2 _)) (pow_mem ?_ _)
    rw [← vertexFiltration_T_eq]
    exact (vertexT x Y N n).2
  | zero => simpa using zero_mem (vertexAlgebra x Y N n)
  | add a b _ _ ha hb =>
    rw [AddMonoidAlgebra.single_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [smul_eq_mul]
    have h1 : (AddMonoidAlgebra.single (fun _ => k) (c * a) : Laurent O 1) =
        AddMonoidAlgebra.single (fun _ : Fin 1 => (0 : ℤ)) c * AddMonoidAlgebra.single (fun _ => k) a := by
      rw [vertexFiltration_single_mul_single, zero_add]
    rw [h1]
    exact mul_mem (hC c) ha

end Vertex

end LargeCharacteristic

end
