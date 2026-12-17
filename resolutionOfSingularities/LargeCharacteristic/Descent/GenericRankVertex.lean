import LargeCharacteristic.Stage.Invariant

noncomputable section

namespace LargeCharacteristic

variable {O : Type*} [CommRing O]

theorem genericRankVertex_monomial_mul (l l' : Fin 1 → ℤ) (a b : O) :
    (Laurent.monomial l a : Laurent O 1) * Laurent.monomial l' b =
      Laurent.monomial (l + l') (a * b) :=
  AddMonoidAlgebra.single_mul_single _ _ _ _

theorem genericRankVertex_monomial_pow (l : Fin 1 → ℤ) (a : O) (k : ℕ) :
    (Laurent.monomial l a : Laurent O 1) ^ k = Laurent.monomial (k • l) (a ^ k) :=
  AddMonoidAlgebra.single_pow _ _ k

theorem genericRankVertex_tau_eq :
    (Laurent.tau 0 : Laurent O 1) = Laurent.monomial (fun _ => 1) 1 := by
  unfold Laurent.tau
  congr 1
  funext i
  fin_cases i
  simp

theorem genericRankVertex_algebraMap (a : O) :
    algebraMap O (Laurent O 1) a = Laurent.monomial 0 a :=
  rfl

theorem genericRankVertex_monomial_add (l : Fin 1 → ℤ) (a b : O) :
    (Laurent.monomial l (a + b) : Laurent O 1) = Laurent.monomial l a + Laurent.monomial l b :=
  AddMonoidAlgebra.single_add _ _ _

theorem genericRankVertex_monomial_zero (l : Fin 1 → ℤ) :
    (Laurent.monomial l (0 : O) : Laurent O 1) = 0 :=
  AddMonoidAlgebra.single_zero _

theorem genericRankVertex_monomial_sum {ι : Type*} (s : Finset ι) (l : Fin 1 → ℤ) (a : ι → O) :
    (Laurent.monomial l (∑ i ∈ s, a i) : Laurent O 1) = ∑ i ∈ s, Laurent.monomial l (a i) :=
  map_sum (AddMonoidAlgebra.singleAddHom l) a s

def genericRankVertexBase {e : ℕ} (Y : Fin e → O) (n : Fin e → ℕ) : Subalgebra O (Laurent O 1) :=
  Algebra.adjoin O ({Laurent.tau 0} ∪
    Set.range (fun j => Laurent.monomial (fun _ => -(n j : ℤ)) (Y j)))

theorem genericRankVertexBase_tau_mem {e : ℕ} (Y : Fin e → O) (n : Fin e → ℕ) :
    (Laurent.tau 0 : Laurent O 1) ∈ genericRankVertexBase Y n :=
  Algebra.subset_adjoin (Set.mem_union_left _ rfl)

theorem genericRankVertexBase_Y_mem {e : ℕ} (Y : Fin e → O) (n : Fin e → ℕ) (j : Fin e) :
    (Laurent.monomial (fun _ => -(n j : ℤ)) (Y j) : Laurent O 1) ∈ genericRankVertexBase Y n :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨j, rfl⟩)

theorem genericRankVertexBase_le {m e : ℕ} (x : Fin m → O) (Y : Fin e → O) (N : ℕ) (n : Fin e → ℕ) :
    genericRankVertexBase Y n ≤ vertexAlgebra x Y N n := by
  refine Algebra.adjoin_mono ?_
  rintro _ (h | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

theorem genericRankVertex_nat_le {e : ℕ} {N : ℕ} (hN : 0 < N) (n : Fin e → ℕ) (l : ℕ) (b : Fin e →₀ ℕ)
    (hb : (l : ℝ) ≤ ∑ j, (b j : ℝ) * ((n j : ℝ) / N)) : N * l ≤ ∑ j, b j * n j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (∑ j, (b j : ℝ) * ((n j : ℝ) / N)) * N = ∑ j, (b j : ℝ) * n j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h2 : ((N * l : ℕ) : ℝ) ≤ ((∑ j, b j * n j : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast h2

theorem genericRankVertex_monomial_mem_base {e : ℕ} {N : ℕ} (hN : 0 < N) (n : Fin e → ℕ)
    (Y : Fin e → O) (l : ℕ) {c : O}
    (hc : c ∈ weightedMonomialIdeal Y (fun j => (n j : ℝ) / N) l) :
    Laurent.monomial (fun _ => -((N * l : ℕ) : ℤ)) c ∈ genericRankVertexBase Y n := by
  unfold weightedMonomialIdeal at hc
  induction hc using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b, hb, rfl⟩ := hg
    have hle := genericRankVertex_nat_le hN n l b (by exact_mod_cast hb)
    have key : Laurent.monomial (fun _ => -((N * l : ℕ) : ℤ)) (∏ j, Y j ^ b j) =
        (∏ j, (Laurent.monomial (fun _ => -(n j : ℤ)) (Y j) : Laurent O 1) ^ b j) *
          Laurent.tau 0 ^ (∑ j, b j * n j - N * l) := by
      simp_rw [genericRankVertex_monomial_pow, genericRankVertex_tau_eq, genericRankVertex_monomial_pow]
      simp only [Laurent.monomial]
      rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1
      funext i
      rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul]
      simp only [Pi.smul_apply, nsmul_eq_mul, mul_one, mul_neg]
      push_cast [hle]
      rw [Finset.sum_neg_distrib]
      ring
    rw [key]
    exact mul_mem (prod_mem fun j _ => pow_mem (genericRankVertexBase_Y_mem Y n j) _)
      (pow_mem (genericRankVertexBase_tau_mem Y n) _)
  | zero => rw [genericRankVertex_monomial_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [genericRankVertex_monomial_add]; exact add_mem ha hb
  | smul r a _ ha =>
    have : (Laurent.monomial (fun _ => -((N * l : ℕ) : ℤ)) (r • a) : Laurent O 1) =
        algebraMap O (Laurent O 1) r * Laurent.monomial (fun _ => -((N * l : ℕ) : ℤ)) a := by
      rw [genericRankVertex_algebraMap, genericRankVertex_monomial_mul, zero_add, smul_eq_mul]
    rw [this]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) ha

theorem genericRankVertex_relation {N μ : ℕ} (xi : O) (c : ℕ → O)
    (h : xi ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * xi ^ (μ - l) = 0) :
    (Laurent.monomial (fun _ => -(N : ℤ)) xi : Laurent O 1) ^ μ +
      ∑ l ∈ Finset.Icc 1 μ, Laurent.monomial (fun _ => -((N * l : ℕ) : ℤ)) (c l) *
        (Laurent.monomial (fun _ => -(N : ℤ)) xi) ^ (μ - l) = 0 := by
  have hterm : ∀ l ∈ Finset.Icc 1 μ, (Laurent.monomial (fun _ => -((N * l : ℕ) : ℤ)) (c l) *
      (Laurent.monomial (fun _ => -(N : ℤ)) xi) ^ (μ - l) : Laurent O 1) =
      Laurent.monomial (fun _ => -((N * μ : ℕ) : ℤ)) (c l * xi ^ (μ - l)) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    rw [genericRankVertex_monomial_pow, genericRankVertex_monomial_mul]
    congr 1
    funext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    push_cast [hl.2]
    ring
  rw [Finset.sum_congr rfl hterm, genericRankVertex_monomial_pow, ← genericRankVertex_monomial_sum]
  have hdeg : (μ • fun _ : Fin 1 => -(N : ℤ)) = fun _ => -((N * μ : ℕ) : ℤ) := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  rw [hdeg, ← genericRankVertex_monomial_add, h, genericRankVertex_monomial_zero]

end LargeCharacteristic
