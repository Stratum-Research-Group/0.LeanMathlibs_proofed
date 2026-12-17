import LargeCharacteristic.Descent.VertexReesMap
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Foundations.FiniteAlgebraRank

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

section WeightIdeal

variable {κ : Type*} [Field κ] {e f : ℕ} (n : Fin e → ℕ)

theorem vertexReesFinite_weightIdeal_antitone {i j : ℤ} (h : i ≤ j) :
    weightedReesWeightIdeal κ (Fin f) n j ≤ weightedReesWeightIdeal κ (Fin f) n i :=
  Ideal.span_mono fun _ ⟨b, hb, hg⟩ => ⟨b, le_trans h hb, hg⟩

theorem vertexReesFinite_X_pow_mem (j : Fin e) (k : ℕ) :
    (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin e ⊕ Fin f) κ) ^ k ∈
      weightedReesWeightIdeal κ (Fin f) n ((k * n j : ℕ) : ℤ) := by
  induction k with
  | zero =>
    rw [pow_zero, weightedReesWeightIdeal_eq_top (by simp)]
    exact Submodule.mem_top
  | succ k ih =>
    rw [pow_succ, show (k + 1) * n j = k * n j + n j by ring, Nat.cast_add]
    exact weightedReesWeightIdeal_mul _ _ (Ideal.mul_mem_mul ih (weightedReesWeightIdeal_X j))

theorem vertexReesFinite_prod_mem (c : Fin e → ℕ) (s : Finset (Fin e)) :
    ∏ j ∈ s, (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin e ⊕ Fin f) κ) ^ c j ∈
      weightedReesWeightIdeal κ (Fin f) n ((∑ j ∈ s, c j * n j : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, weightedReesWeightIdeal_eq_top (by simp)]
    exact Submodule.mem_top
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.cast_add]
    exact weightedReesWeightIdeal_mul _ _
      (Ideal.mul_mem_mul (vertexReesFinite_X_pow_mem n a (c a)) ih)

theorem vertexReesFinite_ideal_le (N l : ℕ) (hN : 0 < N) :
    (Centre.standard (k := κ) (vertexWeightZero (f := f) n N)
        (vertexWeightZero_nonneg n N)).ideal (l : ℝ) ≤
      weightedReesWeightIdeal κ (Fin f) n ((N * l : ℕ) : ℤ) := by
  classical
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  change ∏ s, (MvPowerSeries.X s : MvPowerSeries (Fin e ⊕ Fin f) κ) ^ b s ∈ _
  rw [Fintype.prod_sum_type]
  refine Ideal.mul_mem_right _ _ (vertexReesFinite_weightIdeal_antitone n ?_
    (vertexReesFinite_prod_mem n (fun j => b (Sum.inl j)) Finset.univ))
  change (l : ℝ) ≤ ∑ s, (b s : ℝ) * vertexWeightZero n N s at hb
  rw [Fintype.sum_sum_type] at hb
  simp only [vertexWeightZero, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
    add_zero] at hb
  push_cast at hb
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : ∑ j, (b (Sum.inl j) : ℝ) * ((n j : ℝ) / N) = (∑ j, (b (Sum.inl j) : ℝ) * n j) / N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum, le_div_iff₀ hN'] at hb
  have h3 : ((N * l : ℕ) : ℝ) ≤ ((∑ j, b (Sum.inl j) * n j : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h3

theorem vertexReesFinite_sum_single {R M : Type*} [Semiring R] [AddMonoid M] (a : M)
    (s : Finset ℕ) (c : ℕ → R) :
    ∑ k ∈ s, (AddMonoidAlgebra.single a (c k) : AddMonoidAlgebra R M) =
      AddMonoidAlgebra.single a (∑ k ∈ s, c k) :=
  (map_sum (AddMonoidAlgebra.singleAddHom a) c s).symm

end WeightIdeal

section Finite

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {m e f : ℕ}
  (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

theorem vertexReesFinite_algebraMap_x (i : Fin m) :
    algebraMap (Completion O) (vertexAlgebraE x Y N n) (algebraMap O (Completion O) (x i)) =
      vertexT _ _ N n ^ N * vertexX _ _ N n i := by
  apply Subtype.ext
  change AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (algebraMap O (Completion O) (x i)) =
    (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) (1 : Completion O)) ^ N *
      AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (algebraMap O (Completion O) (x i))
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
  congr 1
  funext k
  fin_cases k
  simp

theorem vertexReesFinite_rToE_single
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (r : weightedReesRing (ResidueField (Completion O)) (Fin f) n) (k : ℤ)
    (a : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
    (h : (r : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))) =
      AddMonoidAlgebra.single k a) :
    ((vertexRToE x Y N n φ hY r : vertexAlgebraE x Y N n) : Laurent (Completion O) 1) =
      AddMonoidAlgebra.single (fun _ => k) (φ a) := by
  rw [vertexRToE_apply, h, vertexReesMap_single]

theorem vertexReesFinite_adjoin_eq_top
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hsurj : Function.Surjective
      (MvPolynomial.eval₂Hom φ fun i => algebraMap O (Completion O) (x i))) :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    Algebra.adjoin (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
      (Set.range (vertexX (fun i => algebraMap O (Completion O) (x i))
        (fun j => algebraMap O (Completion O) (Y j)) N n)) = ⊤ := by
  letI := (vertexRToE x Y N n φ hY).toAlgebra
  obtain ⟨S, hS⟩ : ∃ S : Subalgebra (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
      (vertexAlgebraE x Y N n), S = Algebra.adjoin (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (Set.range (vertexX (fun i => algebraMap O (Completion O) (x i))
          (fun j => algebraMap O (Completion O) (Y j)) N n)) := ⟨_, rfl⟩
  rw [← hS]
  have hX : ∀ i, vertexX (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) N n i ∈ S := fun i => by
    rw [hS]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hR : ∀ r, vertexRToE x Y N n φ hY r ∈ S := fun r => Subalgebra.algebraMap_mem S r
  have hT : vertexT (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) N n ∈ S := by
    convert hR (weightedReesT _ _ n) using 1
    apply Subtype.ext
    rw [vertexReesFinite_rToE_single x Y N n φ hY (weightedReesT _ _ n) 1 1 rfl, map_one]
    change AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) (1 : Completion O) = _
    congr 1
    funext k
    fin_cases k
    rfl
  have hYm : ∀ j, vertexY (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) N n j ∈ S := by
    intro j
    convert hR (weightedReesY _ _ n j) using 1
    apply Subtype.ext
    rw [vertexReesFinite_rToE_single x Y N n φ hY (weightedReesY _ _ n j) (-(n j : ℤ))
      (MvPowerSeries.X (Sum.inl j)) (LaurentPolynomial.single_eq_C_mul_T _ _).symm, hY]
    rfl
  have hφD : ∀ g, algebraMap (Completion O) (vertexAlgebraE x Y N n) (φ g) =
      vertexRToE x Y N n φ hY (algebraMap _ _ g) := by
    intro g
    apply Subtype.ext
    rw [vertexReesFinite_rToE_single x Y N n φ hY _ 0 g rfl]
    rfl
  have hD : ∀ d, algebraMap (Completion O) (vertexAlgebraE x Y N n) d ∈ S := by
    intro d
    obtain ⟨p, rfl⟩ := hsurj d
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.eval₂Hom_C, hφD c]
      exact hR _
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', vertexReesFinite_algebraMap_x]
      exact mul_mem hp (mul_mem (pow_mem hT _) (hX i))
  let T' : Subalgebra (Completion O) (Laurent (Completion O) 1) :=
    { carrier := {z | ∃ w ∈ S, (w : Laurent (Completion O) 1) = z}
      mul_mem' := by
        rintro _ _ ⟨w₁, h₁, rfl⟩ ⟨w₂, h₂, rfl⟩
        exact ⟨w₁ * w₂, mul_mem h₁ h₂, Subalgebra.coe_mul _ _ _⟩
      add_mem' := by
        rintro _ _ ⟨w₁, h₁, rfl⟩ ⟨w₂, h₂, rfl⟩
        exact ⟨w₁ + w₂, add_mem h₁ h₂, Subalgebra.coe_add _ _ _⟩
      algebraMap_mem' := fun d =>
        ⟨algebraMap (Completion O) (vertexAlgebraE x Y N n) d, hD d, Subalgebra.coe_algebraMap _ _⟩ }
  have hle : vertexAlgebraE x Y N n ≤ T' := by
    refine Algebra.adjoin_le ?_
    rintro g ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact ⟨_, hT, rfl⟩
    · exact ⟨_, hX i, rfl⟩
    · exact ⟨_, hYm j, rfl⟩
  rw [eq_top_iff]
  rintro z -
  obtain ⟨w, hw, hwz⟩ := hle z.2
  rwa [← Subtype.ext hwz]

theorem vertexReesFinite_isIntegral
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : IsProjection (Completion O) φ) (htf : IsTorsionFreeVia (Completion O) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (F : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m))
    (hchar : IsCharacteristicSystem (Completion O) φ (fun i => algebraMap O (Completion O) (x i)) F)
    (hadm : F.Admissible 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)))
    (hN : 0 < N) (i : Fin m) :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    IsIntegral (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
      (vertexX (fun i => algebraMap O (Completion O) (x i))
        (fun j => algebraMap O (Completion O) (Y j)) N n i) := by
  letI := (vertexRToE x Y N n φ hY).toAlgebra
  classical
  have hroot : Polynomial.eval₂ φ (algebraMap O (Completion O) (x i)) (F.f i) = 0 := by
    let _ := φ.toAlgebra
    have hfin : Module.Finite (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
      (Completion O) := hφ.finite
    have : IsDomain (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) :=
      NoZeroDivisors.to_isDomain _
    have hχ : projectionCharpoly (Completion O) φ (algebraMap O (Completion O) (x i)) =
        genericCharpoly (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
          (Completion O) (algebraMap O (Completion O) (x i)) := by
      unfold projectionCharpoly
      rw [dif_pos hfin]
    have := aeval_eq_zero_of_torsionFree
      (fun r d hd => htf r d (by rwa [Algebra.smul_def] at hd))
      (algebraMap O (Completion O) (x i)) (F.f i) ((hchar.map_eq i).trans hχ)
    rwa [Polynomial.aeval_def] at this
  have hmem : ∀ k, (F.f i).coeff k ∈ weightedReesWeightIdeal (ResidueField (Completion O)) (Fin f) n
      ((N * (F.deg - k) : ℕ) : ℤ) := by
    intro k
    by_cases hk : k < F.deg
    · have h := hadm.2 i (F.deg - k) (by omega) (by omega)
      rw [show F.deg - (F.deg - k) = k by omega] at h
      simp only [Pi.zero_apply, Polynomial.taylor_zero] at h
      exact vertexReesFinite_ideal_le n N (F.deg - k) hN h
    · rw [show F.deg - k = 0 by omega, Nat.mul_zero, Nat.cast_zero,
        weightedReesWeightIdeal_eq_top le_rfl]
      exact Submodule.mem_top
  let b : ℕ → weightedReesRing (ResidueField (Completion O)) (Fin f) n := fun k =>
    ⟨LaurentPolynomial.C ((F.f i).coeff k) * LaurentPolynomial.T (-((N * (F.deg - k) : ℕ) : ℤ)),
      weightedRees_C_mul_T_mem (by rw [neg_neg]; exact hmem k)⟩
  have hb : ∀ k, ((vertexRToE x Y N n φ hY (b k) : vertexAlgebraE x Y N n) :
      Laurent (Completion O) 1) =
      AddMonoidAlgebra.single (fun _ => -((N * (F.deg - k) : ℕ) : ℤ)) (φ ((F.f i).coeff k)) :=
    fun k => vertexReesFinite_rToE_single x Y N n φ hY _ _ _
      (LaurentPolynomial.single_eq_C_mul_T _ _).symm
  have hb1 : b F.deg = 1 := by
    have h1 : (F.f i).coeff F.deg = 1 := by
      rw [← F.natDegree_eq i]
      exact (F.monic i).coeff_natDegree
    apply Subtype.ext
    simp only [b, h1, Nat.sub_self, Nat.mul_zero, Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero,
      mul_one, map_one, OneMemClass.coe_one]
  have hx' : ((vertexX (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) N n i : vertexAlgebraE x Y N n) :
        Laurent (Completion O) 1) =
      AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (algebraMap O (Completion O) (x i)) := rfl
  have hterm : ∀ k ∈ Finset.range (F.deg + 1),
      AddMonoidAlgebra.single (fun _ : Fin 1 => -((N * (F.deg - k) : ℕ) : ℤ))
          (φ ((F.f i).coeff k)) *
        (AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ))
          (algebraMap O (Completion O) (x i))) ^ k =
      AddMonoidAlgebra.single (fun _ : Fin 1 => -((N * F.deg : ℕ) : ℤ))
        (φ ((F.f i).coeff k) * (algebraMap O (Completion O) (x i)) ^ k) := by
    intro k hk
    have hk' : k ≤ F.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
    congr 1
    funext j
    simp only [Pi.add_apply, Pi.smul_apply]
    push_cast [Nat.cast_sub hk']
    ring
  refine ⟨∑ k ∈ Finset.range (F.deg + 1), Polynomial.C (b k) * Polynomial.X ^ k, ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one F.deg
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    · rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_self _)), hb1]
  · rw [Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, RingHom.algebraMap_toAlgebra, hb, hx']
    rw [Finset.sum_congr rfl hterm, vertexReesFinite_sum_single,
      ← Polynomial.eval₂_eq_sum_range' φ (by rw [F.natDegree_eq i]; exact Nat.lt_succ_self _),
      hroot, AddMonoidAlgebra.single_zero]

theorem vertexReesFinite_finite
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : IsProjection (Completion O) φ) (htf : IsTorsionFreeVia (Completion O) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hsurj : Function.Surjective
      (MvPolynomial.eval₂Hom φ fun i => algebraMap O (Completion O) (x i)))
    (F : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m))
    (hchar : IsCharacteristicSystem (Completion O) φ (fun i => algebraMap O (Completion O) (x i)) F)
    (hadm : F.Admissible 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)))
    (hN : 0 < N) :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    Module.Finite (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
      (vertexAlgebraE x Y N n) := by
  letI := (vertexRToE x Y N n φ hY).toAlgebra
  have h := fg_adjoin_of_finite (R := weightedReesRing (ResidueField (Completion O)) (Fin f) n)
    (Set.finite_range (vertexX (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) N n)) (by
      rintro _ ⟨i, rfl⟩
      exact vertexReesFinite_isIntegral x Y N n φ hφ htf hY F hchar hadm hN i)
  rw [vertexReesFinite_adjoin_eq_top x Y N n φ hY hsurj, Algebra.top_toSubmodule] at h
  exact ⟨h⟩

end Finite

end Descent

end LargeCharacteristic

end
