import LargeCharacteristic.Descent.VertexReesMap
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Foundations.FiniteAlgebraRank

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing LaurentPolynomial

section Integral

private theorem vertexIntegral_mem_ideal {κ : Type*} [Field κ] {e f : ℕ} (n : Fin e → ℕ)
    {k : ℕ} (hk : 1 ≤ k) {g : MvPowerSeries (Fin e ⊕ Fin f) κ}
    (hg : g ∈ weightedReesWeightIdeal κ (Fin f) n k)
    (hR : C g * T (-(k : ℤ)) ∈ weightedReesRing κ (Fin f) n) :
    (⟨C g * T (-(k : ℤ)), hR⟩ : weightedReesRing κ (Fin f) n) ∈ weightedReesIdeal κ (Fin f) n := by
  have hmemR : ∀ a ∈ weightedReesWeightIdeal κ (Fin f) n k,
      C a * T (-(k : ℤ)) ∈ weightedReesRing κ (Fin f) n := fun a ha =>
    weightedRees_C_mul_T_mem (by rwa [neg_neg])
  refine Submodule.span_induction (p := fun g hg => ∀ hR : C g * T (-(k : ℤ)) ∈
      weightedReesRing κ (Fin f) n,
      (⟨C g * T (-(k : ℤ)), hR⟩ : weightedReesRing κ (Fin f) n) ∈ weightedReesIdeal κ (Fin f) n)
    ?_ ?_ ?_ ?_ hg hR
  · rintro _ ⟨b, hb, rfl⟩ hR
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp only [Finsupp.sum_zero_index, Nat.cast_zero] at hb
      omega
    obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
      by_contra h
      push Not at h
      exact hb0 (Finsupp.ext h)
    have hle : Finsupp.single s 1 ≤ b := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hs)
    have hbb : b = Finsupp.single s 1 + (b - Finsupp.single s 1) := (add_tsub_cancel_of_le hle).symm
    have hw : ((b.sum fun s m => m * n s : ℕ) : ℤ) =
        (n s : ℤ) + (((b - Finsupp.single s 1).sum fun s m => m * n s : ℕ) : ℤ) := by
      conv_lhs => rw [hbb]
      rw [weightedReesWeight_add, Finsupp.sum_single_index (zero_mul _)]
      push_cast
      ring
    have hmem' : C (MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl (b - Finsupp.single s 1)) 1) *
        T (-(k : ℤ) + n s) ∈ weightedReesRing κ (Fin f) n :=
      weightedRees_C_monomial_mul_T_mem _ (by omega)
    have heq : (⟨C (MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl b) 1) * T (-(k : ℤ)), hR⟩ :
        weightedReesRing κ (Fin f) n) = weightedReesY κ (Fin f) n s * ⟨_, hmem'⟩ := by
      apply Subtype.ext
      simp only [weightedReesY, Subalgebra.coe_mul]
      have hXm : (MvPowerSeries.X (Sum.inl s) : MvPowerSeries (Fin e ⊕ Fin f) κ) *
          MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl (b - Finsupp.single s 1)) 1 =
          MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl b) 1 := by
        rw [show (MvPowerSeries.X (Sum.inl s) : MvPowerSeries (Fin e ⊕ Fin f) κ) =
            MvPowerSeries.monomial (Finsupp.single (Sum.inl s) 1) 1 from rfl,
          MvPowerSeries.monomial_mul_monomial, one_mul, ← Finsupp.mapDomain_single,
          ← Finsupp.mapDomain_add, ← hbb]
      rw [← hXm, map_mul, mul_mul_mul_comm, ← T_add]
      congr 2
      ring
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr ⟨s, rfl⟩))
  · intro hR
    have : (⟨C 0 * T (-(k : ℤ)), hR⟩ : weightedReesRing κ (Fin f) n) = 0 := by
      apply Subtype.ext
      simp
    rw [this]
    exact Ideal.zero_mem _
  · intro a b ha hb iha ihb hR
    have : (⟨C (a + b) * T (-(k : ℤ)), hR⟩ : weightedReesRing κ (Fin f) n) =
        ⟨C a * T (-(k : ℤ)), hmemR a ha⟩ + ⟨C b * T (-(k : ℤ)), hmemR b hb⟩ := by
      apply Subtype.ext
      simp [add_mul]
    rw [this]
    exact Ideal.add_mem _ (iha _) (ihb _)
  · intro c a ha iha hR
    have : (⟨C (c • a) * T (-(k : ℤ)), hR⟩ : weightedReesRing κ (Fin f) n) =
        algebraMap (MvPowerSeries (Fin e ⊕ Fin f) κ) (weightedReesRing κ (Fin f) n) c *
          ⟨C a * T (-(k : ℤ)), hmemR a ha⟩ := by
      apply Subtype.ext
      simp only [smul_eq_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
        LaurentPolynomial.C_eq_algebraMap, mul_assoc]
    rw [this]
    exact Ideal.mul_mem_left _ _ (iha _)

private theorem vertexIntegral_ideal_le {κ : Type*} [Field κ] {e f : ℕ} (n : Fin e → ℕ) (N : ℕ)
    (hN : 0 < N) (l : ℕ) :
    (Centre.standard (σ := Fin e ⊕ Fin f) (k := κ) (vertexWeightZero n N)
      (vertexWeightZero_nonneg n N)).ideal (l : ℝ) ≤
      weightedReesWeightIdeal κ (Fin f) n ((N * l : ℕ) : ℤ) := by
  classical
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  let bY : Fin e →₀ ℕ := Finsupp.comapDomain Sum.inl b Sum.inl_injective.injOn
  have hbY : ∀ j, bY j = b (Sum.inl j) := fun j => Finsupp.comapDomain_apply _ _ _ _
  have hle : Finsupp.mapDomain Sum.inl bY ≤ b := by
    intro t
    rcases t with j | t
    · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, hbY]
    · rw [Finsupp.mapDomain_notin_range _ _ (by simp)]
      exact Nat.zero_le _
  have hsplit : (MvPowerSeries.monomial b (1 : κ) : MvPowerSeries (Fin e ⊕ Fin f) κ) =
      MvPowerSeries.monomial (Finsupp.mapDomain Sum.inl bY) 1 *
        MvPowerSeries.monomial (b - Finsupp.mapDomain Sum.inl bY) 1 := by
    rw [MvPowerSeries.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
  have hweight : (((N * l : ℕ) : ℤ)) ≤ ((bY.sum fun s m => m * n s : ℕ) : ℤ) := by
    have h1 : exponentWeight (vertexWeightZero n N) b =
        (∑ j, (b (Sum.inl j) * n j : ℕ) : ℝ) / N := by
      simp only [exponentWeight, Fintype.sum_sum_type, vertexWeightZero, Sum.elim_inl,
        Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    have hb' : (l : ℝ) ≤ exponentWeight (vertexWeightZero n N) b := hb
    rw [h1, le_div_iff₀ (by exact_mod_cast hN)] at hb'
    have h2 : (bY.sum fun s m => m * n s) = ∑ j, b (Sum.inl j) * n j := by
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      exact Finset.sum_congr rfl fun j _ => by rw [hbY]
    rw [h2]
    have h3 : ((N * l : ℕ) : ℝ) ≤ ((∑ j, b (Sum.inl j) * n j : ℕ) : ℝ) := by
      push_cast at hb' ⊢
      linarith
    exact_mod_cast h3
  show familyMonomial MvPowerSeries.X b ∈ _
  rw [familyMonomial, centreIdeal_prod_X_pow, hsplit]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨bY, hweight, rfl⟩)

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {m e f : ℕ}
  (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

theorem vertexRees_integral
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : IsProjection (Completion O) φ) (htf : IsTorsionFreeVia (Completion O) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) = algebraMap O (Completion O) (u t))
    (F : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m))
    (hchar : IsCharacteristicSystem (Completion O) φ (fun i => algebraMap O (Completion O) (x i)) F)
    (hadm : F.Admissible 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)))
    (hN : 0 < N) :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n).map
        (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
          (vertexAlgebraE x Y N n)) ≤ vertexIdealE x Y u N n ∧
      ∃ k : ℕ, vertexIdealE x Y u N n ^ k ≤
        (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n).map
          (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
            (vertexAlgebraE x Y N n)) := by
  classical
  letI := (vertexRToE x Y N n φ hY).toAlgebra

  have hT : vertexRToE x Y N n φ hY (weightedReesT (ResidueField (Completion O)) (Fin f) n) =
      vertexT _ _ N n := by
    apply Subtype.ext
    rw [vertexRToE_apply]
    change vertexReesMap φ (AddMonoidAlgebra.single 1 1) = _
    rw [vertexReesMap_single, map_one]
    simp only [vertexT, Laurent.tau, Laurent.monomial]
    congr 1
    funext i
    fin_cases i
    rfl
  have hYs : ∀ s, vertexRToE x Y N n φ hY (weightedReesY (ResidueField (Completion O)) (Fin f) n s) =
      vertexY _ _ N n s := by
    intro s
    apply Subtype.ext
    rw [vertexRToE_apply]
    change vertexReesMap φ (C (MvPowerSeries.X (Sum.inl s)) * T (-(n s : ℤ))) = _
    rw [← LaurentPolynomial.single_eq_C_mul_T, vertexReesMap_single, hY]
    rfl
  have hU : ∀ t, vertexRToE x Y N n φ hY (weightedReesU (ResidueField (Completion O)) (Fin f) n t) =
      algebraMap (Completion O) (vertexAlgebraE x Y N n) (algebraMap O (Completion O) (u t)) := by
    intro t
    apply Subtype.ext
    rw [vertexRToE_apply]
    change vertexReesMap φ (AddMonoidAlgebra.single 0 (MvPowerSeries.X (Sum.inr t))) = _
    rw [vertexReesMap_single, hu]
    rfl
  set J := (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n).map
    (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
      (vertexAlgebraE x Y N n)) with hJ
  have hJT : vertexT _ _ N n ∈ J := by
    rw [← hT]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inr rfl)))
  have hJY : ∀ s, vertexY _ _ N n s ∈ J := fun s => by
    rw [← hYs]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨s, rfl⟩))
  have hJU : ∀ t, algebraMap (Completion O) (vertexAlgebraE x Y N n)
      (algebraMap O (Completion O) (u t)) ∈ J := fun t => by
    rw [← hU]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inl ⟨t, rfl⟩)))
  refine ⟨?_, ?_⟩
  · rw [hJ, Ideal.map_le_iff_le_comap, weightedReesIdeal, Ideal.span_le]
    rintro _ ((⟨t, rfl⟩ | h) | ⟨s, rfl⟩)
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      show vertexRToE x Y N n φ hY _ ∈ _
      rw [hU]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨t, rfl⟩)))
    · rw [Set.mem_singleton_iff] at h
      subst h
      rw [SetLike.mem_coe, Ideal.mem_comap]
      show vertexRToE x Y N n φ hY _ ∈ _
      rw [hT]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      show vertexRToE x Y N n φ hY _ ∈ _
      rw [hYs]
      exact Ideal.subset_span (Or.inr ⟨s, rfl⟩)

  have hX : ∀ i, vertexX _ _ N n i ∈ J.radical := by
    intro i
    letI := φ.toAlgebra
    have : IsDomain (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) :=
      NoZeroDivisors.to_isDomain _
    have hfin : Module.Finite (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
        (Completion O) := hφ.finite
    set P := F.f i with hPdef
    set μ := F.deg with hμdef
    set y := algebraMap O (Completion O) (x i) with hydef
    have hP : P.map (algebraMap _ (FractionRing (MvPowerSeries (Fin e ⊕ Fin f)
        (ResidueField (Completion O))))) =
        genericCharpoly (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
          (Completion O) y := by
      rw [hPdef, hchar.map_eq i, projectionCharpoly, dif_pos hfin]
    have hroot : Polynomial.eval₂ φ y P = 0 := by
      have h := aeval_eq_zero_of_torsionFree
        (fun r d h => htf r d (by rwa [Algebra.smul_def] at h)) y P hP
      rwa [Polynomial.aeval_def] at h
    have hdeg : P.natDegree = μ := F.natDegree_eq i
    have hlead : P.coeff μ = 1 := by
      rw [← hdeg]
      exact (F.monic i).coeff_natDegree
    have hck : ∀ k < μ, P.coeff k ∈
        weightedReesWeightIdeal (ResidueField (Completion O)) (Fin f) n ((N * (μ - k) : ℕ) : ℤ) := by
      intro k hk
      have h := hadm.2 i (μ - k) (by omega) (by omega)
      rw [Pi.zero_apply, Polynomial.taylor_zero, ← hμdef, ← hPdef, Nat.sub_sub_self hk.le] at h
      exact vertexIntegral_ideal_le n N hN (μ - k) (by exact_mod_cast h)
    have hRk : ∀ k < μ, C (P.coeff k) * T (-((N * (μ - k) : ℕ) : ℤ)) ∈
        weightedReesRing (ResidueField (Completion O)) (Fin f) n := fun k hk =>
      weightedRees_C_mul_T_mem (by rw [neg_neg]; exact hck k hk)
    let s : ℕ → weightedReesRing (ResidueField (Completion O)) (Fin f) n := fun k =>
      if hk : k < μ then ⟨C (P.coeff k) * T (-((N * (μ - k) : ℕ) : ℤ)), hRk k hk⟩ else 0
    have hsI : ∀ k ∈ Finset.range μ, s k ∈ weightedReesIdeal (ResidueField (Completion O)) (Fin f) n := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [s, dif_pos hk']
      exact vertexIntegral_mem_ideal n (k := N * (μ - k))
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) (hck k hk') _

    have hdeg1 : ∀ k ≤ μ, (fun _ : Fin 1 => -((N * (μ - k) : ℕ) : ℤ)) + k • (fun _ => -(N : ℤ)) =
        μ • (fun _ : Fin 1 => -(N : ℤ)) := by
      intro k hk
      funext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast [Nat.cast_sub hk]
      ring
    have hterm : ∀ k < μ,
        ((vertexRToE x Y N n φ hY (s k) * vertexX _ _ N n i ^ k : vertexAlgebraE x Y N n) :
          Laurent (Completion O) 1) =
        AddMonoidAlgebra.single (μ • fun _ : Fin 1 => -(N : ℤ)) (φ (P.coeff k) * y ^ k) := by
      intro k hk
      simp only [s, dif_pos hk, Subalgebra.coe_mul, Subalgebra.coe_pow, vertexRToE_apply]
      rw [← LaurentPolynomial.single_eq_C_mul_T, vertexReesMap_single]
      simp only [vertexX, Laurent.monomial]
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, hdeg1 k hk.le]
    have hxpow : ((vertexX _ _ N n i ^ μ : vertexAlgebraE x Y N n) : Laurent (Completion O) 1) =
        AddMonoidAlgebra.single (μ • fun _ : Fin 1 => -(N : ℤ)) (y ^ μ) := by
      simp only [Subalgebra.coe_pow, vertexX, Laurent.monomial]
      rw [AddMonoidAlgebra.single_pow]
    have hsum : Polynomial.eval₂ φ y P = (∑ k ∈ Finset.range μ, φ (P.coeff k) * y ^ k) + y ^ μ := by
      rw [Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ, hlead, map_one, one_mul]
    have hsingle : ∀ (a : Fin 1 → ℤ) (g : ℕ → Completion O) (S : Finset ℕ),
        ∑ k ∈ S, AddMonoidAlgebra.single a (g k) = AddMonoidAlgebra.single a (∑ k ∈ S, g k) := by
      intro a g S
      induction S using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.single_zero]
      | insert j S hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, AddMonoidAlgebra.single_add]
    have hid : vertexX _ _ N n i ^ μ =
        -∑ k ∈ Finset.range μ, vertexRToE x Y N n φ hY (s k) * vertexX _ _ N n i ^ k := by
      apply Subtype.ext
      rw [NegMemClass.coe_neg, AddSubmonoidClass.coe_finsetSum, hxpow,
        Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk),
        hsingle, eq_neg_iff_add_eq_zero, ← AddMonoidAlgebra.single_add, add_comm, ← hsum, hroot,
        AddMonoidAlgebra.single_zero]
    refine ⟨μ, ?_⟩
    rw [hid]
    refine (Ideal.neg_mem_iff _).mpr (Ideal.sum_mem _ fun k hk => Ideal.mul_mem_right _ _ ?_)
    exact Ideal.mem_map_of_mem _ (hsI k hk)

  have hfg : (vertexIdealE x Y u N n).FG := by
    refine Submodule.fg_span ?_
    exact (((Set.finite_range _).union (Set.finite_singleton _)).union
      (Set.finite_range _)).union (Set.finite_range _)
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ hfg
  rw [vertexIdealE, Ideal.span_le]
  rintro _ (((⟨t, rfl⟩ | h) | ⟨i, rfl⟩) | ⟨s, rfl⟩)
  · exact Ideal.le_radical (hJU t)
  · rw [Set.mem_singleton_iff] at h
    subst h
    exact Ideal.le_radical hJT
  · exact hX i
  · exact Ideal.le_radical (hJY s)

end Integral

end Descent

end LargeCharacteristic

end
