import LargeCharacteristic.Foundations.PBasisCompletion
import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.Foundations.PBasisLifting

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

private theorem jacobianPrime_derivation_ext {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] {ι : Type*} {b : ι → R} (hb : IsPGenerating p b) {D₁ D₂ : Derivation ℤ R R}
    (h : ∀ i, D₁ (b i) = D₂ (b i)) : D₁ = D₂ := by
  have hpow : ∀ (D : Derivation ℤ R R) (x : R), D (x ^ p) = 0 := by
    intro D x
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  apply Derivation.ext_of_adjoin_eq_top (Set.range b ∪ Set.range fun x : R => x ^ p)
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨a, -, rfl⟩ := hb x
    unfold PBasis.combination PBasis.monomial
    rw [Finsupp.sum]
    refine Subalgebra.sum_mem _ fun μ _ => Subalgebra.mul_mem _
      (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self (f := fun x : R => x ^ p) _))) ?_
    rw [Finsupp.prod]
    exact Subalgebra.prod_mem _ fun i _ =>
      Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self i))) _
  · rintro x (⟨i, rfl⟩ | ⟨y, rfl⟩)
    · exact h i
    · show D₁ (y ^ p) = D₂ (y ^ p)
      rw [hpow, hpow]

private theorem jacobianPrime_coeff_mul {τ K : Type*} [CommRing K] (a F : MvPowerSeries τ K)
    (hF : MvPowerSeries.constantCoeff F = 0) (i : τ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (a * F) =
      MvPowerSeries.constantCoeff a * MvPowerSeries.coeff (Finsupp.single i 1) F := by
  obtain ⟨A, hA0, hA⟩ : ∃ A : MvPowerSeries τ K, MvPowerSeries.constantCoeff A = 0 ∧
      a = MvPowerSeries.C (MvPowerSeries.constantCoeff a) + A :=
    ⟨a - MvPowerSeries.C (MvPowerSeries.constantCoeff a), by
      rw [map_sub, MvPowerSeries.constantCoeff_C, sub_self], by ring⟩
  have h2 : MvPowerSeries.coeff (Finsupp.single i 1) (A * F) = 0 := by
    apply MvPowerSeries.coeff_of_lt_order
    refine lt_of_lt_of_le ?_ MvPowerSeries.le_order_mul
    have hA1 := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 hA0
    have hF1 := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 hF
    have hd : ((Finsupp.degree (Finsupp.single i 1) : ℕ) : ℕ∞) = 1 := by simp
    rw [hd]
    calc (1 : ℕ∞) < 1 + 1 := by norm_num
      _ ≤ A.order + F.order := add_le_add hA1 hF1
  conv_lhs => rw [hA]
  rw [add_mul, map_add, h2, add_zero, MvPowerSeries.coeff_C_mul]

open scoped Classical in

theorem jacobianPrime_exists {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {ι : Type*} {b : ι → k} (hb : IsPBasis p b) (σ : Type*) [Fintype σ]
    (d : ι ⊕ σ → Derivation ℤ (MvPolynomial σ k) (MvPolynomial σ k))
    (hd : ∀ i j, d i (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X j) =
      if j = i then 1 else 0)
    (r : Ideal (MvPolynomial σ k)) [r.IsPrime] :
    ∃ (B₁ : Finset (ι ⊕ σ)) (g : B₁ → MvPolynomial σ k),
      IsPBasis p (fun j : {j // j ∉ B₁} =>
        algebraMap (MvPolynomial σ k) r.ResidueField
          (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X (j : ι ⊕ σ))) ∧
      (∀ j, g j ∈ r) ∧
      Ideal.span (Set.range fun j => algebraMap (MvPolynomial σ k) (Localization.AtPrime r) (g j)) =
        maximalIdeal (Localization.AtPrime r) ∧
      ringKrullDim (Localization.AtPrime r) = (B₁.card : WithBot ℕ∞) ∧
      (Matrix.of fun i j : B₁ => d i (g j)).det ∉ r := by
  have hBZ : IsPBasis p (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X :
      ι ⊕ σ → MvPolynomial σ k) := PBasis.isPBasis_mvPolynomial hb σ
  obtain ⟨B₀, hB₀⟩ := hBZ.exists_residueField_isPBasis r
  have hfin := hBZ.finite_compl_of_residueField_isPBasis r B₀ hB₀
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : Finset (ι ⊕ σ), B₁ = hfin.toFinset := ⟨_, rfl⟩
  have hmem : ∀ j, j ∈ B₁ ↔ j ∉ B₀ := fun j => by
    rw [hB₁, Set.Finite.mem_toFinset, Set.mem_compl_iff]

  have hpb : IsPBasis p (fun j : {j // j ∉ B₁} =>
      algebraMap (MvPolynomial σ k) r.ResidueField
        (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X (j : ι ⊕ σ))) := by
    have hset : B₀ = {j | j ∉ B₁} := by
      ext j
      show j ∈ B₀ ↔ j ∉ B₁
      rw [hmem, not_not]
    rw [hset] at hB₀
    exact hB₀

  have hreg : IsRegularLocalRing (Localization.AtPrime r) := hBZ.isRegularLocalRing r
  have hdim : ringKrullDim (Localization.AtPrime r) = (B₁.card : WithBot ℕ∞) := by
    rw [hBZ.ringKrullDim_localization r B₀ hB₀, Set.ncard_eq_toFinset_card _ hfin, hB₁]

  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal (Localization.AtPrime r)).fg_of_isNoetherianRing
  have hcard : s.card = B₁.card := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := Localization.AtPrime r)
    rw [hdim, ← hs] at h1
    exact_mod_cast h1
  have hsub : ∀ y ∈ s, y ∈ maximalIdeal (Localization.AtPrime r) := fun y hy => by
    rw [← hspan]
    exact Submodule.subset_span hy
  let e : B₁ ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard])
  choose z hz using fun y : Localization.AtPrime r => IsLocalization.surj r.primeCompl y
  obtain ⟨xr, hxrdef⟩ : ∃ xr : Localization.AtPrime r → MvPolynomial σ k, xr = fun y => (z y).1 :=
    ⟨_, rfl⟩
  have hxr : ∀ y : Localization.AtPrime r, algebraMap (MvPolynomial σ k) (Localization.AtPrime r)
      (xr y) = y * algebraMap (MvPolynomial σ k) (Localization.AtPrime r) (z y).2 := fun y => by
    rw [hxrdef]
    exact (hz y).symm
  have hyr : ∀ y ∈ maximalIdeal (Localization.AtPrime r), xr y ∈ r := by
    intro y hy
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime r) r (xr y), hxr]
    exact Ideal.mul_mem_right _ _ hy
  obtain ⟨g, hg⟩ : ∃ g : B₁ → MvPolynomial σ k, g = fun j => xr (e j) := ⟨_, rfl⟩
  have hgr : ∀ j, g j ∈ r := fun j => by
    rw [hg]
    exact hyr _ (hsub _ (e j).2)
  have hspanG : Ideal.span (Set.range fun j =>
      algebraMap (MvPolynomial σ k) (Localization.AtPrime r) (g j)) =
        maximalIdeal (Localization.AtPrime r) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime r) r _).2 (hgr j)
    · rw [← hspan, Submodule.span_le]
      intro y hy
      have hu := IsLocalization.map_units (Localization.AtPrime r) (z y).2
      have hy' : y = algebraMap (MvPolynomial σ k) (Localization.AtPrime r) (xr y) *
          ↑hu.unit⁻¹ := by
        rw [hxr, mul_assoc, hu.mul_val_inv, mul_one]
      rw [SetLike.mem_coe, hy']
      apply Ideal.mul_mem_right
      apply Ideal.subset_span
      refine ⟨e.symm ⟨y, hy⟩, ?_⟩
      simp only [hg, Equiv.apply_symm_apply]
  refine ⟨B₁, g, hpb, hgr, hspanG, hdim, ?_⟩

  obtain ⟨φ, hφ⟩ := hBZ.exists_adicCompletion_equiv r B₀ hB₀
  have hT := taylorMap_isTaylorMap_of_isPBasis hBZ B₀ᶜ
  obtain ⟨ι', hι'⟩ : ∃ f : B₁ → (B₀ᶜ : Set (ι ⊕ σ)), ∀ i, (f i : ι ⊕ σ) = i :=
    ⟨fun i => ⟨i, (hmem i).1 i.2⟩, fun _ => rfl⟩
  have hι'inj : ∀ i l, ι' i = ι' l → i = l := fun i l h =>
    Subtype.ext (by rw [← hι' i, ← hι' l, h])

  have hdT : ∀ (i : B₁) (x : MvPolynomial σ k), d i x =
      MvPowerSeries.coeff (Finsupp.single (ι' i) 1)
        (taylorMap (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X) B₀ᶜ x) := by
    intro i x
    obtain ⟨D, hD, hDb, -⟩ := hT.exists_derivation Function.injective_id (ι' i : ι ⊕ σ) (ι' i).2
    have hdD : d i = D := by
      apply jacobianPrime_derivation_ext hBZ.isPGenerating
      intro j
      exact (hd _ j).trans (by rw [hDb, hι'])
    exact (DFunLike.congr_fun hdD x).trans ((hD x).trans rfl)
  obtain ⟨F, hF⟩ : ∃ F : B₁ → MvPowerSeries (B₀ᶜ : Set (ι ⊕ σ)) r.ResidueField,
      F = fun j => MvPowerSeries.map (algebraMap (MvPolynomial σ k) r.ResidueField)
        (taylorMap (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X) B₀ᶜ (g j)) :=
    ⟨_, rfl⟩
  have hF0 : ∀ j, MvPowerSeries.constantCoeff (F j) = 0 := by
    intro j
    rw [hF, MvPowerSeries.constantCoeff_map, hT.constantCoeff_apply,
      Ideal.algebraMap_residueField_eq_zero]
    exact hgr j
  have hspanF : Ideal.span (Set.range F) =
      maximalIdeal (MvPowerSeries (B₀ᶜ : Set (ι ⊕ σ)) r.ResidueField) := by
    have h1 : Ideal.map (algebraMap (Localization.AtPrime r)
        (AdicCompletion (maximalIdeal (Localization.AtPrime r)) (Localization.AtPrime r)))
          (maximalIdeal (Localization.AtPrime r)) =
        Ideal.span (Set.range ((algebraMap (Localization.AtPrime r)
          (AdicCompletion (maximalIdeal (Localization.AtPrime r)) (Localization.AtPrime r))) ∘
            fun j => algebraMap (MvPolynomial σ k) (Localization.AtPrime r) (g j))) := by
      rw [Set.range_comp, ← Ideal.map_span, hspanG]
    rw [← map_ringEquiv_maximalIdeal φ, AdicCompletion.maximalIdeal_eq_map, h1,
      Ideal.map_span, ← Set.range_comp]
    congr 2
    funext j
    rw [hF]
    exact (hφ (g j)).symm
  have hX : ∀ i, MvPowerSeries.X (ι' i) ∈ Ideal.span (Set.range F) := by
    intro i
    rw [hspanF, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.1 (hX i)
  have hNC : (Matrix.of fun i j : B₁ => MvPowerSeries.coeff (Finsupp.single (ι' i) 1) (F j)) *
      (Matrix.of fun j l : B₁ => MvPowerSeries.constantCoeff (c l j)) = 1 := by
    ext i l
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    calc ∑ j, MvPowerSeries.coeff (Finsupp.single (ι' i) 1) (F j) *
          MvPowerSeries.constantCoeff (c l j)
        = ∑ j, MvPowerSeries.constantCoeff (c l j) *
            MvPowerSeries.coeff (Finsupp.single (ι' i) 1) (F j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = MvPowerSeries.coeff (Finsupp.single (ι' i) 1) (∑ j, c l j * F j) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => (jacobianPrime_coeff_mul _ _ (hF0 j) _).symm
      _ = (1 : Matrix B₁ B₁ r.ResidueField) i l := by
          rw [hc l, MvPowerSeries.coeff_X, Matrix.one_apply]
          by_cases hil : i = l
          · subst hil
            simp
          · rw [if_neg hil, if_neg]
            intro h
            exact hil (hι'inj i l ((Finsupp.single_left_inj one_ne_zero).1 h))
  have hdetN : (Matrix.of fun i j : B₁ =>
      MvPowerSeries.coeff (Finsupp.single (ι' i) 1) (F j)).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hNC
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hM : (algebraMap (MvPolynomial σ k) r.ResidueField).mapMatrix
      (Matrix.of fun i j : B₁ => d i (g j)) =
        Matrix.of fun i j : B₁ => MvPowerSeries.coeff (Finsupp.single (ι' i) 1) (F j) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, hdT, hF,
      MvPowerSeries.coeff_map]
  rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det, hM]
  exact hdetN

end LargeCharacteristic

end
