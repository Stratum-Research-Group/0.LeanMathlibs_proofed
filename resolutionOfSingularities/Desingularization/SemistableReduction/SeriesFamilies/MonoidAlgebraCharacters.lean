import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Λ : Type} [AddCommGroup Λ] {χ : Λ → K} {d : ℕ}
  {W : Fin d → K}

noncomputable def charUnitsHom (hC : IsCharacterSystem k χ W) : Multiplicative Λ →* Kˣ where
  toFun x := ⟨χ x.toAdd, χ (-x.toAdd), by rw [← hC.2.1, add_neg_cancel, hC.1], by rw [← hC.2.1, neg_add_cancel, hC.1]⟩
  map_one' := Units.ext hC.1
  map_mul' x y := Units.ext (hC.2.1 _ _)

theorem coe_charUnitsHom_ofAdd (hC : IsCharacterSystem k χ W) (x : Λ) : ((charUnitsHom hC (Multiplicative.ofAdd x) : Kˣ) : K) = χ x := rfl

theorem apply_sum_zsmul_eq_prod_charUnitsHom_zpow (hC : IsCharacterSystem k χ W) {ι : Type} (s : Finset ι) (a : ι → ℤ) (v : ι → Λ) :
    χ (∑ i ∈ s, a i • v i) = ((∏ i ∈ s, charUnitsHom hC (Multiplicative.ofAdd (v i)) ^ a i : Kˣ) : K) := by
  rw [← coe_charUnitsHom_ofAdd hC, ofAdd_sum, map_prod]
  simp [ofAdd_zsmul, map_zpow]

theorem apply_sum_nsmul (hC : IsCharacterSystem k χ W) {ι : Type} (s : Finset ι) (a : ι → ℕ) (v : ι → Λ) :
    χ (∑ i ∈ s, a i • v i) = ∏ i ∈ s, χ (v i) ^ a i := by
  have := apply_sum_zsmul_eq_prod_charUnitsHom_zpow hC s (fun i => (a i : ℤ)) v
  simp only [natCast_zsmul] at this
  rw [this, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_charUnitsHom_ofAdd]

variable {r f : ℕ}

noncomputable def charUnitOnBasisFst (hC : IsCharacterSystem k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (i : Fin r) : Kˣ :=
  charUnitsHom hC (Multiplicative.ofAdd (ψ.symm (Pi.single i 1, 0)))

def charValueOnBasisSnd (χ : Λ → K) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (j : Fin f) : K := χ (ψ.symm (0, Pi.single j 1))

theorem laurentMonomial_charUnitOnBasisFst (hC : IsCharacterSystem k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (a : Fin r → ℤ) :
    laurentMonomial (charUnitOnBasisFst hC ψ) a = χ (ψ.symm (a, 0)) := by
  have key : ψ.symm (a, 0) = ∑ i, a i • ψ.symm (Pi.single i 1, 0) := by
    simp_rw [← map_zsmul, ← map_sum]
    congr 1
    ext j
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [key, apply_sum_zsmul_eq_prod_charUnitsHom_zpow hC, laurentMonomial]
  rfl

theorem prod_charValueOnBasisSnd_pow (hC : IsCharacterSystem k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (n : Fin f → ℕ) :
    ∏ j, charValueOnBasisSnd χ ψ j ^ n j = χ (ψ.symm (0, fun j => (n j : ℤ))) := by
  have key : ψ.symm (0, fun j => (n j : ℤ)) = ∑ j, n j • ψ.symm (0, Pi.single j 1) := by
    simp_rw [← map_nsmul, ← map_sum]
    congr 1
    ext j
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [key, apply_sum_nsmul hC]
  rfl

theorem apply_symm_pair_eq_mul (hC : IsCharacterSystem k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (a : Fin r → ℤ) (m : Fin f → ℤ) :
    χ (ψ.symm (a, m)) = χ (ψ.symm (a, 0)) * χ (ψ.symm (0, m)) := by
  rw [← hC.2.1, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem monomialSubalgebra_eq_monoidSubalgebra (hC : IsCharacterSystem k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (Q' : Set Λ)
    (Q'' : AddSubmonoid (Fin r → ℤ)) (hQ' : ∀ x, x ∈ Q' ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j) :
    monomialSubalgebra (k := k) (charUnitOnBasisFst hC ψ) Q'' (charValueOnBasisSnd χ ψ) W = monoidSubalgebra k χ Q' W := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · rw [laurentMonomial_charUnitOnBasisFst hC]
      exact Algebra.subset_adjoin (Or.inl ⟨ψ.symm (a, 0), (hQ' _).2 ⟨by simp [ha], by simp⟩, rfl⟩)
    · refine Algebra.subset_adjoin (Or.inl ⟨ψ.symm (0, Pi.single j 1), (hQ' _).2 ⟨by simp, ?_⟩, rfl⟩)
      intro i; simp only [AddEquiv.apply_symm_apply, Pi.single_apply]; split_ifs <;> norm_num
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  · apply Algebra.adjoin_le
    rintro x (⟨z, hz, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨h1, h2⟩ := (hQ' z).1 hz
      have hz' : z = ψ.symm ((ψ z).1, fun j => (((ψ z).2 j).toNat : ℤ)) := by
        apply ψ.injective
        rw [AddEquiv.apply_symm_apply]
        ext j
        · rfl
        · simp [Int.toNat_of_nonneg (h2 j)]
      rw [hz', apply_symm_pair_eq_mul hC, ← laurentMonomial_charUnitOnBasisFst hC, ← prod_charValueOnBasisSnd_pow hC]
      refine mul_mem (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, h1, rfl⟩))) (prod_mem fun j _ => pow_mem ?_ _)
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)

theorem monomialsLinearIndependent_charUnitOnBasisFst (hC : IsCharacterSystem k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (Q'' : AddSubmonoid (Fin r → ℤ)) :
    MonomialsLinearIndependent (k := k) (charUnitOnBasisFst hC ψ) Q'' (charValueOnBasisSnd χ ψ) W := by
  classical
  let g : Q'' × ((Fin f ⊕ Fin d) →₀ ℕ) → Λ × (Fin d →₀ ℕ) := fun t =>
    (ψ.symm ((t.1 : Fin r → ℤ), fun j => (t.2 (Sum.inl j) : ℤ)),
      Finsupp.equivFunOnFinite.symm fun l => t.2 (Sum.inr l))
  have hg : Function.Injective g := by
    rintro ⟨a, γ⟩ ⟨a', γ'⟩ h
    simp only [g, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine Prod.ext (Subtype.ext h1) (Finsupp.ext fun i => ?_)
    rcases i with j | l
    · exact_mod_cast congrFun h2 j
    · exact congrFun h3 l
  have := hC.2.2.comp g hg
  unfold MonomialsLinearIndependent
  convert this using 1
  funext t
  simp only [Function.comp_apply, g]
  rw [apply_symm_pair_eq_mul hC, ← laurentMonomial_charUnitOnBasisFst hC, ← prod_charValueOnBasisSnd_pow hC, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finsupp.coe_equivFunOnFinite_symm, mul_assoc]

end Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood
