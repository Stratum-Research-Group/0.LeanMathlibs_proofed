import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificGoodChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodChartOfUnramifiedOverMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Λ : Type} [AddCommGroup Λ] {χ : Λ → K} {d : ℕ}
  {W : Fin d → K}

noncomputable def charUnitsHom (hC : IsIndependentCharacterSystem vk χ W) : Multiplicative Λ →* Kˣ where
  toFun x := ⟨χ x.toAdd, χ (-x.toAdd), by rw [← hC.2.1, add_neg_cancel, hC.1], by rw [← hC.2.1, neg_add_cancel, hC.1]⟩
  map_one' := Units.ext hC.1
  map_mul' x y := Units.ext (hC.2.1 _ _)

theorem coe_unitsHom_ofAdd (hC : IsIndependentCharacterSystem vk χ W) (x : Λ) : ((charUnitsHom hC (Multiplicative.ofAdd x) : Kˣ) : K) = χ x := rfl

theorem map_sum_zsmul_eq_prod_zpow (hC : IsIndependentCharacterSystem vk χ W) {ι : Type} (s : Finset ι) (a : ι → ℤ) (v : ι → Λ) :
    χ (∑ i ∈ s, a i • v i) = ((∏ i ∈ s, charUnitsHom hC (Multiplicative.ofAdd (v i)) ^ a i : Kˣ) : K) := by
  rw [← coe_unitsHom_ofAdd hC, ofAdd_sum, map_prod]
  simp [ofAdd_zsmul, map_zpow]

theorem map_sum_nsmul_eq_prod_pow (hC : IsIndependentCharacterSystem vk χ W) {ι : Type} (s : Finset ι) (a : ι → ℕ) (v : ι → Λ) :
    χ (∑ i ∈ s, a i • v i) = ∏ i ∈ s, χ (v i) ^ a i := by
  have := map_sum_zsmul_eq_prod_zpow hC s (fun i => (a i : ℤ)) v
  simp only [natCast_zsmul] at this
  rw [this, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_unitsHom_ofAdd]

variable {r f : ℕ}

noncomputable def charBasisUnit (hC : IsIndependentCharacterSystem vk χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (i : Fin r) : Kˣ :=
  charUnitsHom hC (Multiplicative.ofAdd (ψ.symm (Pi.single i 1, 0)))

def charFreeDirection (χ : Λ → K) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (j : Fin f) : K := χ (ψ.symm (0, Pi.single j 1))

theorem laurentMonomial_charBasisUnit (hC : IsIndependentCharacterSystem vk χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (a : Fin r → ℤ) :
    laurentMonomial (charBasisUnit hC ψ) a = χ (ψ.symm (a, 0)) := by
  have key : ψ.symm (a, 0) = ∑ i, a i • ψ.symm (Pi.single i 1, 0) := by
    simp_rw [← map_zsmul, ← map_sum]
    congr 1
    ext j
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [key, map_sum_zsmul_eq_prod_zpow hC, laurentMonomial]
  rfl

theorem prod_charFreeDirection_pow (hC : IsIndependentCharacterSystem vk χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (n : Fin f → ℕ) :
    ∏ j, charFreeDirection χ ψ j ^ n j = χ (ψ.symm (0, fun j => (n j : ℤ))) := by
  have key : ψ.symm (0, fun j => (n j : ℤ)) = ∑ j, n j • ψ.symm (0, Pi.single j 1) := by
    simp_rw [← map_nsmul, ← map_sum]
    congr 1
    ext j
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [key, map_sum_nsmul_eq_prod_pow hC]
  rfl

theorem map_symm_pair_eq_mul (hC : IsIndependentCharacterSystem vk χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (a : Fin r → ℤ) (m : Fin f → ℤ) :
    χ (ψ.symm (a, m)) = χ (ψ.symm (a, 0)) * χ (ψ.symm (0, m)) := by
  rw [← hC.2.1, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

def freeCoordinate (χ : Λ → K) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (κ : Fin f → kˣ) (j : Fin f) : K :=
  algebraMap k K ((κ j : k)⁻¹) * charFreeDirection χ ψ j

theorem prod_freeCoordinate_pow (hC : IsIndependentCharacterSystem vk χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (κ : Fin f → kˣ) (n : Fin f → ℕ) :
    ∏ j, freeCoordinate χ ψ κ j ^ n j =
      algebraMap k K (((∏ j, κ j ^ (n j : ℤ) : kˣ) : k)⁻¹) * χ (ψ.symm (0, fun j => (n j : ℤ))) := by
  simp only [freeCoordinate, mul_pow, Finset.prod_mul_distrib]
  rw [prod_charFreeDirection_pow hC]
  congr 1
  simp only [← map_pow, ← map_prod]
  congr 1
  rw [Units.coe_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val, inv_pow]

theorem prod_zpow_single (κ : Fin f → kˣ) (j : Fin f) : ∏ i, κ i ^ (Pi.single j 1 : Fin f → ℤ) i = κ j := by
  classical
  rw [Finset.prod_eq_single j (fun i _ hi => by simp [Pi.single_apply, hi]) (by simp)]
  simp

theorem monomialTerm_charBasisUnit (hC : IsIndependentCharacterSystem vk χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (q : k × (Fin r → ℤ)) :
    monomialTerm (charBasisUnit hC ψ) q = algebraMap k K q.1 * χ (ψ.symm (q.2, 0)) := by
  rw [← laurentMonomial_charBasisUnit hC]; rfl

theorem monoidTermAlgebra_eq_monomialSubalgebra (hC : IsIndependentCharacterSystem vk χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) {m : ℕ} (t : Fin m → Fin r → kˣ) (κ : Fin f → kˣ)
    (Q' : Set (k × Λ)) (hQ' : ∀ x : k × Λ, x ∈ Q' ↔ x.1 ≠ 0 ∧ (x.1 * ((∏ j, κ j ^ (ψ x.2).2 j : kˣ) : k), (ψ x.2).1) ∈ polytopeMonoid vk t ∧
      ∀ j, 0 ≤ (ψ x.2).2 j) :
    monoidTermAlgebra (vk := vk) (charBasisUnit hC ψ) (polytopeMonoid vk t) (freeCoordinate χ ψ κ) W = monomialSubalgebra vk χ Q' W := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((⟨q, hq, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · by_cases h0 : q.1 = 0
      · rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_eq_zero _ h0]; exact Subalgebra.zero_mem _
      · refine Algebra.subset_adjoin (Or.inl ⟨(q.1, ψ.symm (q.2, 0)), (hQ' _).2 ⟨h0, ?_, ?_⟩, (monomialTerm_charBasisUnit hC ψ q).symm⟩)
        · simpa using hq
        · intro j; simp
    · refine Algebra.subset_adjoin (Or.inl ⟨((κ j : k)⁻¹, ψ.symm (0, Pi.single j 1)),
        (hQ' _).2 ⟨inv_ne_zero (κ j).ne_zero, ?_, ?_⟩, rfl⟩)
      · have e : (((κ j : k)⁻¹ * ((∏ i, κ i ^ (ψ (ψ.symm ((0 : Fin r → ℤ), (Pi.single j 1 : Fin f → ℤ)))).2 i : kˣ) : k),
            (ψ (ψ.symm ((0 : Fin r → ℤ), (Pi.single j 1 : Fin f → ℤ)))).1) : k × (Fin r → ℤ)) = (1, 0) := by
          rw [AddEquiv.apply_symm_apply, prod_zpow_single, inv_mul_cancel₀ (κ j).ne_zero]
        show (((κ j : k)⁻¹ * ((∏ i, κ i ^ (ψ (ψ.symm ((0 : Fin r → ℤ), (Pi.single j 1 : Fin f → ℤ)))).2 i : kˣ) : k),
            (ψ (ψ.symm ((0 : Fin r → ℤ), (Pi.single j 1 : Fin f → ℤ)))).1) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t
        rw [e]; exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid
      · intro i; simp only [AddEquiv.apply_symm_apply, Pi.single_apply]; split_ifs <;> norm_num
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  · apply Algebra.adjoin_le
    rintro x (⟨z, hz, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨h0, h1, h2⟩ := (hQ' z).1 hz
      have hn : (fun j => ((((ψ z.2).2 j).toNat : ℕ) : ℤ)) = (ψ z.2).2 := funext fun j => Int.toNat_of_nonneg (h2 j)
      have hz' : z.2 = ψ.symm ((ψ z.2).1, fun j => ((((ψ z.2).2 j).toNat : ℕ) : ℤ)) := by
        rw [hn]; simp
      have hP0 : ((∏ j, κ j ^ (ψ z.2).2 j : kˣ) : k) ≠ 0 := Units.ne_zero _
      have hy := prod_freeCoordinate_pow hC ψ κ (fun j => ((ψ z.2).2 j).toNat)
      have hκ : (∏ j, κ j ^ ((((ψ z.2).2 j).toNat : ℕ) : ℤ) : kˣ) = ∏ j, κ j ^ (ψ z.2).2 j :=
        Finset.prod_congr rfl fun j _ => by rw [Int.toNat_of_nonneg (h2 j)]
      rw [hκ] at hy
      have key : algebraMap k K z.1 * χ z.2 =
          monomialTerm (charBasisUnit hC ψ) (z.1 * ((∏ j, κ j ^ (ψ z.2).2 j : kˣ) : k), (ψ z.2).1) *
            ∏ j, freeCoordinate χ ψ κ j ^ ((ψ z.2).2 j).toNat := by
        rw [hy, monomialTerm_charBasisUnit hC]
        conv_lhs => rw [hz', map_symm_pair_eq_mul hC]
        show _ = algebraMap k K (z.1 * ((∏ j, κ j ^ (ψ z.2).2 j : kˣ) : k)) * χ (ψ.symm ((ψ z.2).1, 0)) * _
        rw [map_mul, map_inv₀]
        have hP0' : algebraMap k K ((∏ j, κ j ^ (ψ z.2).2 j : kˣ) : k) ≠ 0 := (map_ne_zero _).2 hP0
        field_simp
      show algebraMap k K z.1 * χ z.2 ∈ _
      rw [key]
      refine mul_mem (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, h1, rfl⟩))) (prod_mem fun j _ => pow_mem ?_ _)
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)

theorem logMonomialsLinearIndependent_of_isIndependentCharacterSystem (hC : IsIndependentCharacterSystem vk χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (κ : Fin f → kˣ) (Q : Set (k × (Fin r → ℤ))) :
    LogMonomialsLinearIndependent (k := k) (charBasisUnit hC ψ) Q (freeCoordinate χ ψ κ) W := by
  classical
  let g : (Fin r → ℤ) × ((Fin f ⊕ Fin d) →₀ ℕ) → Λ × (Fin d →₀ ℕ) := fun t =>
    (ψ.symm (t.1, fun j => (t.2 (Sum.inl j) : ℤ)),
      Finsupp.equivFunOnFinite.symm fun l => t.2 (Sum.inr l))
  have hg : Function.Injective g := by
    rintro ⟨a, γ⟩ ⟨a', γ'⟩ h
    simp only [g, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine Prod.ext h1 (Finsupp.ext fun i => ?_)
    rcases i with j | l
    · exact_mod_cast congrFun h2 j
    · exact congrFun h3 l
  have h1 := hC.2.2.comp g hg
  let w : (Fin r → ℤ) × ((Fin f ⊕ Fin d) →₀ ℕ) → kˣ := fun t => (∏ j, κ j ^ (t.2 (Sum.inl j) : ℤ))⁻¹
  have h2 := h1.units_smul w
  have heq : (fun t : (Fin r → ℤ) × ((Fin f ⊕ Fin d) →₀ ℕ) =>
      laurentMonomial (charBasisUnit hC ψ) t.1 * t.2.prod fun i n => Sum.elim (freeCoordinate χ ψ κ) W i ^ n) =
      w • ((fun t : Λ × (Fin d →₀ ℕ) => χ t.1 * t.2.prod fun i n => W i ^ n) ∘ g) := by
    funext t
    simp only [Pi.smul_apply', Function.comp_apply, g, w]
    rw [map_symm_pair_eq_mul hC, ← laurentMonomial_charBasisUnit hC, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finsupp.coe_equivFunOnFinite_symm]
    rw [prod_freeCoordinate_pow hC ψ κ (fun j => t.2 (Sum.inl j)), Units.smul_def, Algebra.smul_def, Units.val_inv_eq_inv_val]
    ring
  show LinearIndependent k (fun t : (Fin r → ℤ) × ((Fin f ⊕ Fin d) →₀ ℕ) =>
      laurentMonomial (charBasisUnit hC ψ) t.1 * t.2.prod fun i n => Sum.elim (freeCoordinate χ ψ κ) W i ^ n)
  rw [heq]
  exact h2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodChartOfUnramifiedOverMonomial
