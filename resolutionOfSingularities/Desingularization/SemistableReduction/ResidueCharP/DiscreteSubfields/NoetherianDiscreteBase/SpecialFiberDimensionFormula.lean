import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DimensionFormulaOverDVR
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.HeightUnderIntegralExtension
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ResidueTranscendenceBasis
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.MinimalPrimesOverInsertion
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.UniformizerAndVariables

universe u

namespace Desingularization.SemistableReduction.LevelIdeals

open MvPolynomial Desingularization.SemistableReduction.LevelIdeals.DimensionOverDVR

theorem specialFiberDimensionFormula : SpecialFiberDimensionFormula.{u} := by
  intro O A F K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ϖ hϖ 𝔭 _ hmem n hn
  have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing O A
  have hinjOA : Function.Injective (algebraMap O A) := by
    have h1 : Function.Injective (algebraMap O K) := by
      rw [IsScalarTower.algebraMap_eq O F K]
      exact (algebraMap F K).injective.comp (IsFractionRing.injective O F)
    rw [IsScalarTower.algebraMap_eq O A K] at h1
    exact Function.Injective.of_comp h1
  have ha : algebraMap O A ϖ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinjOA]
    exact hϖ.ne_zero
  obtain ⟨d, W, hW1, hW2, hW3⟩ := exists_residue_transcendence_basis ϖ hϖ 𝔭 hmem
  obtain ⟨h, s, hs, hmin, hht, hdim⟩ := exists_mem_minimalPrimes_span_insert_height_eq _ ha 𝔭 hmem
  refine ⟨h, d, W, hW1, hW2, ?_, hdim⟩
  let φ : MvPolynomial (Fin d ⊕ Fin h) O →ₐ[O] A := aeval (Sum.elim W s)
  let algBA : Algebra (MvPolynomial (Fin d ⊕ Fin h) O) A := φ.toRingHom.toAlgebra
  let algBK : Algebra (MvPolynomial (Fin d ⊕ Fin h) O) K :=
    ((algebraMap A K).comp φ.toRingHom).toAlgebra
  have hmap : ∀ b, algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A b = φ b := fun _ => rfl
  have t1 : IsScalarTower (MvPolynomial (Fin d ⊕ Fin h) O) A K :=
    IsScalarTower.of_algebraMap_eq' rfl
  have t2 : IsScalarTower O (MvPolynomial (Fin d ⊕ Fin h) O) A :=
    IsScalarTower.of_algebraMap_eq fun x => by rw [hmap, φ.commutes]
  have t3 : IsScalarTower O (MvPolynomial (Fin d ⊕ Fin h) O) K :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin d ⊕ Fin h) O) A K, hmap, φ.commutes,
        ← IsScalarTower.algebraMap_apply O A K]
  have ft : Algebra.FiniteType (MvPolynomial (Fin d ⊕ Fin h) O) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType O (MvPolynomial (Fin d ⊕ Fin h) O) A
  have hq : 𝔭.comap (algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A) = Ideal.span (uniformizerAndVariables d h ϖ) :=
    comap_aeval_eq_span_uniformizerAndVariables ϖ W s 𝔭 hmem hs hW1
  have hgen : ∀ b, algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A b ∈ 𝔭 →
      algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A b ∈
        (𝔭.comap (algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A)).map
          (algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A) := fun b hb => Ideal.mem_map_of_mem _ hb
  have h1 : 𝔭 ∈ ((𝔭.comap (algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A)).map
      (algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A)).minimalPrimes := by
    refine mem_minimalPrimes_of_le_of_le hmin ?_ Ideal.map_comap_le
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · have e : algebraMap O A ϖ = algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A (C ϖ) := by
        rw [hmap]; simp [φ]
      rw [e]
      exact hgen _ (e ▸ hmem)
    · have e : s i = algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A (X (Sum.inr i)) := by
        rw [hmap]; simp [φ]
      rw [e]
      exact hgen _ (e ▸ hs i)
  have h2 : ∀ 𝔭' : Ideal A, 𝔭'.IsPrime → 𝔭 ≤ 𝔭' →
      𝔭'.comap (algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A) =
        𝔭.comap (algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A) → 𝔭' ≤ 𝔭 := by
    intro 𝔭' h𝔭' hle hc
    refine hW3 𝔭' h𝔭' hle fun P hP => ?_
    have e : aeval W P = algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A (rename Sum.inl P) := by
      rw [hmap]; simp [φ, aeval_rename, Sum.elim_comp_inl]
    rw [e] at hP ⊢
    have hP' : rename Sum.inl P ∈ 𝔭'.comap (algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A) := hP
    rw [hc] at hP'
    exact hP'
  have qf : Algebra.QuasiFiniteAt (MvPolynomial (Fin d ⊕ Fin h) O) 𝔭 :=
    quasiFiniteAt_of_mem_minimalPrimes_map_comap 𝔭 h1 h2
  have hht' : (𝔭.comap (algebraMap (MvPolynomial (Fin d ⊕ Fin h) O) A)).height ≤ 𝔭.height := by
    rw [hht]
    exact height_span_uniformizerAndVariables_le ϖ _ hq
  have key := trdeg_eq_of_quasiFiniteAt_of_height_le O (MvPolynomial (Fin d ⊕ Fin h) O) A F K 𝔭 hht'
  rw [hn, MvPolynomial.trdeg_of_isDomain] at key
  have key2 : (n : Cardinal.{u}) = ((d + h : ℕ) : Cardinal.{u}) := by
    rw [key]; simp
  have := Nat.cast_injective key2
  omega

end Desingularization.SemistableReduction.LevelIdeals
