import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturationNormalEtale
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeCut
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodNormalizedBlowup
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_isLogChartWith_mem_terms_le (L : FunctionFieldFormOver g B K) (hB : SpecLocalizationProperties L.valuation) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField) {A : Subalgebra L.valuation.integer L.FormField} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ}
    {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField} (hch : IsLogChartWith L A t e z) (hm0 : 0 < m) (T : Finset (L.E × (Fin r → ℤ))) (hT : ∀ q ∈ T, q.1 ≠ 0)
    {S' : Subalgebra L.valuation.integer L.FormField} (hS'n : IsNormal S') (hAS' : A ≤ S') (hTS' : ∀ q ∈ T, monomialTerm e q ∈ S') (hu : ¬ IsUnitIn S' L.uniformizerForm) :
    ∃ (m' : ℕ) (t' : Fin m' → Fin r → g.Ebˣ) (A₁ : Subalgebra L.valuation.integer L.FormField), IsLogChartWith L A₁ t' e z ∧ A ≤ A₁ ∧ (∀ q ∈ T, monomialTerm e q ∈ A₁) ∧ A₁ ≤ S' := by
  classical
  set q0 : L.E × (Fin r → ℤ) := (1, 0) with hq0
  have hτ0 : monomialTerm e q0 = 1 := by simp [monomialTerm, hq0]
  have hc1 := hch.1
  have hPA : logChartAlgebra L t e z ≤ A := hch.2.2.1.1
  have hπA : L.uniformizerForm ∈ A := HomogeneousComponents.algebraMap_uniformizer_mem A
  have hπ0 : L.uniformizerForm ≠ 0 := (map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := L.valuation))
  have hCdef : normalizedBlowupChart A (monomialTerm e '' (T : Set (L.E × (Fin r → ℤ)))) (monomialTerm e q0) =
    normalization (Algebra.adjoin L.valuation.integer ((A : Set L.FormField) ∪ (fun f => f / monomialTerm e q0) '' (monomialTerm e '' (T : Set (L.E × (Fin r → ℤ)))))) := rfl
  generalize hCC : Algebra.adjoin L.valuation.integer ((A : Set L.FormField) ∪ (fun f => f / monomialTerm e q0) '' (monomialTerm e '' (T : Set (L.E × (Fin r → ℤ))))) = C at hCdef
  have hAC : A ≤ C := by rw [← hCC]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hqC : ∀ q ∈ T, monomialTerm e q / monomialTerm e q0 ∈ C := fun q hq => by
    rw [← hCC]; exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
  have hCS' : C ≤ S' := by
    rw [← hCC]
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨_, ⟨q, hqT, rfl⟩, rfl⟩)
    · exact hAS' hy
    · show monomialTerm e q / monomialTerm e q0 ∈ S'
      rw [hτ0, div_one]; exact hTS' q hqT
  have hblcS' : normalizedBlowupChart A (monomialTerm e '' (T : Set (L.E × (Fin r → ℤ)))) (monomialTerm e q0) ≤ S' := by
    rw [hCdef]
    exact Algebra.adjoin_le fun x hx => hS'n x (HomogeneousComponents.isIntegral_of_le hCS' hx)
  have key : ∀ x, MemSumDifferences L.toDiscreteSubfieldOver t T q0 x → monomialTerm e x ∈ C := by
    intro x hx
    obtain ⟨q', hq', n, h⟩ := exists_monomialTerm_eq_of_memSumDifferences L e hx
    rw [h]
    exact C.mul_mem (hAC (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q', hq', rfl⟩))))) (Subalgebra.prod_mem _ fun q hq => C.pow_mem (hqC q hq) _)
  rcases polytopeCutDichotomy L.toDiscreteSubfieldOver r m t T q0 hm0 hT one_ne_zero with ⟨p, hp, hgp⟩ | ⟨m', t', hm', hsub, hq, hsat⟩
  · exfalso
    apply hu
    have h1 := hCS' (key _ hgp)
    have h2 : monomialTerm e ((L.subfieldUniformizer⁻¹ ^ p, 0) : L.E × (Fin r → ℤ)) = L.uniformizerForm⁻¹ ^ p := by simp [monomialTerm, FunctionFieldFormOver.uniformizerForm]
    rw [h2] at h1
    refine ⟨hAS' hπA, hπ0, ?_⟩
    have h3 : L.uniformizerForm⁻¹ = L.uniformizerForm ^ (p - 1) * L.uniformizerForm⁻¹ ^ p := by
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ L.uniformizerForm⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hπ0, one_pow, one_mul]
    rw [h3]
    exact S'.mul_mem (S'.pow_mem (hAS' hπA) _) h1
  · obtain ⟨hnor, hle, het⟩ := saturationNormalEtale_of_specLocalization L hB A r s m m' t t' e z hch hm0 hm' hsub
    have hEq : HomogeneousComponents.adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t') = normalizedBlowupChart A (monomialTerm e '' (T : Set (L.E × (Fin r → ℤ)))) (monomialTerm e q0) := by
      rw [hCdef]
      apply le_antisymm
      · refine Algebra.adjoin_le ?_
        rintro y (hy | ⟨x, hx, rfl⟩)
        · exact le_normalization C (hAC hy)
        · obtain ⟨N, hN0, hgN⟩ := hsat x hx
          have h1 := key _ hgN
          rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_pow] at h1
          exact Algebra.subset_adjoin (IsIntegral.of_pow hN0 (isIntegral_algebraMap (R := C) (A := L.FormField) (x := ⟨_, h1⟩)))
      · have hCA : C ≤ HomogeneousComponents.adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t') := by
          rw [← hCC]
          refine Algebra.adjoin_le ?_
          rintro y (hy | ⟨_, ⟨q, hqT, rfl⟩, rfl⟩)
          · exact HomogeneousComponents.le_adjoinTerms A e _ hy
          · show monomialTerm e q / monomialTerm e q0 ∈ _
            rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_div]
            exact HomogeneousComponents.monomialTerm_mem_adjoinTerms A e (hq q hqT)
        exact Algebra.adjoin_le fun x hx => hnor x (HomogeneousComponents.isIntegral_of_le hCA hx)
    refine ⟨m', t', _, ⟨(hN.blc_chart hc1 (T.finite_toSet.image _)).1, fun h => by omega, ?_, hch.2.2.2⟩, ?_, ?_, hblcS'⟩
    · rw [← hEq]
      exact ⟨hle, het⟩
    · rw [hCdef]; exact hAC.trans (le_normalization C)
    · intro q hqT
      rw [hCdef]
      have := le_normalization C (hqC q hqT)
      rwa [hτ0, div_one] at this

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
