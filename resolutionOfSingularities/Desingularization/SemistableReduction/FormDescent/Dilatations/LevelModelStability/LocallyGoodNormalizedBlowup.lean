import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartNormalizedBlowup
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralOverEtaleInclusion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isLocallyGood_normalizedBlowup_of_cases (L : FunctionFieldFormOver g B K) (hB : SpecLocalizationProperties L.valuation) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField) (hC : PolytopeCutDichotomy L.toDiscreteSubfieldOver) (hS : SaturationNormalEtale L) (hG : MonomialIdealGeneratedByTermsNear L) (hA : LogChartAway L)
    (X' : ModelSpace L.valuation L.FormField) (J : IdealSheaf L.valuation L.FormField) (hX : IsSeparatedVariety X') (hJ : IsCoherentIdealSheaf X' J) (hπ : ContainsUniformizerPow L X' J)
    (S : Subalgebra L.valuation.integer L.FormField) (hlg : IsLogChartPoint L X' S) (hm : IsMonomialAt L J S)
    (S' : Subalgebra L.valuation.integer L.FormField) (hS' : S' ∈ normalizedBlowup X' J) (hdom : Dominates S' S) : IsLogChartPoint L (normalizedBlowup X' J) S' := by
  classical
  obtain ⟨A', ⟨r, s, m, t, e, z, hch⟩, hSA, hAX⟩ := hlg
  obtain ⟨f, hfA, hfU, T, hT, hgen⟩ := hG X' J A' r s m t e z S hJ hch hAX hSA hm
  have hf0 : f ≠ 0 := hfU.2.1
  have hch1 := hA A' r s m t e z f hch hfA hf0
  obtain ⟨hc1, hsp1⟩ := hB.away_chart hch.1 hfA hf0
  generalize away A' f = A at hch1 hc1 hsp1 hgen
  have hAX1 : spec A ⊆ X' := fun R hR => hAX (by rw [hsp1] at hR; exact hR.1)
  have hSA1 : S ∈ spec A := by rw [hsp1]; exact ⟨hSA, hfU⟩
  have hAS' : A ≤ S' := (hB.spec_iff.1 hSA1).2.1.trans hdom.1
  have hπA : L.uniformizerForm ∈ A := HomogeneousComponents.algebraMap_uniformizer_mem A
  have hπ0 : L.uniformizerForm ≠ 0 := (map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := L.valuation))
  have hPA : logChartAlgebra L t e z ≤ A := hch1.2.2.1.1
  by_cases hu : IsUnitIn S' L.uniformizerForm
  · have hch2 := hA A r s m t e z L.uniformizerForm hch1 hπA hπ0
    obtain ⟨hc2, hsp2⟩ := hB.away_chart hc1 hπA hπ0
    have hA1S' : away A L.uniformizerForm ≤ S' := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | hx)
      · exact hAS' hx
      · rw [Set.mem_singleton_iff.1 hx]; exact hu.2.2
    have hAA1 : A ≤ away A L.uniformizerForm := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    generalize away A L.uniformizerForm = A1 at hch2 hc2 hsp2 hA1S' hAA1
    obtain ⟨n, hn⟩ := hπ
    have hA1X : spec A1 ⊆ X' := fun R hR => hAX1 (by rw [hsp2] at hR; exact hR.1)
    have hgen1 : IsGeneratedOn A1 J {L.uniformizerForm ^ n} := by
      refine ⟨Set.singleton_subset_iff.2 (A1.pow_mem (hAA1 hπA) n), fun R hR => ?_⟩
      have hR' := hR
      rw [hsp2] at hR'
      have hAR : A ≤ R := (hB.spec_iff.1 hR'.1).2.1
      have hJR := hgen.2 R hR'.1
      have hun : IsUnitIn R (L.uniformizerForm ^ n) := ⟨R.pow_mem hR'.2.1 n, pow_ne_zero _ hπ0, by rw [← inv_pow]; exact R.pow_mem hR'.2.2.2 n⟩
      rw [hJR]
      exact span_eq_span_singleton_of_isUnitIn_mem (fun x hx => hAR (hgen.1 hx)) hun (hJR ▸ hn R (hA1X hR))
    have hblc : normalizedBlowupChart A1 {L.uniformizerForm ^ n} (L.uniformizerForm ^ n) = A1 := by
      apply le_antisymm
      · refine Algebra.adjoin_le fun x hx => hc2.2.2 x (HomogeneousComponents.isIntegral_of_le (Algebra.adjoin_le ?_) hx)
        rintro y (hy | ⟨_, rfl, rfl⟩)
        · exact hy
        · show L.uniformizerForm ^ n / L.uniformizerForm ^ n ∈ A1
          rw [div_self (pow_ne_zero _ hπ0)]; exact A1.one_mem
      · exact fun x hx => le_normalization _ (Algebra.subset_adjoin (Or.inl hx))
    have hiff := fun R => hN.charts (R' := R) hX hA1X hgen1
    obtain ⟨s0, hs0, -, hmem⟩ := (hiff S').1 ⟨hS', hA1S'⟩
    rw [Set.mem_singleton_iff.1 hs0, hblc] at hmem
    exact ⟨A1, ⟨r, s, m, t, e, z, hch2⟩, hmem, fun R hR => ((hiff R).2 ⟨_, rfl, pow_ne_zero _ hπ0, by rw [hblc]; exact hR⟩).1⟩
  · have hm0 : 0 < m := by
      by_contra h0
      have h00 : m = 0 := by omega
      subst h00
      apply hu
      have h1 : monomialTerm e ((L.subfieldUniformizer⁻¹, 0) : L.E × (Fin r → ℤ)) ∈ logChartAlgebra L t e z :=
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, fun s => s.elim0, rfl⟩))
      have h2 : monomialTerm e ((L.subfieldUniformizer⁻¹, 0) : L.E × (Fin r → ℤ)) = L.uniformizerForm⁻¹ := by simp [monomialTerm, FunctionFieldFormOver.uniformizerForm]
      rw [h2] at h1
      exact ⟨hAS' hπA, hπ0, hAS' (hPA h1)⟩
    have hiff := fun R => hN.charts (R' := R) hX hAX1 hgen
    obtain ⟨_, ⟨q0, hq0T, rfl⟩, hτ0, hmem⟩ := (hiff S').1 ⟨hS', hAS'⟩
    have hblcS' : normalizedBlowupChart A (monomialTerm e '' (T : Set (L.E × (Fin r → ℤ)))) (monomialTerm e q0) ≤ S' := (hB.spec_iff.1 hmem).2.1
    have hCdef : normalizedBlowupChart A (monomialTerm e '' (T : Set (L.E × (Fin r → ℤ)))) (monomialTerm e q0) =
      normalization (Algebra.adjoin L.valuation.integer ((A : Set L.FormField) ∪ (fun f => f / monomialTerm e q0) '' (monomialTerm e '' (T : Set (L.E × (Fin r → ℤ)))))) := rfl
    generalize hCC : Algebra.adjoin L.valuation.integer ((A : Set L.FormField) ∪ (fun f => f / monomialTerm e q0) '' (monomialTerm e '' (T : Set (L.E × (Fin r → ℤ))))) = C at hCdef
    have hAC : A ≤ C := by rw [← hCC]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hqC : ∀ q ∈ T, monomialTerm e q / monomialTerm e q0 ∈ C := fun q hq => by
      rw [← hCC]; exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
    have key : ∀ x, MemSumDifferences L.toDiscreteSubfieldOver t T q0 x → monomialTerm e x ∈ C := by
      intro x hx
      obtain ⟨q', hq', n, h⟩ := exists_monomialTerm_eq_of_memSumDifferences L e hx
      rw [h]
      exact C.mul_mem (hAC (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q', hq', rfl⟩))))) (Subalgebra.prod_mem _ fun q hq => C.pow_mem (hqC q hq) _)
    rcases hC r m t T q0 hm0 (fun q hq => (hT q hq).2) (hT q0 hq0T).2 with ⟨p, hp, hgp⟩ | ⟨m', t', hm', hsub, hq, hsat⟩
    · exfalso
      apply hu
      have h1 := hblcS' (hCdef ▸ le_normalization C (key _ hgp))
      have h2 : monomialTerm e ((L.subfieldUniformizer⁻¹ ^ p, 0) : L.E × (Fin r → ℤ)) = L.uniformizerForm⁻¹ ^ p := by simp [monomialTerm, FunctionFieldFormOver.uniformizerForm]
      rw [h2] at h1
      refine ⟨hAS' hπA, hπ0, ?_⟩
      have h3 : L.uniformizerForm⁻¹ = L.uniformizerForm ^ (p - 1) * L.uniformizerForm⁻¹ ^ p := by
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ L.uniformizerForm⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hπ0, one_pow, one_mul]
      rw [h3]
      exact S'.mul_mem (S'.pow_mem (hAS' hπA) _) h1
    · obtain ⟨hnor, hle, het⟩ := hS A r s m m' t t' e z hch1 hm0 hm' hsub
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
      refine ⟨_, ⟨r, s, m', t', e, z, ?_⟩, hmem, fun R hR => ((hiff R).2 ⟨_, ⟨q0, hq0T, rfl⟩, hτ0, hR⟩).1⟩
      refine ⟨(hN.blc_chart hc1 (T.finite_toSet.image _)).1, fun h => by omega, ?_, hch1.2.2.2⟩
      rw [← hEq]
      exact ⟨hle, het⟩

end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
