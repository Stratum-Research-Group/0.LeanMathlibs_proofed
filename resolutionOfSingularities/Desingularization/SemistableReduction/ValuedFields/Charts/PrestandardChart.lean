import Desingularization.SemistableReduction.ValuedFields.Charts.ValuationCenter
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.CenterLocalRing
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.UnramifiedChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.StandardChart
import Desingularization.SemistableReduction.ValuedFields.Charts.StandardChartDefs
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart

set_option maxHeartbeats 1600000 in
theorem exists_standardChart_of_residue_separable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [IsAlgClosed Ω] (hw : ValuedFieldExtensions.trivialValuation k Ω w) : IsPrestandardChart k Ω w := by
  intro B hBfg hBle ι _ z s W hz hW _hres hmax hsep
  set A := B ⊔ Algebra.adjoin (valuationRing k w) (Set.range (Sum.elim z W)) with hAdef
  have hrange : Set.range (Sum.elim z W) ⊆ center w B := by
    rintro _ ⟨j, rfl⟩
    cases j with
    | inl i => exact (hz i).1
    | inr l => exact hW l
  have hAB : A ≤ center w B := sup_le (le_center B) (Algebra.adjoin_le hrange)
  have hctr : center w A = center w B := le_antisymm (center_le_center hAB) (center_mono le_sup_left)
  have hA : ∀ f ∈ A, w f ≤ 1 := fun f hf => center_le_one hBle f (hAB hf)
  have hctrO : ∀ f, f ∈ localizationAtCenter w A ↔ f ∈ center w B := fun f => by rw [← hctr]; exact Iff.rfl
  have hmemA : ∀ j, Sum.elim z W j ∈ A := fun j =>
    (le_sup_right : Algebra.adjoin (valuationRing k w) _ ≤ A) (Algebra.subset_adjoin ⟨j, rfl⟩)
  let zA : ι ⊕ Fin s → A := fun j => ⟨Sum.elim z W j, hmemA j⟩
  let _ : Algebra (MvPolynomial (ι ⊕ Fin s) (valuationRing k w)) A := (MvPolynomial.aeval zA).toRingHom.toAlgebra
  have : IsScalarTower (valuationRing k w) (MvPolynomial (ι ⊕ Fin s) (valuationRing k w)) A :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]
      simp
  have hAfg : A.FG := hBfg.sup ⟨(Set.finite_range (Sum.elim z W)).toFinset, by simp⟩
  have : Algebra.FiniteType (valuationRing k w) A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  have : Algebra.FiniteType (MvPolynomial (ι ⊕ Fin s) (valuationRing k w)) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType (valuationRing k w) _ A
  let ρ : MvPolynomial (ι ⊕ Fin s) (valuationRing k w) →+* Ω := (MvPolynomial.aeval (Sum.elim z W)).toRingHom
  have hρ : ∀ a, ((algebraMap (MvPolynomial (ι ⊕ Fin s) (valuationRing k w)) A a : A) : Ω) = ρ a := by
    intro a
    show A.val (MvPolynomial.aeval zA a) = MvPolynomial.aeval (Sum.elim z W) a
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hσ : ∀ P, ρ ((MvPolynomial.rename Sum.inr).toRingHom P) = MvPolynomial.aeval W P := by
    intro P
    show MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.rename Sum.inr P) = _
    rw [MvPolynomial.aeval_rename, Sum.elim_comp_inr]
  have : Algebra.IsUnramifiedAt (MvPolynomial (ι ⊕ Fin s) (valuationRing k w)) (centerIdeal A hA) := by
    refine isUnramified A hA ρ hρ W (MvPolynomial.rename Sum.inr).toRingHom hσ ?_ ?_
    · intro f hf
      exact hsep f ((hctrO f).1 hf)
    · intro f hf h1
      obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, he⟩ := hmax f ((hctrO f).1 hf) h1
      have hϖO : ϖ ∈ valuationRing k w := hϖ.le
      refine ⟨Option ι, inferInstance,
        fun o => o.elim (MvPolynomial.C ⟨ϖ, hϖO⟩) (fun i => MvPolynomial.X (Sum.inl i)),
        fun o => o.elim a₀ a, ?_, ?_, ?_⟩
      · rintro (_ | i)
        · show w (MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.C _)) < 1
          rw [MvPolynomial.aeval_C]; exact hϖ
        · show w (MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.X (Sum.inl i))) < 1
          rw [MvPolynomial.aeval_X]; exact (hz i).2
      · rintro (_ | i)
        · exact (hctrO a₀).2 ha₀
        · exact (hctrO (a i)).2 (ha i)
      · rw [Fintype.sum_option, he]
        show _ = a₀ * MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.C (⟨ϖ, hϖO⟩ : valuationRing k w)) +
          ∑ i, a i * MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.X (Sum.inl i))
        rw [MvPolynomial.aeval_C]
        simp only [MvPolynomial.aeval_X, Sum.elim_inl]
        rw [mul_comm a₀]
        rfl
  obtain ⟨θ, G, hGm, hG0, hG1, hθ, hAD⟩ := standardSemistableRing_of_unramified A hA ρ hρ
    (Algebra.adjoin (valuationRing k w) (Set.range (Sum.elim z W)))
    (fun a => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩)
  refine ⟨θ, G, hGm, hG0, hG1, ?_⟩
  have hle : Algebra.adjoin (valuationRing k w) (Set.range (Sum.elim z W)) ⊔ Algebra.adjoin (valuationRing k w) {θ} ≤
      Algebra.adjoin (valuationRing k w) (insert θ (Set.range (Sum.elim z W))) :=
    sup_le (Algebra.adjoin_mono (Set.subset_insert _ _))
      (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
  apply le_antisymm
  · rw [← hctr]
    exact center_le_center fun a ha => center_mono hle (hAD a ha)
  · apply center_le_center
    rw [Algebra.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact (hctrO _).1 hθ
    · exact hrange hx

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
