import Desingularization.SemistableReduction.ChartsOfValuations.MonogenicOfUnramified
import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.UnramifiedLocalization

theorem existsMonogenicPresentation_of_trivial_on_base {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [PerfectField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) :
    ExistsMonogenicPresentation k Ω w := by
  intro B hBfg hBle ι _ z s W hz hW _hres hmax hsep
  set A := B ⊔ Algebra.adjoin k (Set.range (Sum.elim z W)) with hAdef
  have hrange : Set.range (Sum.elim z W) ⊆ localizationAtCenterSubalgebra w B := by
    rintro _ ⟨j, rfl⟩
    cases j with
    | inl i => exact (hz i).1
    | inr l => exact hW l
  have hAB : A ≤ localizationAtCenterSubalgebra w B := sup_le (le_localizationAtCenterSubalgebra B) (Algebra.adjoin_le hrange)
  have hctr : localizationAtCenterSubalgebra w A = localizationAtCenterSubalgebra w B := le_antisymm (localizationAtCenterSubalgebra_le_of_le hAB) (localizationAtCenterSubalgebra_mono le_sup_left)
  have hA : ∀ f ∈ A, w f ≤ 1 := fun f hf => valuation_le_one_of_mem_localizationAtCenterSubalgebra hBle f (hAB hf)
  have hmemA : ∀ j, Sum.elim z W j ∈ A := fun j =>
    (le_sup_right : Algebra.adjoin k _ ≤ A) (Algebra.subset_adjoin ⟨j, rfl⟩)
  let zA : ι ⊕ Fin s → A := fun j => ⟨Sum.elim z W j, hmemA j⟩
  let _ : Algebra (MvPolynomial (ι ⊕ Fin s) k) A := (MvPolynomial.aeval zA).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (ι ⊕ Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]
      simp
  have hAfg : A.FG := hBfg.sup ⟨(Set.finite_range (Sum.elim z W)).toFinset, by simp⟩
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  have : Algebra.FiniteType (MvPolynomial (ι ⊕ Fin s) k) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ A
  let ρ : MvPolynomial (ι ⊕ Fin s) k →+* Ω := (MvPolynomial.aeval (Sum.elim z W)).toRingHom
  have hρ : ∀ a, ((algebraMap (MvPolynomial (ι ⊕ Fin s) k) A a : A) : Ω) = ρ a := by
    intro a
    show A.val (MvPolynomial.aeval zA a) = MvPolynomial.aeval (Sum.elim z W) a
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hσ : ∀ P, ρ ((MvPolynomial.rename Sum.inr).toRingHom P) = MvPolynomial.aeval W P := by
    intro P
    show MvPolynomial.aeval (Sum.elim z W) (MvPolynomial.rename Sum.inr P) = _
    rw [MvPolynomial.aeval_rename, Sum.elim_comp_inr]
  have hzfun : (fun i => ρ (MvPolynomial.X (Sum.inl i))) = z := funext fun i => by simp [ρ]
  have : Algebra.IsUnramifiedAt (MvPolynomial (ι ⊕ Fin s) k) (centerIdeal A hA) :=
    isUnramifiedAt_centerIdeal A hA ρ hρ W (MvPolynomial.rename Sum.inr).toRingHom hσ (by rw [hctr]; exact hsep)
      (fun i => MvPolynomial.X (Sum.inl i)) (fun i => by rw [congrFun hzfun i]; exact (hz i).2)
      (by rw [hctr, hzfun]; exact hmax)
  obtain ⟨θ, G, hGm, hG0, hG1, hθ, hAD⟩ := exists_monogenic_of_isUnramifiedAt A hA ρ hρ (Set.range (Sum.elim z W))
    (fun a => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩)
  refine ⟨θ, G, hGm, hG0, hG1, ?_⟩
  apply le_antisymm
  · rw [← hctr]; exact localizationAtCenterSubalgebra_le_of_le fun a ha => hAD a ha
  · apply localizationAtCenterSubalgebra_le_of_le
    rw [Algebra.adjoin_le_iff]
    rintro x (rfl | hx)
    · rw [← hctr]; exact hθ
    · exact hrange hx

end Desingularization.SemistableReduction.Charts
