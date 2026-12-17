import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.UnramifiedCenterIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.StandardEtalePresentation
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent

set_option maxHeartbeats 1600000 in
theorem allChartsHaveStandardForm (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) :
    AllChartsHaveStandardForm k Ω w := by
  intro K S
  obtain ⟨B, hB, hR⟩ := S.aff
  have hmemR : ∀ f, f ∈ S.R ↔ f ∈ localizationAtCenter w B := fun f => by
    rw [← SetLike.mem_coe, hR]; rfl
  have hB0R : coordSubalgebra S ≤ localizationAtCenter w B := by
    refine Algebra.adjoin_le ?_
    rintro f (((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · exact (hmemR _).1 S.x0_mem.1
    · exact (hmemR _).1 (S.x_mem i).1
    · exact (hmemR _).1 (S.y_mem j).1
    · exact (hmemR _).1 (S.W_mem l)
  set A := B ⊔ coordSubalgebra S with hAdef
  have hAB : A ≤ localizationAtCenter w B := sup_le (le_localizationAtCenter B) hB0R
  have hctr : localizationAtCenter w A = localizationAtCenter w B := le_antisymm (localizationAtCenter_le_of_le_localizationAtCenter hAB) (localizationAtCenter_mono le_sup_left)
  have hA : ∀ f ∈ A, w f ≤ 1 := fun f hf => valuation_le_one_of_mem_localizationAtCenter hB.2.1 f (hAB hf)
  have hB0A : coordSubalgebra S ≤ A := le_sup_right
  let _ : Algebra (coordSubalgebra S) A := (Subalgebra.inclusion hB0A).toRingHom.toAlgebra
  have : IsScalarTower (groundValuationRing k w) (coordSubalgebra S) A := IsScalarTower.of_algebraMap_eq fun c => rfl
  have hB0fg : (coordSubalgebra S).FG := by
    refine ⟨(({S.x0} ∪ Set.range S.x ∪ Set.range S.y ∪ Set.range S.W : Set Ω)).toFinite.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]; rfl
  have hAfg : A.FG := hB.1.sup hB0fg
  have : Algebra.FiniteType (groundValuationRing k w) A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  have : Algebra.FiniteType (coordSubalgebra S) A := Algebra.FiniteType.of_restrictScalars_finiteType (groundValuationRing k w) _ A
  let ρ : coordSubalgebra S →+* Ω := (coordSubalgebra S).val.toRingHom
  have hρ : ∀ a, ((algebraMap (coordSubalgebra S) A a : A) : Ω) = ρ a := fun a => rfl
  have hWm : ∀ l, S.W l ∈ coordSubalgebra S := fun l => Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  have hxm : ∀ i, S.x i ∈ coordSubalgebra S := fun i => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hym : ∀ j, S.y j ∈ coordSubalgebra S := fun j => Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
  have hx0m : S.x0 ∈ coordSubalgebra S := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
  let Wb : Fin S.s → coordSubalgebra S := fun l => ⟨S.W l, hWm l⟩
  let σ : MvPolynomial (Fin S.s) (groundValuationRing k w) →+* coordSubalgebra S := (MvPolynomial.aeval Wb).toRingHom
  have hσ : ∀ P, ρ (σ P) = MvPolynomial.aeval S.W P := by
    intro P
    show (coordSubalgebra S).val (MvPolynomial.aeval Wb P) = MvPolynomial.aeval S.W P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hU : Algebra.IsUnramifiedAt (coordSubalgebra S) (centerIdeal A hA) := by
    refine isUnramifiedAt_centerIdeal A hA ρ hρ S.W σ hσ ?_ ?_
    · intro f hf
      rw [hctr] at hf
      exact S.res_sep f ((hmemR f).2 hf)
    · intro f hf h1
      rw [hctr] at hf
      obtain ⟨ϖ, a₀, a', a, b, hϖ, ha₀, ha', ha, hb, he⟩ := S.max_eq f ((hmemR f).2 hf) h1
      have hϖO : ϖ ∈ groundValuationRing k w := hϖ.le
      have hm : ∀ g, g ∈ S.R → g ∈ localizationAtCenter w A := fun g hg => hctr ▸ (hmemR g).1 hg
      refine ⟨Unit ⊕ Unit ⊕ (Fin S.r ⊕ Fin S.c), inferInstance,
        Sum.elim (fun _ => algebraMap (groundValuationRing k w) (coordSubalgebra S) ⟨ϖ, hϖO⟩)
          (Sum.elim (fun _ => ⟨S.x0, hx0m⟩) (Sum.elim (fun i => ⟨S.x i, hxm i⟩) (fun j => ⟨S.y j, hym j⟩))),
        Sum.elim (fun _ => a₀) (Sum.elim (fun _ => a') (Sum.elim a b)), ?_, ?_, ?_⟩
      · rintro ((_ | _) | (_ | (i | j)))
        · exact hϖ
        · exact S.x0_mem.2
        · exact (S.x_mem i).2
        · exact (S.y_mem j).2
      · rintro ((_ | _) | (_ | (i | j)))
        · exact hm _ ha₀
        · exact hm _ ha'
        · exact hm _ (ha i)
        · exact hm _ (hb j)
      · rw [he]
        simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
          Sum.elim_inr]
        have : ρ (algebraMap (groundValuationRing k w) (coordSubalgebra S) ⟨ϖ, hϖO⟩) = algebraMap k Ω ϖ := rfl
        rw [this]
        show _ = a₀ * algebraMap k Ω ϖ + (a' * S.x0 + (∑ i, a i * S.x i + ∑ j, b j * S.y j))
        ring
  obtain ⟨θ, G, hGm, hG0, hG1, hθ, hAD⟩ := exists_standardEtale_presentation_of_isUnramifiedAt A hA ρ hρ (coordSubalgebra S) (fun a => a.2)
  refine ⟨θ, G.map ρ, hGm.map ρ, fun i => by rw [coeff_map]; exact (G.coeff i).2, hG0, hG1, ?_⟩
  show (S.R : Set Ω) = (localizationAtCenter w (coordSubalgebra S ⊔ Algebra.adjoin (groundValuationRing k w) {θ}) : Set Ω)
  rw [hR]
  show (localizationAtCenter w B : Set Ω) = _
  congr 1
  apply le_antisymm
  · rw [← hctr]; exact localizationAtCenter_le_of_le_localizationAtCenter fun a ha => hAD a ha
  · rw [← hctr]
    refine localizationAtCenter_le_of_le_localizationAtCenter (sup_le (hB0A.trans (le_localizationAtCenter A)) ?_)
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hθ

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter
