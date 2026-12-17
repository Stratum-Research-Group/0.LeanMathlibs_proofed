import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleSemistableChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.UnramifiedChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.StandardChart
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableChartLocalUniformization

set_option maxHeartbeats 1600000 in
theorem chart_isPrestandard (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) :
    IsPreStandard k Ω w := by
  intro K S
  obtain ⟨B, hB, hR⟩ := S.aff
  have hmemR : ∀ f, f ∈ S.R ↔ f ∈ localizationAtCenter w B := fun f => by
    rw [← SetLike.mem_coe, hR]; rfl
  have hB0R : baseAlgebra S ≤ localizationAtCenter w B := by
    refine Algebra.adjoin_le ?_
    rintro f (((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · exact (hmemR _).1 S.x0_mem.1
    · exact (hmemR _).1 (S.x_mem i).1
    · exact (hmemR _).1 (S.y_mem j).1
    · exact (hmemR _).1 (S.W_mem l)
  set A := B ⊔ baseAlgebra S with hAdef
  have hAB : A ≤ localizationAtCenter w B := sup_le (le_centerLocalRing B) hB0R
  have hctr : localizationAtCenter w A = localizationAtCenter w B := le_antisymm (centerLocalRing_le_centerLocalRing hAB) (centerLocalRing_mono le_sup_left)
  have hA : ∀ f ∈ A, w f ≤ 1 := fun f hf => centerLocalRing_le_one hB.2.1 f (hAB hf)
  have hB0A : baseAlgebra S ≤ A := le_sup_right
  let _ : Algebra (baseAlgebra S) A := (Subalgebra.inclusion hB0A).toRingHom.toAlgebra
  have : IsScalarTower (valuationRing k w) (baseAlgebra S) A := IsScalarTower.of_algebraMap_eq fun c => rfl
  have hB0fg : (baseAlgebra S).FG := by
    refine ⟨(({S.x0} ∪ Set.range S.x ∪ Set.range S.y ∪ Set.range S.W : Set Ω)).toFinite.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]; rfl
  have hAfg : A.FG := hB.1.sup hB0fg
  have : Algebra.FiniteType (valuationRing k w) A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  have : Algebra.FiniteType (baseAlgebra S) A := Algebra.FiniteType.of_restrictScalars_finiteType (valuationRing k w) _ A
  let ρ : baseAlgebra S →+* Ω := (baseAlgebra S).val.toRingHom
  have hρ : ∀ a, ((algebraMap (baseAlgebra S) A a : A) : Ω) = ρ a := fun a => rfl
  have hWm : ∀ l, S.W l ∈ baseAlgebra S := fun l => Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  have hxm : ∀ i, S.x i ∈ baseAlgebra S := fun i => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hym : ∀ j, S.y j ∈ baseAlgebra S := fun j => Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
  have hx0m : S.x0 ∈ baseAlgebra S := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
  let Wb : Fin S.s → baseAlgebra S := fun l => ⟨S.W l, hWm l⟩
  let σ : MvPolynomial (Fin S.s) (valuationRing k w) →+* baseAlgebra S := (MvPolynomial.aeval Wb).toRingHom
  have hσ : ∀ P, ρ (σ P) = MvPolynomial.aeval S.W P := by
    intro P
    show (baseAlgebra S).val (MvPolynomial.aeval Wb P) = MvPolynomial.aeval S.W P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hU : Algebra.IsUnramifiedAt (baseAlgebra S) (centerIdeal A hA) := by
    refine isUnramified A hA ρ hρ S.W σ hσ ?_ ?_
    · intro f hf
      rw [hctr] at hf
      exact S.res_sep f ((hmemR f).2 hf)
    · intro f hf h1
      rw [hctr] at hf
      obtain ⟨ϖ, a₀, a', a, b, hϖ, ha₀, ha', ha, hb, he⟩ := S.max_eq f ((hmemR f).2 hf) h1
      have hϖO : ϖ ∈ valuationRing k w := hϖ.le
      have hm : ∀ g, g ∈ S.R → g ∈ localizationAtCenter w A := fun g hg => hctr ▸ (hmemR g).1 hg
      refine ⟨Unit ⊕ Unit ⊕ (Fin S.r ⊕ Fin S.c), inferInstance,
        Sum.elim (fun _ => algebraMap (valuationRing k w) (baseAlgebra S) ⟨ϖ, hϖO⟩)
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
        have : ρ (algebraMap (valuationRing k w) (baseAlgebra S) ⟨ϖ, hϖO⟩) = algebraMap k Ω ϖ := rfl
        rw [this]
        show _ = a₀ * algebraMap k Ω ϖ + (a' * S.x0 + (∑ i, a i * S.x i + ∑ j, b j * S.y j))
        ring
  obtain ⟨θ, G, hGm, hG0, hG1, hθ, hAD⟩ := standardSemistableRing_of_unramified A hA ρ hρ (baseAlgebra S) (fun a => a.2)
  refine ⟨θ, G.map ρ, hGm.map ρ, fun i => by rw [coeff_map]; exact (G.coeff i).2, hG0, hG1, ?_⟩
  show (S.R : Set Ω) = (localizationAtCenter w (baseAlgebra S ⊔ Algebra.adjoin (valuationRing k w) {θ}) : Set Ω)
  rw [hR]
  show (localizationAtCenter w B : Set Ω) = _
  congr 1
  apply le_antisymm
  · rw [← hctr]; exact centerLocalRing_le_centerLocalRing fun a ha => hAD a ha
  · rw [← hctr]
    refine centerLocalRing_le_centerLocalRing (sup_le (hB0A.trans (le_centerLocalRing A)) ?_)
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hθ

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
