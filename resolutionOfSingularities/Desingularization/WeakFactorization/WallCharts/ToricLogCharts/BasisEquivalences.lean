import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.SemistableReduction.SeriesFamilies.UnramifiedOverMonoidAlgebra
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts.ToricLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

section
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem isLogChart_of_character {K : Type u} [Field K] [Algebra k K] {Λ : Type} [AddCommGroup Λ] {χ : Λ → K} {d : ℕ}
    {W : Fin d → K} (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W) {r f : ℕ} (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (Q' : Set Λ)
    (Q'' : AddSubmonoid (Fin r → ℤ)) (hfg : Q''.FG) (hsat : Desingularization.SemistableReduction.BallFamilies.IsSaturated Q'')
    (hgen : AddSubgroup.closure (Q'' : Set (Fin r → ℤ)) = ⊤)
    (hQ' : ∀ x, x ∈ Q' ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j) (A : Subalgebra k K) (hAfg : A.FG)
    (hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A) (hU : Desingularization.SemistableReduction.BallFamilies.IsFormallyUnramifiedInclusion (Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k χ Q' W) A) (a₀ : Fin r → ℤ) (ha1 : a₀ ∈ Q'')
    (hunit : ∀ a ∈ Q'', ∃ n : ℕ, n • a₀ - a ∈ Q'') :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (fun _ => ({Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charUnitOnBasisFst hC ψ) a₀} : Set K)) A (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charUnitOnBasisFst hC ψ) Q'' (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charValueOnBasisSnd χ ψ) W a₀ := by
  have heq := Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.monomialSubalgebra_eq_monoidSubalgebra hC ψ Q' Q'' hQ'
  rw [Desingularization.SemistableReduction.BallFamilies.IsFormallyUnramifiedInclusion, ← heq] at hU
  obtain ⟨h, hU⟩ := hU
  have : IsIntegrallyClosed (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := k) (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charUnitOnBasisFst hC ψ) Q'' (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charValueOnBasisSnd χ ψ) W) :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.saturatedMonoidAlgebraIsNormal k K r f d _ Q'' _ W hfg hsat hgen (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.monomialsLinearIndependent_charUnitOnBasisFst hC ψ Q'')
  obtain ⟨hch, hE⟩ := Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.isChart_and_isEtaleInclusion_of_formallyUnramified Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.etaleOfFormallyUnramifiedOverNormalDomain _ A h (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.monomialSubalgebra_fg _ _ _ _ hfg) hAfg hfrac hU
  exact ⟨hch, hfg, hsat, hgen, ⟨h, hE⟩, Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.monomialsLinearIndependent_charUnitOnBasisFst hC ψ Q'', ha1, hunit, fun R _ => rfl⟩

end

theorem top_addSubmonoid_fg (c : ℕ) : (⊤ : AddSubmonoid (Fin c → ℤ)).FG := by
  rw [← AddMonoid.fg_def, ← AddGroup.fg_iff_addMonoid_fg, ← Module.Finite.iff_addGroup_fg]
  infer_instance

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : ToricChart k K} (T : ToricBasis X)

abbrev BasisIndex := Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra

theorem mem_weight_ker_iff (m : Fin X.dim → ℤ) : m ∈ X.weightHom.ker ↔ X.weight m = 0 := Iff.rfl

noncomputable def coefficientEquiv : X.weightHom.ker ≃+ (BasisIndex T → ℤ) where
  toFun m t := T.coefficients t m
  invFun v := ⟨∑ t, v t • T.exponentVectors t, by
    rw [mem_weight_ker_iff]; show X.weightHom _ = 0
    rw [map_sum]; refine Finset.sum_eq_zero fun t _ => ?_
    rw [map_zsmul]; have := T.mem_maximal t; unfold ToricChart.weight at this; rw [this, smul_zero]⟩
  left_inv m := Subtype.ext (T.span m m.2).symm
  right_inv v := by
    funext t'
    simp only [map_sum, map_zsmul, T.dual, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  map_add' a b := by funext t; simp

noncomputable def splitEquiv : Fin (T.numCoords + T.UnitIndex.card) ≃ Fin T.numCoords ⊕ T.UnitIndex :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) T.UnitIndex.equivFin.symm)

noncomputable def indexEquiv : Fin T.numExtra ⊕ Fin (T.numCoords + T.UnitIndex.card) ≃ BasisIndex T :=
  (Equiv.sumCongr (Equiv.refl _) (splitEquiv T)).trans ((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _))

theorem indexEquiv_inl (l : Fin T.numExtra) : indexEquiv T (.inl l) = .inr (.inr l) := rfl

theorem indexEquiv_inr (j : Fin (T.numCoords + T.UnitIndex.card)) : indexEquiv T (.inr j) = Sum.elim Sum.inl (fun u => Sum.inr (Sum.inl u)) (splitEquiv T j) := by
  simp only [indexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, Equiv.sumComm_apply,
    Sum.swap_inr]
  rcases splitEquiv T j with i | u <;> rfl

noncomputable def basisEquiv : X.weightHom.ker ≃+ (Fin T.numExtra → ℤ) × (Fin (T.numCoords + T.UnitIndex.card) → ℤ) :=
  ((coefficientEquiv T).trans (LinearEquiv.funCongrLeft ℤ ℤ (indexEquiv T)).toAddEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℤ ℤ).toAddEquiv

theorem basisEquiv_fst (m : X.weightHom.ker) (l : Fin T.numExtra) : (basisEquiv T m).1 l = T.coefficients (.inr (.inr l)) m := rfl
theorem basisEquiv_snd (m : X.weightHom.ker) (j : Fin (T.numCoords + T.UnitIndex.card)) : (basisEquiv T m).2 j = T.coefficients (indexEquiv T (.inr j)) m := rfl

theorem basisEquiv_symm_single (j : Fin (T.numCoords + T.UnitIndex.card)) :
    (basisEquiv T).symm (0, Pi.single j 1) = ⟨T.exponentVectors (indexEquiv T (.inr j)), T.mem_maximal _⟩ := by
  apply (basisEquiv T).injective
  rw [AddEquiv.apply_symm_apply]
  ext l
  · rw [basisEquiv_fst]; show (0 : ℤ) = T.coefficients _ (T.exponentVectors _)
    rw [T.dual, if_neg]; intro h; rw [← indexEquiv_inl] at h; exact Sum.inl_ne_inr ((indexEquiv T).injective h)
  · rw [basisEquiv_snd]; show (Pi.single j 1 : Fin _ → ℤ) l = T.coefficients _ (T.exponentVectors _)
    rw [T.dual]
    by_cases h : l = j
    · subst h; simp
    · rw [if_neg, Pi.single_eq_of_ne h]
      intro h'; exact h (Sum.inr_injective ((indexEquiv T).injective h'))

end

end Desingularization.WeakFactorization.WallCharts.ToricLogCharts
