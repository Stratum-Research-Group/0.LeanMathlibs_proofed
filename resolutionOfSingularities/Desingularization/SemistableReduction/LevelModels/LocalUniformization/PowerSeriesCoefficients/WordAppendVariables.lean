import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

noncomputable def wordAppendVarsEquiv (p : LocalPresentation vk K) : (l : List (LocalPresentation vk K)) → (expansionOfList (l ++ [p])).σ ≃ (expansionOfList l).σ ⊕ Fin p.N
  | [] => (Equiv.sumEmpty (Fin p.N) Empty).trans (Equiv.emptySum Empty (Fin p.N)).symm
  | q :: l => (Equiv.sumCongr (Equiv.refl (Fin q.N)) (wordAppendVarsEquiv p l)).trans (Equiv.sumAssoc _ _ _).symm

theorem coeff_expansionOfList_append_singleton (p : LocalPresentation vk K) : ∀ (l : List (LocalPresentation vk K)) (x : K) (d : (expansionOfList l).σ ⊕ Fin p.N →₀ ℕ),
    coeff (Finsupp.equivMapDomain (wordAppendVarsEquiv p l).symm d) ((expansionOfList (l ++ [p])).τ x) = coeff d (composeExpansions (expansionOfList l).τ p.τ x)
  | [], x, d => by
    classical
    revert d
    change ∀ d : Empty ⊕ Fin p.N →₀ ℕ,
      coeff (Finsupp.equivMapDomain ((Equiv.sumEmpty (Fin p.N) Empty).trans (Equiv.emptySum Empty (Fin p.N)).symm).symm d)
        (composeExpansions p.τ (fun f => (C f : MvPowerSeries Empty K)) x) =
      coeff d (composeExpansions (fun f => (C f : MvPowerSeries Empty K)) p.τ x)
    intro d
    change coeff _ (p.τ (coeff _ (C x : MvPowerSeries Empty K))) = coeff _ (C (coeff _ (p.τ x)) : MvPowerSeries Empty K)
    rw [coeff_C, coeff_C, if_pos (Subsingleton.elim _ _), if_pos (Subsingleton.elim _ _)]
    have hL : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain
        ((Equiv.sumEmpty (Fin p.N) Empty).trans (Equiv.emptySum Empty (Fin p.N)).symm).symm d)).1 =
        (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
      ext a; simp [Finsupp.equivMapDomain_apply]
    rw [hL]
  | q :: l, x, d => by
    revert d
    change ∀ d : (Fin q.N ⊕ (expansionOfList l).σ) ⊕ Fin p.N →₀ ℕ,
      coeff (Finsupp.equivMapDomain ((Equiv.sumCongr (Equiv.refl (Fin q.N)) (wordAppendVarsEquiv p l)).trans
        (Equiv.sumAssoc _ _ _).symm).symm d) (composeExpansions q.τ (expansionOfList (l ++ [p])).τ x) =
      coeff d (composeExpansions (composeExpansions q.τ (expansionOfList l).τ) p.τ x)
    intro d
    change coeff _ (q.τ (coeff _ ((expansionOfList (l ++ [p])).τ x))) =
      coeff _ (q.τ (coeff _ ((expansionOfList l).τ (coeff _ (p.τ x)))))
    set d'' : (expansionOfList l).σ ⊕ Fin p.N →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm
      ((Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).1).2,
        (Finsupp.sumFinsuppEquivProdFinsupp d).2) with hd''
    have hB : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain ((Equiv.sumCongr (Equiv.refl (Fin q.N))
        (wordAppendVarsEquiv p l)).trans (Equiv.sumAssoc _ _ _).symm).symm d)).2 = Finsupp.equivMapDomain (wordAppendVarsEquiv p l).symm d'' := by
      ext b
      rcases h : wordAppendVarsEquiv p l b with w | r <;> simp [Finsupp.equivMapDomain_apply, hd'', h]
    have hA : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain ((Equiv.sumCongr (Equiv.refl (Fin q.N))
        (wordAppendVarsEquiv p l)).trans (Equiv.sumAssoc _ _ _).symm).symm d)).1 =
        (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).1).1 := by
      ext a; simp [Finsupp.equivMapDomain_apply]
    rw [hA, hB, coeff_expansionOfList_append_singleton p l x d'']
    change coeff _ (q.τ (coeff _ ((expansionOfList l).τ (coeff _ (p.τ x))))) = _
    simp [hd'']

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
