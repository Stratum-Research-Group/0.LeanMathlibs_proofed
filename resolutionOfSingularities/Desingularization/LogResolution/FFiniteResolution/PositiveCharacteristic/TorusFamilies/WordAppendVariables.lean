import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

noncomputable def wordAppendVarsEquiv (p : LocalPresentation k K) : (l : List (LocalPresentation k K)) → (wordExpansion (l ++ [p])).σ ≃ (wordExpansion l).σ ⊕ Fin p.N
  | [] => (Equiv.sumEmpty (Fin p.N) Empty).trans (Equiv.emptySum Empty (Fin p.N)).symm
  | q :: l => (Equiv.sumCongr (Equiv.refl (Fin q.N)) (wordAppendVarsEquiv p l)).trans (Equiv.sumAssoc _ _ _).symm

theorem coeff_wordExpansion_append_singleton (p : LocalPresentation k K) : ∀ (l : List (LocalPresentation k K)) (x : K) (d : (wordExpansion l).σ ⊕ Fin p.N →₀ ℕ),
    coeff (Finsupp.equivMapDomain (wordAppendVarsEquiv p l).symm d) ((wordExpansion (l ++ [p])).τ x) = coeff d (compExpansion (wordExpansion l).τ p.τ x)
  | [], x, d => by
    classical
    revert d
    change ∀ d : Empty ⊕ Fin p.N →₀ ℕ,
      coeff (Finsupp.equivMapDomain ((Equiv.sumEmpty (Fin p.N) Empty).trans (Equiv.emptySum Empty (Fin p.N)).symm).symm d)
        (compExpansion p.τ (fun f => (C f : MvPowerSeries Empty K)) x) =
      coeff d (compExpansion (fun f => (C f : MvPowerSeries Empty K)) p.τ x)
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
    change ∀ d : (Fin q.N ⊕ (wordExpansion l).σ) ⊕ Fin p.N →₀ ℕ,
      coeff (Finsupp.equivMapDomain ((Equiv.sumCongr (Equiv.refl (Fin q.N)) (wordAppendVarsEquiv p l)).trans
        (Equiv.sumAssoc _ _ _).symm).symm d) (compExpansion q.τ (wordExpansion (l ++ [p])).τ x) =
      coeff d (compExpansion (compExpansion q.τ (wordExpansion l).τ) p.τ x)
    intro d
    change coeff _ (q.τ (coeff _ ((wordExpansion (l ++ [p])).τ x))) =
      coeff _ (q.τ (coeff _ ((wordExpansion l).τ (coeff _ (p.τ x)))))
    set d'' : (wordExpansion l).σ ⊕ Fin p.N →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm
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
    rw [hA, hB, coeff_wordExpansion_append_singleton p l x d'']
    change coeff _ (q.τ (coeff _ ((wordExpansion l).τ (coeff _ (p.τ x))))) = _
    simp [hd'']

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
