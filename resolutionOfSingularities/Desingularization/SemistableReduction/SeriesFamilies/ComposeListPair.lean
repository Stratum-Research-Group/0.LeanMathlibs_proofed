import Desingularization.SemistableReduction.SeriesFamilies.RestrictSpaceMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_composeList_singleton (q : LocalPresentation k K) (g : K) (e : (composeList [q]).σ →₀ ℕ) :
    coeff e ((composeList [q]).τ g) = coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1 (q.τ g) := by
  show coeff _ (q.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp e).2 (C g))) = _
  have : (Finsupp.sumFinsuppEquivProdFinsupp e).2 = 0 := by ext x; exact x.elim
  rw [this, coeff_zero_C]

theorem coeff_composeList_pair (p q : LocalPresentation k K) (g : K) (e : (composeList [p, q]).σ →₀ ℕ) :
    coeff e ((composeList [p, q]).τ g) = coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1
      (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp e).2).1 (q.τ g))) := by
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1
    (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp e).2 ((composeList [q]).τ g))) = _
  rw [coeff_composeList_singleton]

def wordVarEquiv {p q : LocalPresentation k K} {p' q' : LocalPresentation k K'} (h₁ : p'.N = p.N) (h₂ : q'.N = q.N) :
    (composeList [p', q']).σ ≃ (composeList [p, q]).σ :=
  Equiv.sumCongr (finCongr h₁) (Equiv.sumCongr (finCongr h₂) (Equiv.refl Empty))

theorem coeff_composeList_pair_wordVarEquiv {p q : LocalPresentation k K} {p' q' : LocalPresentation k K'} (h₁ : p'.N = p.N) (h₂ : q'.N = q.N) (g : K)
    (d : (composeList [p', q']).σ →₀ ℕ) :
    coeff (Finsupp.equivMapDomain (wordVarEquiv h₁ h₂) d) ((composeList [p, q]).τ g) =
      coeff (Finsupp.equivMapDomain (finCongr h₁) (Finsupp.sumFinsuppEquivProdFinsupp d).1)
        (p.τ (coeff (Finsupp.equivMapDomain (finCongr h₂)
          (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).2).1) (q.τ g))) := by
  rw [coeff_composeList_pair]
  congr 2
  · ext x; rfl
  · congr 2
    ext x; rfl

theorem induces_composeList_pair {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {p q : LocalPresentation k K} {p' q' : LocalPresentation k K'}
    (hp : Induces ξ ρ p p') (hq : Induces ξ ρ q q') :
    ∃ (h₁ : p'.N = p.N) (h₂ : q'.N = q.N), ∀ f : ξ, ∀ d,
      ∃ hf : coeff (Finsupp.equivMapDomain (wordVarEquiv h₁ h₂) d) ((composeList [p, q]).τ f) ∈ ξ,
        coeff d ((composeList [p', q']).τ (ρ f)) = ρ ⟨_, hf⟩ := by
  obtain ⟨h₁, -, -, hp⟩ := hp
  obtain ⟨h₂, -, -, hq⟩ := hq
  refine ⟨h₁, h₂, fun f d => ?_⟩
  obtain ⟨hf2, e2⟩ := hq f (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).2).1
  obtain ⟨hf1, e1⟩ := hp ⟨_, hf2⟩ (Finsupp.sumFinsuppEquivProdFinsupp d).1
  have key := coeff_composeList_pair_wordVarEquiv (p := p) (q := q) h₁ h₂ f d
  refine ⟨key ▸ hf1, ?_⟩
  rw [coeff_composeList_pair, e2, e1]
  congr 1
  exact Subtype.ext key.symm
end

end Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
