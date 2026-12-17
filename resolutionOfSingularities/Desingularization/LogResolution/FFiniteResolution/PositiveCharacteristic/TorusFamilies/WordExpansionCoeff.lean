import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictIdealMonomials
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_wordExpansion_singleton (q : LocalPresentation k K) (g : K) (e : (wordExpansion [q]).σ →₀ ℕ) :
    coeff e ((wordExpansion [q]).τ g) = coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1 (q.τ g) := by
  show coeff _ (q.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp e).2 (C g))) = _
  have h0 : (Finsupp.sumFinsuppEquivProdFinsupp e).2 = 0 := by
    ext x
    exact x.elim
  rw [h0, coeff_zero_C]

theorem coeff_wordExpansion_pair (p q : LocalPresentation k K) (g : K) (e : (wordExpansion [p, q]).σ →₀ ℕ) :
    coeff e ((wordExpansion [p, q]).τ g) = coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1
      (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp e).2).1 (q.τ g))) := by
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp e).1
    (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp e).2 ((wordExpansion [q]).τ g))) = _
  rw [coeff_wordExpansion_singleton]

def wordVarEquiv {p q : LocalPresentation k K} {p' q' : LocalPresentation k K'} (h₁ : p'.N = p.N) (h₂ : q'.N = q.N) :
    (wordExpansion [p', q']).σ ≃ (wordExpansion [p, q]).σ :=
  Equiv.sumCongr (finCongr h₁) (Equiv.sumCongr (finCongr h₂) (Equiv.refl Empty))

theorem coeff_wordExpansion_pair_wordVarEquiv {p q : LocalPresentation k K} {p' q' : LocalPresentation k K'} (h₁ : p'.N = p.N) (h₂ : q'.N = q.N) (g : K)
    (d : (wordExpansion [p', q']).σ →₀ ℕ) :
    coeff (Finsupp.equivMapDomain (wordVarEquiv h₁ h₂) d) ((wordExpansion [p, q]).τ g) =
      coeff (Finsupp.equivMapDomain (finCongr h₁) (Finsupp.sumFinsuppEquivProdFinsupp d).1)
        (p.τ (coeff (Finsupp.equivMapDomain (finCongr h₂)
          (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).2).1) (q.τ g))) := by
  rw [coeff_wordExpansion_pair]
  congr 2
  · ext x
    rfl
  · congr 2
    ext x
    rfl

theorem exists_coeff_wordExpansion_residueMap {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {p q : LocalPresentation k K} {p' q' : LocalPresentation k K'}
    (hp : InducesPresentation ξ ρ p p') (hq : InducesPresentation ξ ρ q q') :
    ∃ (h₁ : p'.N = p.N) (h₂ : q'.N = q.N), ∀ f : ξ, ∀ d,
      ∃ hf : coeff (Finsupp.equivMapDomain (wordVarEquiv h₁ h₂) d) ((wordExpansion [p, q]).τ f) ∈ ξ,
        coeff d ((wordExpansion [p', q']).τ (ρ f)) = ρ ⟨_, hf⟩ := by
  obtain ⟨h₁, -, -, hp⟩ := hp
  obtain ⟨h₂, -, -, hq⟩ := hq
  refine ⟨h₁, h₂, fun f d => ?_⟩
  obtain ⟨hf2, e2⟩ := hq f (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp d).2).1
  obtain ⟨hf1, e1⟩ := hp ⟨_, hf2⟩ (Finsupp.sumFinsuppEquivProdFinsupp d).1
  have key := coeff_wordExpansion_pair_wordVarEquiv (p := p) (q := q) h₁ h₂ f d
  refine ⟨key ▸ hf1, ?_⟩
  rw [coeff_wordExpansion_pair, e2, e1]
  congr 1
  exact Subtype.ext key.symm
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
