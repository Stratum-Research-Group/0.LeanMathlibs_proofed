import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorusPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

lemma coeff_rename_inl_mul_rename_inr {R : Type*} [CommSemiring R] {σ τ : Type*} (A : MvPowerSeries σ R)
    (B : MvPowerSeries τ R) (d : σ ⊕ τ →₀ ℕ) :
    coeff d (rename (Function.Embedding.inl : σ ↪ σ ⊕ τ) A *
        rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) B) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 A *
        coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 B := by
  classical
  set d1 := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  set d2 := (Finsupp.sumFinsuppEquivProdFinsupp d).2
  have hd : Finsupp.embDomain Function.Embedding.inl d1 + Finsupp.embDomain Function.Embedding.inr d2 = d := by
    ext (a | a)
    · simp [d1]
    · simp [d2]
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.embDomain Function.Embedding.inl d1,
    Finsupp.embDomain Function.Embedding.inr d2)]
  · rw [coeff_embDomain_rename, coeff_embDomain_rename]
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    by_cases hp : p ∈ Set.range (Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ τ))
    · by_cases hq : q ∈ Set.range (Finsupp.mapDomain (Function.Embedding.inr : τ ↪ σ ⊕ τ))
      · exfalso; apply hne
        obtain ⟨p', rfl⟩ := hp
        obtain ⟨q', rfl⟩ := hq
        rw [← Finsupp.embDomain_eq_mapDomain, ← Finsupp.embDomain_eq_mapDomain] at hpq ⊢
        have h1 : p' = d1 := by
          ext a
          have := congrArg (fun x => x (Sum.inl a)) hpq
          simpa [d1, Finsupp.embDomain_of_notMem_range] using this
        have h2 : q' = d2 := by
          ext a
          have := congrArg (fun x => x (Sum.inr a)) hpq
          simpa [d2, Finsupp.embDomain_of_notMem_range] using this
        rw [h1, h2]
      · rw [coeff_rename_eq_zero _ _ hq, mul_zero]
    · rw [coeff_rename_eq_zero _ _ hp, zero_mul]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hd) h

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ}

theorem eq_of_isTorusPresentation {G : TorusGrading vk K j} {p p' : LocalPresentation vk K} (hp : IsTorusPresentation G p) (hp' : IsTorusPresentation G p') :
    p = p' := by
  obtain ⟨h, hτ⟩ := expansion_eq_C_mul_character_of_isTorusPresentation hp
  obtain ⟨h', hτ'⟩ := expansion_eq_C_mul_character_of_isTorusPresentation hp'
  obtain ⟨hT, hε, -, -⟩ := hp
  obtain ⟨hT', hε', -, -⟩ := hp'
  cases p with
  | mk N τ id0 T ε fixT =>
  cases p' with
  | mk N' τ' id0' T' ε' fixT' =>
  simp only at h h' hτ hτ' hT hT' hε hε'
  subst h
  subst h'
  subst hT
  subst hT'
  obtain rfl : ε = ε' := funext fun i => (hε i).trans (hε' i).symm
  obtain rfl : τ = τ' := algHom_ext_torusGrading G τ τ' (fun l f hf => by rw [hτ l f hf, hτ' l f hf])
  rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
