import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinMappedCoefficientsAffine
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem carrierBaseChange_of_carrierOfBirationalCharts (h2 : CarrierOfBirationalCharts vk) : CarrierBaseChange vk := by
  intro K K' _ _ _ _ ι A A' φ p p' v hAlg hChart hφ hInd hv htop hKeep
  obtain ⟨N, τ, id0, T, ε, fixT, lev⟩ := p
  obtain ⟨N', τ', id0', T', ε', fixT', lev'⟩ := p'
  obtain ⟨hN, hε, ⟨hTA, hT'⟩, hcoef⟩ := hInd
  dsimp only at hN hε hT' hcoef hAlg hv hKeep ⊢
  subst hN
  obtain ⟨-, B, s, t, hBc, hsX, htX, hsC, htC, hse, hte, hres⟩ := hAlg
  dsimp only at hTA hT' B s t hBc hsX htX hsC htC hse hte hres
  have hT'A : T' ∈ A' := by rw [hT']; exact hφ _
  have hτ'A : ∀ a : A', HasCoeffsIn (A' : Set K') (τ' a) := fun a => hKeep a a.2
  have hcA : ∀ a : A', HasCoeffsIn (A' : Set K') (CarrierBaseChange.constAlgHom (k := k) (σ := Fin N') (a : K')) := by
    classical
    intro a d
    rw [CarrierBaseChange.constAlgHom_apply, coeff_C]
    split_ifs
    · exact a.2
    · exact A'.zero_mem
  have hs1C : ∀ a : A, CarrierBaseChange.mapCoeffs A B hBc φ (s (MvPolynomial.C a)) = CarrierBaseChange.constAlgHom (k := k) (φ a) := by
    intro a
    rw [CarrierBaseChange.constAlgHom_apply, CarrierBaseChange.mapCoeffs_eq_map A B hBc φ _ (C a) (by rw [map_C, hsC]; rfl), map_C]
    rfl
  have hs1X : ∀ i, CarrierBaseChange.mapCoeffs A B hBc φ (s (MvPolynomial.X i)) = X i := by
    intro i
    rw [CarrierBaseChange.mapCoeffs_eq_map A B hBc φ _ (X i) (by rw [map_X, hsX]), map_X]
  have ht2C : ∀ a : A, CarrierBaseChange.mapCoeffs A B hBc φ (t (MvPolynomial.C a)) = τ' (φ a) := by
    intro a
    ext d
    rw [CarrierBaseChange.coeff_mapCoeffs]
    obtain ⟨hf, e⟩ := hcoef a d
    rw [e]
    congr 1
    apply Subtype.ext
    simp [htC]
  have ht2X : ∀ i, CarrierBaseChange.mapCoeffs A B hBc φ (t (MvPolynomial.X i)) = X i := by
    intro i
    rw [CarrierBaseChange.mapCoeffs_eq_map A B hBc φ _ (X i) (by rw [map_X, htX]), map_X]
  have hTb : ∀ b : B, (b : MvPowerSeries (Fin N') K) = C T → CarrierBaseChange.mapCoeffs A B hBc φ b = C T' := by
    intro b hb
    rw [CarrierBaseChange.mapCoeffs_eq_map A B hBc φ b (C ⟨T, hTA⟩) (by rw [map_C, hb]; rfl), map_C, hT']
    rfl
  have hsf : s.FiniteType := by
    letI := s.toAlgebra
    haveI : Algebra.Etale (MvPolynomial (Fin N') A) B := hse
    exact (inferInstance : Algebra.FiniteType (MvPolynomial (Fin N') A) B)
  have htf : t.FiniteType := by
    letI := t.toAlgebra
    haveI : Algebra.Etale (MvPolynomial (Fin N') A) B := hte
    exact (inferInstance : Algebra.FiniteType (MvPolynomial (Fin N') A) B)
  have hc1 := CarrierBaseChange.mapCoeffsToAdjoin_comp_eq A B hBc φ A' hφ CarrierBaseChange.constAlgHom s hs1C hs1X
  have hc2 := CarrierBaseChange.mapCoeffsToAdjoin_comp_eq A B hBc φ A' hφ τ' t ht2C ht2X
  have hid₁ : ∀ f : K', constantCoeff (CarrierBaseChange.constAlgHom (k := k) (σ := Fin N') f) = f := fun f => by
    rw [CarrierBaseChange.constAlgHom_apply, constantCoeff_C]
  exact h2 A' ⟨N', τ', id0', T', ε', fixT', lev'⟩
    (CarrierBaseChange.adjoinMapCoeffsAndVars A B hBc φ A' ((CarrierBaseChange.constAlgHom : K' →ₐ[k] MvPowerSeries (Fin N') K').restrictScalars vk.integer))
    (CarrierBaseChange.adjoinMapCoeffsAndVars A B hBc φ A' (τ'.restrictScalars vk.integer))
    (CarrierBaseChange.polynomialToAdjoin A B hBc φ A' ((CarrierBaseChange.constAlgHom : K' →ₐ[k] MvPowerSeries (Fin N') K').restrictScalars vk.integer))
    (CarrierBaseChange.polynomialToAdjoin A B hBc φ A' (τ'.restrictScalars vk.integer)) hChart hKeep hT'A
    ⟨CarrierBaseChange.hasCoeffsIn_of_mem_adjoinMapCoeffsAndVars A B hBc φ A' hφ _ hcA, CarrierBaseChange.polynomialToAdjoin_X A B hBc φ A' _,
      fun a => (CarrierBaseChange.polynomialToAdjoin_C A B hBc φ A' _ a).trans (CarrierBaseChange.constAlgHom_apply (k := k) _)⟩
    (CarrierBaseChange.isStructureMapThrough_polynomialToAdjoin A B hBc φ A' hφ τ' hτ'A)
    (CarrierBaseChange.formallyUnramified_of_comp_eq s _ _ _ hc1 hse.formallyUnramified (CarrierBaseChange.isGeneratedByMapCoeffsAndPolynomials_polynomialToAdjoin A B hBc φ A' _))
    (CarrierBaseChange.finiteType_of_comp_eq s _ _ _ hc1 hsf (CarrierBaseChange.isGeneratedByMapCoeffsAndPolynomials_polynomialToAdjoin A B hBc φ A' _))
    (CarrierBaseChange.formallyUnramified_of_comp_eq t _ _ _ hc2 hte.formallyUnramified (CarrierBaseChange.isGeneratedByMapCoeffsAndPolynomials_polynomialToAdjoin A B hBc φ A' _))
    (CarrierBaseChange.finiteType_of_comp_eq t _ _ _ hc2 htf (CarrierBaseChange.isGeneratedByMapCoeffsAndPolynomials_polynomialToAdjoin A B hBc φ A' _))
    (fun b hb => CarrierBaseChange.adjoinMapCoeffsAndVars_le_fractionSubalgebra A B hBc φ A' CarrierBaseChange.constAlgHom τ' v hid₁ id0' hChart.2.1
      (fun a => ⟨s (MvPolynomial.C a), (hs1C a).symm⟩) (fun a => by rw [CarrierBaseChange.constAlgHom_apply, hv]) htop hb)
    (fun b hb => CarrierBaseChange.adjoinMapCoeffsAndVars_le_fractionSubalgebra A B hBc φ A' τ' CarrierBaseChange.constAlgHom v id0' hid₁ hChart.2.1
      (fun a => ⟨t (MvPolynomial.C a), (ht2C a).symm⟩) (fun a => by rw [CarrierBaseChange.constAlgHom_apply, hv]) htop hb)
    (CarrierBaseChange.isAffineAwayFromSeries_adjoinMapCoeffsAndVars A B hBc φ A' hφ _ s hc1 T T' hTb (fun q hq hz b => (hres q hq hz b).1))
    (CarrierBaseChange.isAffineAwayFromSeries_adjoinMapCoeffsAndVars A B hBc φ A' hφ _ t hc2 T T' hTb (fun q hq hz b => (hres q hq hz b).2))

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
