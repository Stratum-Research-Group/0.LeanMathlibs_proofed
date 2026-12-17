import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isOpenSubspace_self (F : EquivariantVarietyWithBoundary vk K j) : IsOpenSubspace F.X F.X :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, _, hRA, hAX⟩ := F.inv R hR
    exact ⟨A, hA, hRA, hAX⟩⟩

theorem mapsCoeffsInto_expansionOfList (hC : ChainProperties vk) (hSA : CoeffSpanProperties vk) {F : EquivariantVarietyWithBoundary vk K j} (c : PresentationChain F F.X) {R : Subalgebra vk.integer K} (hR : R ∈ F.X)
    {l : List (LocalPresentation vk K)} (hl : c.IsPresentationWordAt R l) : MapsCoeffsInto (expansionOfList l).τ (R : Set K) :=
  hSA.word_keeps l R.zero_mem fun p hp => (hC.mapsCoeffsInto_of_isMember c F.var F.inv hR ((hC.word_ok c hR hl).1 p hp)).1

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') {σ σ' : Type} (e : σ ↪ σ')

noncomputable def mapRenameCoeffs (P : MvPowerSeries σ K) : MvPowerSeries σ' K' := MvPowerSeries.rename e (map ρ.toRingHom (liftToSubalgebra ξ P))

theorem mapRenameCoeffs_mul {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (ξ : Set K) P) (hQ : HasCoeffsIn (ξ : Set K) Q) :
    mapRenameCoeffs ξ ρ e (P * Q) = mapRenameCoeffs ξ ρ e P * mapRenameCoeffs ξ ρ e Q := by
  unfold mapRenameCoeffs; rw [liftToSubalgebra_mul ξ hP hQ, map_mul, map_mul]

theorem mapRenameCoeffs_C {c : K} (hc : c ∈ ξ) : mapRenameCoeffs ξ ρ e (C c : MvPowerSeries σ K) = C (ρ ⟨c, hc⟩) := by
  unfold mapRenameCoeffs; rw [liftToSubalgebra_C ξ hc, map_C, rename_C]; rfl

theorem exists_embDomain_eq (e : σ ≃ σ') (d' : σ' →₀ ℕ) : ∃ d, Finsupp.embDomain e.toEmbedding d = d' :=
  ⟨Finsupp.equivMapDomain e.symm d', by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    simp⟩

theorem embDomain_eq_equivMapDomain (e : σ ≃ σ') (d : σ →₀ ℕ) : Finsupp.embDomain e.toEmbedding d = Finsupp.equivMapDomain e d := by
  rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]; rfl

theorem mapRenameCoeffs_apply_of_coeff_eq (e : σ ≃ σ') (τ : K → MvPowerSeries σ K) (τ' : K' → MvPowerSeries σ' K') (f : ξ)
    (h : ∀ d, ∃ h : coeff d (τ f) ∈ ξ, coeff (Finsupp.equivMapDomain e d) (τ' (ρ f)) = ρ ⟨_, h⟩) :
    mapRenameCoeffs ξ ρ e.toEmbedding (τ f) = τ' (ρ f) := by
  ext d'
  obtain ⟨d, rfl⟩ := exists_embDomain_eq e d'
  obtain ⟨hd, hd'⟩ := h d
  unfold mapRenameCoeffs
  rw [coeff_embDomain_rename, coeff_map, coeff_liftToSubalgebra ξ _ d hd, embDomain_eq_equivMapDomain, hd']
  rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
