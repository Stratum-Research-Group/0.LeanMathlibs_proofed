import Desingularization.SemistableReduction.SeriesFamilies.InducedRingHom
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_induces_of_isResidueMap (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (p : LocalPresentation k K) : IsResidueMap ξ ρ → PreservesCoeffs p.τ ξ →
    PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ) → p.T ∈ ξ → ∃ p', Induces ξ ρ p p' := by
  rintro ⟨hs, hker⟩ hk hkn hT
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  have hk' : PreservesCoeffs τ ξ := hk
  have hkn' : PreservesCoeffs τ (Desingularization.LogRegularModels.nonUnits ξ) := hkn
  have hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictedRingHom ξ τ hk' f) = 0 := by
    intro f hf
    have hn : (f : K) ∈ Desingularization.LogRegularModels.nonUnits ξ := ⟨f.2, (hker f).1 hf⟩
    ext d
    rw [coeff_map, map_zero]
    exact (hker _).2 (hkn' _ hn d).2
  have hτ' := inducedAlgHom_apply ξ ρ τ hk' hs hK
  refine ⟨⟨N, inducedAlgHom ξ ρ τ hk' hs hK, ?_, ρ ⟨T, hT⟩, ε, ?_⟩, ?_⟩
  · intro x
    obtain ⟨f, rfl⟩ := hs x
    rw [hτ', ← coeff_zero_eq_constantCoeff_apply, coeff_map]
    exact congrArg ρ (Subtype.ext (by
      show coeff 0 (τ f) = f
      rw [coeff_zero_eq_constantCoeff_apply]; exact i0 f))
  · rw [hτ', restrictedRingHom_eq_of_map_val_eq ξ τ hk' ⟨T, hT⟩ (G := C ⟨T, hT⟩) (by simp [fT]), map_C]
    rfl
  · rw [induces_mk_iff]
    exact ⟨fun _ => rfl, ⟨hT, rfl⟩, isInducedAlong_of_exists_series fun f => ⟨restrictedRingHom ξ τ hk' f, map_val_restrictedRingHom _ _ _ _, (hτ' f).symm⟩⟩

theorem isGroupLaw_of_induces (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (p : LocalPresentation k K) (p' : LocalPresentation k K') :
    Function.Surjective ρ → Induces ξ ρ p p' → p.IsGroupLaw → p'.IsGroupLaw := by
  intro hs hind hg
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨h, -⟩ := id hind
  subst h
  rw [induces_mk_iff] at hind
  obtain ⟨hε, ⟨hT, rfl⟩, hI⟩ := hind
  dsimp only [LocalPresentation.IsGroupLaw] at hg ⊢
  intro x
  obtain ⟨f, rfl⟩ := hs x
  let L : Fin N' → MvPowerSeries (Fin N' ⊕ Fin N') ξ := fun i => X (Sum.inl i) + X (Sum.inr i) +
    (if ε i then C ⟨T, hT⟩ * X (Sum.inl i) * X (Sum.inr i) else 0)
  have hL0 : ∀ i, constantCoeff (L i) = 0 := by
    intro i; by_cases hi : ε i <;> simp [L, hi]
  have hLv : (fun i => map ξ.val.toRingHom (L i)) = fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin N' ⊕ Fin N') K) := by
    funext i; by_cases hi : ε i <;> simp [L, hi]
  obtain ⟨G, hG1, hG2⟩ := hI.exists_map_val_eq_and_map_eq f
  obtain ⟨H, hH1, hH2⟩ := (hI.compExpand hI).exists_map_val_eq_and_map_eq f
  have hHG : H = subst L G := map_val_injective ξ _ (by
    rw [map_subst _ L hL0, hH1, hG1, hLv]; exact hg f)
  rw [← hH2, hHG, map_subst _ L hL0, hG2]
  congr 1
  funext i
  by_cases hi : ε i <;> simp [L, hi, hε i]

end Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties
