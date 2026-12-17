import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ExtOfPthPowerGenerators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
theorem PowerSeriesHomExtensionLaws.algHom_ext_of_eq_on_algebraMap {k : Type u} [Field k] (_hB : PowerSeriesHomExtensionLaws k) {K L : Type u} [Field K] [Algebra k K] [CommRing L]
    [Algebra (⊥ : Subfield k) L] (S : Set K) (φ ψ : K →ₐ[(⊥ : Subfield k)] L) (hS : IntermediateField.adjoin k S = ⊤)
    (hk : ∀ c : k, φ (algebraMap k K c) = ψ (algebraMap k K c)) (h : ∀ f ∈ S, φ f = ψ f) : φ = ψ :=
  AlgHom.ext fun f => PowerSeriesHomExtension.ringHom_eqOn_adjoin S φ.toRingHom ψ.toRingHom hk h f (by rw [hS]; trivial)
theorem PowerSeriesHomExtensionLaws.algHom_ext_of_range_algebraMap_subset {k : Type u} [Field k] (hB : PowerSeriesHomExtensionLaws k) {K L : Type u} [Field K] [Algebra k K] [CommRing L]
    [Algebra (⊥ : Subfield k) L] (S : Set K) (φ ψ : K →ₐ[(⊥ : Subfield k)] L) (hS : IntermediateField.adjoin k S = ⊤)
    (h : ∀ f ∈ S, φ f = ψ f) (hk : ∀ c : k, algebraMap k K c ∈ S := by (intro c; first | exact Or.inl ⟨_, AlgHom.commutes _ c⟩ | exact ⟨_, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, AlgHom.commutes _ c⟩) | exact Or.inl (IntermediateField.algebraMap_mem _ c) | exact Or.inl ⟨⟨_, IntermediateField.algebraMap_mem _ c⟩, rfl⟩)) : φ = ψ :=
  hB.algHom_ext_of_eq_on_algebraMap S φ ψ hS (fun c => h _ (hk c)) h
theorem PowerSeriesHomExtension.algHom_ext_of_range_algebraMap_subset {k : Type u} [Field k] {K L : Type u} [Field K] [Algebra k K] [CommRing L]
    [Algebra (⊥ : Subfield k) L] (S : Set K) (φ ψ : K →ₐ[(⊥ : Subfield k)] L) (hS : IntermediateField.adjoin k S = ⊤)
    (h : ∀ f ∈ S, φ f = ψ f) (hk : ∀ c : k, algebraMap k K c ∈ S := by (intro c; first | exact Or.inl ⟨_, AlgHom.commutes _ c⟩ | exact ⟨_, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, AlgHom.commutes _ c⟩) | exact Or.inl (IntermediateField.algebraMap_mem _ c) | exact Or.inl ⟨⟨_, IntermediateField.algebraMap_mem _ c⟩, rfl⟩)) : φ = ψ :=
  AlgHom.ext fun f => PowerSeriesHomExtension.ringHom_eqOn_adjoin S φ.toRingHom ψ.toRingHom (fun c => h _ (hk c)) h f (by rw [hS]; trivial)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
