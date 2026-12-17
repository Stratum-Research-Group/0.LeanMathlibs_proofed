import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogRegularFFinite
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeAdjoinTranscendental
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

private theorem isPBasis_comp_of_bijective (p : ℕ) [Fact p.Prime] {R E : Type u} [CommRing R] [CharP R p] [Field E] [CharP E p]
    {n : ℕ} (t : Fin n → R) (h : IsPBasis p t) (φ : R →+* E) (hinj : Function.Injective φ)
    (hsurj : Function.Surjective φ) : IsPBasis p (φ ∘ t) :=
  Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_comp_of_injective_of_div_surjective p t h φ hinj fun z => by
    obtain ⟨a, rfl⟩ := hsurj z
    refine ⟨a, 1, ?_, ?_⟩
    · rw [map_one]
      exact one_ne_zero
    · rw [map_one, div_one]

theorem hasPDegree_succ_of_transcendental {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (p : ℕ)
    [Fact p.Prime] [CharP K p] [CharP K' p] (i : K →ₐ[k] K') (μ : K') (htr : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) {n : ℕ} (h : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.HasPDegree p K n) :
    Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.HasPDegree p K' (n + 1) := by
  obtain ⟨t, ht⟩ := h
  let e : K ≃ₐ[k] i.fieldRange := AlgEquiv.ofInjectiveField i
  have : CharP i.fieldRange p :=
    charP_of_injective_ringHom (f := e.toRingEquiv.toRingHom) e.injective p
  have hL : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p i.fieldRange n :=
    ⟨_, isPBasis_comp_of_bijective p t ht e.toRingEquiv.toRingHom e.injective e.surjective⟩
  have hE := Desingularization.LogResolution.PBasisDegree.PDegree.hasPDegree_adjoin_transcendental p μ htr n hL
  have htop' : ∀ z : K', z ∈ IntermediateField.adjoin i.fieldRange ({μ} : Set K') := by
    intro z
    have hle : IntermediateField.adjoin k (Set.range i ∪ {μ}) ≤
        (IntermediateField.adjoin i.fieldRange ({μ} : Set K')).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨x, rfl⟩ | hx)
      · show i x ∈ IntermediateField.adjoin i.fieldRange ({μ} : Set K')
        have hx' : i x = algebraMap i.fieldRange K' ⟨i x, x, rfl⟩ := rfl
        rw [hx']
        exact IntermediateField.algebraMap_mem _ _
      · rw [Set.mem_singleton_iff.1 hx]
        exact IntermediateField.mem_adjoin_simple_self i.fieldRange μ
    exact hle (htop ▸ IntermediateField.mem_top)
  obtain ⟨s, hs⟩ := hE
  have : CharP (IntermediateField.adjoin i.fieldRange ({μ} : Set K')) p :=
    charP_of_injective_algebraMap
      (algebraMap i.fieldRange (IntermediateField.adjoin i.fieldRange ({μ} : Set K'))).injective p
  exact ⟨_, isPBasis_comp_of_bijective p s hs (IntermediateField.adjoin i.fieldRange ({μ} : Set K')).val.toRingHom
    Subtype.val_injective fun z => ⟨⟨z, htop' z⟩, rfl⟩⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters
