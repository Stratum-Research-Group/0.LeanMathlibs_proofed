import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GenericPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

universe u

namespace ComponentAdjacency

variable {k : Type u} [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.existsBoundaryComponentDecomposition_of_gradingProperties (hb : ChartAxioms k) (hv : VarietyProperties k) (hm : ModelProperties k) (hg : GradingProperties k) : ExistsBoundaryComponentDecomposition k := by
  intro K _ _ _ j F W V hW hVW hVi
  obtain ⟨hWv, -, -, hQ, -, -⟩ := hm.var hW
  have hgens : ∀ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → F.G.IsHomogeneous A → spec A ⊆ V → ∃ S : Set K, S ⊆ A ∧
      (∀ f ∈ S, IsHomogeneous F.G f) ∧ ∀ R ∈ spec A, pullback F.X F.π R = spanIn R S := fun A hA hAi hAV => by
    obtain ⟨S, hSA, hSh, hS⟩ := hQ.2.1 A hA hAi (hAV.trans hVW.1)
    exact ⟨S, hSA, hSh, hS⟩
  let ι := {A : Subalgebra k K // Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ F.G.IsHomogeneous A ∧ spec A ⊆ V}
  obtain ⟨s, hs, hsU⟩ := hv.subcover (W := W) (fun i : ι => spec i.1) hWv
    (fun i => ⟨i.2.2.2.trans hVW.1, fun R hR => ⟨i.1, i.2.1, hR, subset_rfl⟩⟩)
  have hcov : ∀ R ∈ V, ∃ i ∈ s, R ∈ spec (i : ι).1 := by
    intro R hR
    obtain ⟨A, hA, hAi, hRA, hAV⟩ := hVi R hR
    have : R ∈ ⋃ i : ι, spec i.1 := Set.mem_iUnion.2 ⟨⟨A, hA, hAi, hAV⟩, hRA⟩
    rw [hsU] at this
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
    obtain ⟨his, hRi⟩ := Set.mem_iUnion.1 hi
    exact ⟨i, his, hRi⟩
  have hE : ∀ i : ι, ∃ E : Set (Subalgebra k K), E.Finite ∧ ∀ R ∈ spec i.1,
      (R ∈ V ∧ (1 : K) ∉ pullback F.X F.π R) → ∃ η ∈ E, (η ∈ V ∧ (1 : K) ∉ pullback F.X F.π η) ∧ R ≤ η := by
    intro i
    obtain ⟨S, hSA, -, hS⟩ := hgens i.1 i.2.1 i.2.2.1 i.2.2.2
    exact exists_finite_generic_points hb i.2.1 hSA hS i.2.2.2
  choose E hEf hEg using hE
  obtain ⟨n, C, hCZ, hCcov, hCdis, hCne, hCcl, hCconn⟩ :=
    exists_finite_chain_components (BoundaryComponentGluing.boundary F V) (⋃ i ∈ s, E i) (hs.biUnion fun i _ => hEf i) (by
      intro R hR
      obtain ⟨i, his, hRi⟩ := hcov R hR.1
      obtain ⟨η, hη, hηZ, hle⟩ := hEg i R hRi hR
      exact ⟨η, Set.mem_biUnion his hη, hηZ, hle⟩)
  refine ⟨n, C, hCZ, hCcov, hCdis, fun i => ?_⟩
  have hoff : ∀ R, R ∈ BoundaryComponentGluing.withoutOtherPieces V C i ↔ R ∈ V ∧ (R ∈ BoundaryComponentGluing.boundary F V → R ∈ C i) := by
    intro R
    constructor
    · rintro ⟨hRV, hR⟩
      refine ⟨hRV, fun hZ => ?_⟩
      obtain ⟨i', hi'⟩ := hCcov R hZ
      by_cases h : i' = i
      · subst h; exact hi'
      · exact absurd hi' (hR i' h)
    · rintro ⟨hRV, hR⟩
      refine ⟨hRV, fun i' hi' hRi' => ?_⟩
      exact Set.disjoint_left.1 (hCdis i' i hi') hRi' (hR (hCZ i' hRi'))
  have hchart : ∀ R ∈ BoundaryComponentGluing.withoutOtherPieces V C i, ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ F.G.IsHomogeneous A ∧ R ∈ spec A ∧
      spec A ⊆ BoundaryComponentGluing.withoutOtherPieces V C i := by
    intro R hR
    rw [hoff] at hR
    obtain ⟨A, hA, hAi, hRA, hAV⟩ := hVi R hR.1
    obtain ⟨S, hSA, hSh, hS⟩ := hgens A hA hAi hAV
    obtain ⟨f, hfA, hfh, hfu, hfD⟩ := exists_homogeneous_isUnit_neighborhood_subset hb F.G hA hAi hSA hSh hS hAV (C i)
      (fun R₁ h₁ R' hR' hle => hCcl i R₁ h₁ R' hR' hle) hRA hR.2
    obtain ⟨hAf, hspec⟩ := hb.away_chart hA hfA hfu.2.1
    refine ⟨away A f, hAf, ?_, ?_, ?_⟩
    · obtain ⟨l, hl⟩ := hfh
      exact hg.adjoin (G := F.G) (S := {f⁻¹}) hAi (by rintro x rfl; exact ⟨-l, F.G.inv l f hl⟩)
    · rw [hspec]; exact ⟨hRA, hfu⟩
    · rw [hspec]
      rintro R' ⟨hR'A, hR'u⟩
      rw [hoff]
      exact ⟨hAV hR'A, hfD R' hR'A hR'u⟩
  have hmem : ∀ R, (R ∈ BoundaryComponentGluing.withoutOtherPieces V C i ∧ (1 : K) ∉ pullback F.X F.π R) ↔ R ∈ C i := by
    intro R
    constructor
    · rintro ⟨hR, h1⟩
      exact ((hoff R).1 hR).2 ⟨((hoff R).1 hR).1, h1⟩
    · intro hR
      exact ⟨(hoff R).2 ⟨(hCZ i hR).1, fun _ => hR⟩, (hCZ i hR).2⟩
  refine ⟨⟨fun R hR => ((hoff R).1 hR).1, fun R hR => ?_⟩, fun R hR => hchart R hR, ?_⟩
  · obtain ⟨A, hA, -, hRA, hAV⟩ := hchart R hR
    exact ⟨A, hA, hRA, hAV⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR⟩ := hCne i
    exact ⟨R, ((hmem R).2 hR).1, ((hmem R).2 hR).2⟩
  · intro A B hAB hdis hAc hBc
    have hinv : ∀ R ∈ C i, ∀ R' ∈ C i, R ≤ R' → (R ∈ A ↔ R' ∈ A) := by
      intro R hR R' hR' hle
      have hR1 := (hmem R).2 hR
      have hR2 := (hmem R').2 hR'
      constructor
      · intro hRA
        rcases hAB R' hR2.1 hR2.2 with h | h
        · exact h
        · exact absurd (hBc R' h R hR1.1 hR1.2 hle) (Set.disjoint_left.1 hdis hRA)
      · intro hR'A
        exact hAc R' hR'A R hR1.1 hR1.2 hle
    by_contra hne
    rw [not_or] at hne
    obtain ⟨Ra, hRaA, hRa⟩ := Set.nonempty_iff_ne_empty.2 hne.1
    obtain ⟨Rb, hRbB, hRb⟩ := Set.nonempty_iff_ne_empty.2 hne.2
    have key := hCconn i (fun R => R ∈ A) hinv Ra ((hmem Ra).1 hRa) Rb ((hmem Rb).1 hRb) hRaA
    exact Set.disjoint_left.1 hdis key hRbB

end ComponentAdjacency

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
