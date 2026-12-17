import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.InvariantGeneratingChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
open scoped Pointwise
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K'] {j : ℕ}

theorem ne_zero_of_transcendental {μ : K'} (htr : Transcendental K μ) : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)

theorem le_normalizedBlowupChart (C : Subalgebra k K') (T : Set K') (s : K') : C ≤ normalizedBlowupChart C T s :=
  fun x hx => by unfold normalizedBlowupChart; exact le_normalization _ (Algebra.subset_adjoin (Or.inl hx))

theorem isCoherentIdeal_cubeIdeal (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ) {μ : K'}
    (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) {G' : TorusGrading k K' (j + 1)}
    (hG' : G'.pc = extendedGradingPiece F.G μ) :
    IsCoherentIdeal (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ) ∧ G'.IsHomogeneousIdeal (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ) ∧
      G'.IsCoveredByHomogeneousCharts (productAffineLine F.X μ) := by
  refine ⟨hI.loc fun R' hR' => ?_, hI.inv_loc fun R' hR' => ?_, fun R' hR' => ?_⟩
  · obtain ⟨A, S, hp, -, hR'A⟩ := exists_isInvariantGeneratingChart_of_mem_productAffineLine hB hV F hR'
    exact ⟨adjoinElement A μ, _, isNormalAffineChart_adjoinElement hp.1 htr hadj, hR'A,
      (isGeneratedOn_cubeIdeal hB hV hp c₀ μ (mapToExtensionField_le_adjoinElement A μ) (mem_adjoinElement_self A μ)).1, μ, Or.inl rfl, ne_zero_of_transcendental htr⟩
  · obtain ⟨A, S, hp, -, hR'A⟩ := exists_isInvariantGeneratingChart_of_mem_productAffineLine hB hV F hR'
    exact ⟨adjoinElement A μ, _, isNormalAffineChart_adjoinElement hp.1 htr hadj, isHomogeneous_adjoinElement hG hG' hp.2.1 hp.1.1, hR'A,
      (isGeneratedOn_cubeIdeal hB hV hp c₀ μ (mapToExtensionField_le_adjoinElement A μ) (mem_adjoinElement_self A μ)).1, isHomogeneous_of_mem_generatorsMuAndPow hG' hp c₀⟩
  · obtain ⟨A, S, hp, -, hR'A⟩ := exists_isInvariantGeneratingChart_of_mem_productAffineLine hB hV F hR'
    exact ⟨adjoinElement A μ, isNormalAffineChart_adjoinElement hp.1 htr hadj, isHomogeneous_adjoinElement hG hG' hp.2.1 hp.1.1, hR'A,
      fun R'' h => ⟨A, hp.1, hp.2.2.1, h⟩⟩

theorem exists_mem_spec_normalizedBlowupChart_of_mem_normalizedBlowup (hB : ChartAxioms k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ) {μ : K'}
    (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) {R'' : Subalgebra k K'}
    (hR'' : R'' ∈ normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ)) :
    ∃ A S s, IsInvariantGeneratingChart F A S ∧ S.Finite ∧ s ∈ generatorsMuAndPow S c₀ μ ∧ s ≠ 0 ∧
      R'' ∈ spec (normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow S c₀ μ) s) := by
  have hW := isNormalVariety_productAffineLine hB hV F.var htr hadj
  have h2 := hR''
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := h2
  obtain ⟨A, S, hp, hSf, hR'A⟩ := exists_isInvariantGeneratingChart_of_mem_productAffineLine hB hV F hR'
  have hle : adjoinElement A μ ≤ R'' := (le_of_mem_spec hR'A).trans hd.1
  obtain ⟨s, hs, hs0, h⟩ := (hN.charts hW (fun R₁ h₁ => ⟨A, hp.1, hp.2.2.1, h₁⟩)
    (isGeneratedOn_cubeIdeal hB hV hp c₀ μ (mapToExtensionField_le_adjoinElement A μ) (mem_adjoinElement_self A μ)).1).1 ⟨hR'', hle⟩
  exact ⟨A, S, s, hp, hSf, hs, hs0, h⟩

theorem isNormalAffineChart_and_isHomogeneous_normalizedBlowupChart (hG : GradingProperties k) (hN : NormalizedBlowupProperties k) {F : EquivariantBoundaryVariety k K j} {G' : TorusGrading k K' (j + 1)} {μ : K'}
    (hG' : G'.pc = extendedGradingPiece F.G μ) {A : Subalgebra k K} {S : Set K} (hp : IsInvariantGeneratingChart F A S) (hSf : S.Finite) (c₀ : ℕ)
    (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) {s : K'} (hs : s ∈ generatorsMuAndPow S c₀ μ) :
    IsNormalAffineChart (normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow S c₀ μ) s) ∧ G'.IsHomogeneous (normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow S c₀ μ) s) := by
  obtain ⟨h1, h2⟩ := hN.blc_chart (s := s) (isNormalAffineChart_adjoinElement hp.1 htr hadj) (generatorsMuAndPow_finite hSf c₀ μ)
  exact ⟨h1, h2 G' (isHomogeneous_adjoinElement hG hG' hp.2.1 hp.1.1) (isHomogeneous_of_mem_generatorsMuAndPow hG' hp c₀) (isHomogeneous_of_mem_generatorsMuAndPow hG' hp c₀ s hs)⟩

theorem isNormalVariety_cube_and_isOpenSubspace (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ)
    {μ : K'} (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) {G' : TorusGrading k K' (j + 1)}
    (hG' : G'.pc = extendedGradingPiece F.G μ) :
    IsNormalVariety (normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ)) ∧
      IsOpenSubspace (cube F.X F.π c₀ μ) (normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ)) ∧
      G'.IsCoveredByHomogeneousCharts (cube F.X F.π c₀ μ) := by
  have hW := isNormalVariety_productAffineLine hB hV F.var htr hadj
  obtain ⟨hJ, hJi, hWi⟩ := isCoherentIdeal_cubeIdeal hB hG hV hI F c₀ htr hadj hG'
  obtain ⟨hNv, -, -, hNi⟩ := hN.var hW hJ
  have hNi' := hNi G' hWi hJi
  have hopen : IsOpenSubspace (normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ)) (normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ)) :=
    ⟨subset_rfl, fun R hR => hV.pt hNv hR⟩
  let I₁ : IdealSheaf k K' := pullToExtension F.X (idealPow F.π c₀)
  let I₂ : IdealSheaf k K' := fun R' => spanIn R' {μ}
  have key : ∀ R'' ∈ normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ), ∃ A S s, IsInvariantGeneratingChart F A S ∧
      IsNormalAffineChart (normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow S c₀ μ) s) ∧ G'.IsHomogeneous (normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow S c₀ μ) s) ∧
      R'' ∈ spec (normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow S c₀ μ) s) ∧
      IsGeneratedOn (normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow S c₀ μ) s) I₁ (algebraMap K K' '' (S ^ c₀)) ∧
      IsGeneratedOn (normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow S c₀ μ) s) I₂ {μ} := by
    intro R'' hR''
    obtain ⟨A, S, s, hp, hSf, hs, -, hR⟩ := exists_mem_spec_normalizedBlowupChart_of_mem_normalizedBlowup hB hV hN F c₀ htr hadj hR''
    obtain ⟨hc, hi⟩ := isNormalAffineChart_and_isHomogeneous_normalizedBlowupChart hG hN hG' hp hSf c₀ htr hadj hs
    have hle : adjoinElement A μ ≤ normalizedBlowupChart (adjoinElement A μ) (generatorsMuAndPow S c₀ μ) s := le_normalizedBlowupChart _ _ _
    refine ⟨A, S, s, hp, hc, hi, hR,
      (isGeneratedOn_cubeIdeal hB hV hp c₀ μ ((mapToExtensionField_le_adjoinElement A μ).trans hle) (hle (mem_adjoinElement_self A μ))).2, ?_⟩
    exact ⟨Set.singleton_subset_iff.2 (hle (mem_adjoinElement_self A μ)), fun _ _ => rfl⟩
  have h1 : IsCoherentIdeal (normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ)) I₁ := hI.loc fun R'' hR'' => by
    obtain ⟨A, S, s, hp, hc, -, hR, hg1, -⟩ := key R'' hR''
    obtain ⟨s₀, hs₀, hs₀0⟩ := exists_ne_zero_of_isInvariantGeneratingChart hB hp
    exact ⟨_, _, hc, hR, hg1, algebraMap K K' (s₀ ^ c₀), ⟨s₀ ^ c₀, Set.pow_mem_pow hs₀, rfl⟩,
      (_root_.map_ne_zero _).2 (pow_ne_zero _ hs₀0)⟩
  have h2 : IsCoherentIdeal (normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ)) I₂ := hI.loc fun R'' hR'' => by
    obtain ⟨A, S, s, hp, hc, -, hR, -, hg2⟩ := key R'' hR''
    exact ⟨_, _, hc, hR, hg2, μ, rfl, ne_zero_of_transcendental htr⟩
  have h1i : G'.IsHomogeneousIdeal (normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ)) I₁ := hI.inv_loc fun R'' hR'' => by
    obtain ⟨A, S, s, hp, hc, hi, hR, hg1, -⟩ := key R'' hR''
    exact ⟨_, _, hc, hi, hR, hg1, isHomogeneous_of_mem_image_pow hG' hp c₀⟩
  have h2i : G'.IsHomogeneousIdeal (normalizedBlowup (productAffineLine F.X μ) (cubeIdeal F.X F.π c₀ μ)) I₂ := hI.inv_loc fun R'' hR'' => by
    obtain ⟨A, S, s, hp, hc, hi, hR, -, hg2⟩ := key R'' hR''
    exact ⟨_, _, hc, hi, hR, hg2, fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact ⟨_, mem_piece_snoc_zero_one hG'⟩⟩
  obtain ⟨ho, hoi⟩ := hI.le_open hopen h1 h2
  exact ⟨hNv, ho, hoi G' hNi' h1i h2i⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
