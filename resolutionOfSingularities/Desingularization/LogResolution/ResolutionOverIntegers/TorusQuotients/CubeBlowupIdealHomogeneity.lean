import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PolynomialChartAdjoin
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem isHomogeneous_polynomialChart (hG : GradingProperties k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (A : Subalgebra k K) :
    X'.F.G.IsHomogeneous (polynomialChart A X'.v) := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  refine isHomogeneous_adjoin hG _ ?_
  rintro f (⟨a, -, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨0, X'.deg0 a⟩
  · exact ⟨_, X'.degv i⟩

theorem isHomogeneous_adjoin_range_snoc (hG : GradingProperties k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (A : Subalgebra k K) {μ : K''}
    {G'' : TorusGrading k K'' (l + 1)}
    (hdeg : ∀ m f, f ∈ X'.F.G.pc m → algebraMap K' K'' f ∈ G''.pc (Fin.snoc m 0))
    (hμ : μ ∈ G''.pc (Fin.snoc 0 1)) :
    G''.IsHomogeneous (Algebra.adjoin k (((mapToExtensionField (K' := K'') A : Subalgebra k K'') : Set K'') ∪
      Set.range (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ : Fin (l + 1) → K''))) := by
  have : FaithfulSMul k K'' := CubeExtension.faithfulSMul_extensionField (K := K)
  refine isHomogeneous_adjoin hG _ ?_
  rintro f (⟨a, -, rfl⟩ | ⟨i, rfl⟩)
  · refine ⟨Fin.snoc 0 0, ?_⟩
    have h := hdeg 0 _ (X'.deg0 a)
    rw [← IsScalarTower.algebraMap_apply K K' K''] at h
    exact h
  · cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨_, hμ⟩
    | cast i => rw [Fin.snoc_castSucc]; exact ⟨_, hdeg _ _ (X'.degv i)⟩

theorem isCoherentIdeal_and_isHomogeneousIdeal_cubeBlowupIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hI : IdealSheafProperties k) (hTV : ProdAffineSpaceIsNormalVariety k)
    (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K') (μ : K'') (G'' : TorusGrading k K'' (l + 1)) (M : IdealSheaf k K)
    (I₀ : IdealSheaf k K') (htr : Transcendental K' μ) (hadj : IntermediateField.adjoin K' {μ} = ⊤)
    (hdeg : ∀ m f, f ∈ X'.F.G.pc m → algebraMap K' K'' f ∈ G''.pc (Fin.snoc m 0))
    (hμ : μ ∈ G''.pc (Fin.snoc 0 1)) (hI₀ : IsCoherentIdeal (prodAffineSpace F₀.X X'.v) I₀)
    (hI₀i : X'.F.G.IsHomogeneousIdeal (prodAffineSpace F₀.X X'.v) I₀) (hM : IsCoherentIdeal F₀.X M) :
    IsCoherentIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ))
        (cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ) ∧
      G''.IsHomogeneousIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ))
        (cubeBlowupIdeal (prodAffineSpace F₀.X X'.v) I₀ F₀.X M μ) := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  have : FaithfulSMul k K'' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨hYv, hch⟩ := hTV K K' F₀.X l X'.v F₀.var X'.indep X'.gen
  have hμ0 : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have key : ∀ R ∈ prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ : Fin (l + 1) → K''),
      ∃ C : Subalgebra k K'', IsNormalAffineChart C ∧ G''.IsHomogeneous C ∧ R ∈ spec C ∧
        (∃ S, IsGeneratedOn C (pullToExtension (prodAffineSpace F₀.X X'.v) I₀) S ∧ (∃ f ∈ S, f ≠ 0) ∧ ∀ f ∈ S, IsHomogeneous G'' f) ∧
        (∃ S, IsGeneratedOn C (cubeIdeal F₀.X M 1 μ) S ∧ (∃ f ∈ S, f ≠ 0) ∧ ∀ f ∈ S, IsHomogeneous G'' f) := by
    rintro R ⟨A, hA, hAX, hR⟩
    have hCe := adjoin_union_range_snoc_eq_adjoinElement (K' := K') (K'' := K'') A X'.v μ
    refine ⟨_, ?_, isHomogeneous_adjoin_range_snoc hG X' A hdeg hμ, hR, ?_, ?_⟩
    · rw [hCe]; exact CubeVariety.isNormalAffineChart_adjoinElement (hch A hA hAX) htr hadj
    · have hspecY : spec (polynomialChart A X'.v) ⊆ prodAffineSpace F₀.X X'.v := fun R' hR' => ⟨A, hA, hAX, hR'⟩
      obtain ⟨S, -, hgen, hhom, hne, hSne⟩ := hI.inv_fin hI₀ hI₀i (hch A hA hAX) (isHomogeneous_polynomialChart hG X' A) hspecY
      refine ⟨algebraMap K' K'' '' S, ⟨?_, fun R' hR' => ?_⟩, ?_, ?_⟩
      · rintro _ ⟨s, hs, rfl⟩; rw [hCe]; exact CubeVariety.mapToExtensionField_le_adjoinElement _ μ (CubeVariety.algebraMap_mem_mapToExtensionField (hgen.1 hs))
      · rw [hCe] at hR'
        have hloc := (hB.spec_iff.1 hR').1
        have hle : polynomialChart A X'.v ≤ comapBase R' :=
          ToricExtensionNormalizedBlowup.mapToExtensionField_le_iff.1 ((CubeVariety.mapToExtensionField_le_adjoinElement _ μ).trans (CubeExtension.le_of_mem_spec hR'))
        exact CubeVariety.pullToExtension_eq_spanIn_image hB hV hYv hspecY hgen.2 hloc hle
      · obtain ⟨f, hf⟩ := hSne; exact ⟨_, ⟨f, hf, rfl⟩, (_root_.map_ne_zero _).2 (hne f hf)⟩
      · rintro _ ⟨s, hs, rfl⟩; obtain ⟨m, hm⟩ := hhom s hs; exact ⟨_, hdeg m s hm⟩
    · obtain ⟨S, -, hSA, -, hS⟩ := (hI.ops hM hM).2.2.1 1 A hA hAX
      refine ⟨{μ} ∪ algebraMap K K'' '' S, ⟨?_, fun R' hR' => ?_⟩, ⟨μ, Or.inl rfl, hμ0⟩, ?_⟩
      · rintro _ (h | ⟨s, hs, rfl⟩)
        · rw [Set.mem_singleton_iff.1 h]; exact Algebra.subset_adjoin (Or.inr ⟨Fin.last l, Fin.snoc_last _ _⟩)
        · exact Algebra.subset_adjoin (Or.inl ⟨s, hSA hs, rfl⟩)
      · have hloc := (hB.spec_iff.1 hR').1
        have hle : A ≤ comapBase R' := fun a ha =>
          CubeExtension.le_of_mem_spec hR' (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
        unfold cubeIdeal
        rw [CubeVariety.pullToExtension_eq_spanIn_image hB hV F₀.var hAX hS hloc hle, spanIn_union_spanIn]
      · rintro _ (h | ⟨s, hs, rfl⟩)
        · rw [Set.mem_singleton_iff.1 h]; exact ⟨_, hμ⟩
        · refine ⟨Fin.snoc 0 0, ?_⟩
          rw [IsScalarTower.algebraMap_apply K K' K'']
          exact hdeg 0 _ (X'.deg0 s)
  have h1 : IsCoherentIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ : Fin (l + 1) → K''))
      (pullToExtension (prodAffineSpace F₀.X X'.v) I₀) := hI.loc fun R hR => by
    obtain ⟨C, hC, -, hRC, ⟨S, hS, hne, -⟩, -⟩ := key R hR
    exact ⟨C, S, hC, hRC, hS, hne⟩
  have h2 : IsCoherentIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ : Fin (l + 1) → K''))
      (cubeIdeal F₀.X M 1 μ) := hI.loc fun R hR => by
    obtain ⟨C, hC, -, hRC, -, ⟨S, hS, hne, -⟩⟩ := key R hR
    exact ⟨C, S, hC, hRC, hS, hne⟩
  have h1i : G''.IsHomogeneousIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ : Fin (l + 1) → K''))
      (pullToExtension (prodAffineSpace F₀.X X'.v) I₀) := hI.inv_loc fun R hR => by
    obtain ⟨C, hC, hCi, hRC, ⟨S, hS, -, hh⟩, -⟩ := key R hR
    exact ⟨C, S, hC, hCi, hRC, hS, hh⟩
  have h2i : G''.IsHomogeneousIdeal (prodAffineSpace F₀.X (Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ : Fin (l + 1) → K''))
      (cubeIdeal F₀.X M 1 μ) := hI.inv_loc fun R hR => by
    obtain ⟨C, hC, hCi, hRC, -, ⟨S, hS, -, hh⟩⟩ := key R hR
    exact ⟨C, S, hC, hCi, hRC, hS, hh⟩
  exact ⟨(hI.ops h1 h2).1, (hI.ops_inv h1 h1i h2i).1⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
