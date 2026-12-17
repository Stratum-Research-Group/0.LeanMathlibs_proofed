import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousAdjoinElement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
open scoped Pointwise
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] {j : ℕ}

def IsInvariantGeneratingChart (F : EquivariantBoundaryVariety k K j) (A : Subalgebra k K) (S : Set K) : Prop :=
  IsNormalAffineChart A ∧ F.G.IsHomogeneous A ∧ spec A ⊆ F.X ∧ S ⊆ A ∧ (∀ f ∈ S, f ∈ F.G.pc 0) ∧ ∀ R ∈ spec A, F.π R = spanIn R S

def generatorsMuAndPow (S : Set K) (c₀ : ℕ) (μ : K') : Set K' := {μ} ∪ algebraMap K K' '' (S ^ c₀)

theorem exists_finite_isInvariantGeneratingChart_subset (hB : ChartAxioms k) {F : EquivariantBoundaryVariety k K j} {A : Subalgebra k K} {S : Set K} (h : IsInvariantGeneratingChart F A S) :
    ∃ T ⊆ S, T.Finite ∧ IsInvariantGeneratingChart F A T ∧ spanIn A T = spanIn A S := by
  obtain ⟨hA, hAi, hAX, hSA, hS0, hπ⟩ := h
  obtain ⟨T, hTS, hTf, hTe⟩ := hB.fin_span (hB.chart hA).1 hSA
  refine ⟨T, hTS, hTf, ⟨hA, hAi, hAX, hTS.trans hSA, fun f hf => hS0 f (hTS hf), fun R hR => ?_⟩, hTe⟩
  rw [hπ R hR, ← spanIn_spanIn_of_le (le_of_mem_spec hR) S, ← hTe, spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem exists_ne_zero_of_isInvariantGeneratingChart (hB : ChartAxioms k) {F : EquivariantBoundaryVariety k K j} {A : Subalgebra k K} {S : Set K} (h : IsInvariantGeneratingChart F A S) :
    ∃ s ∈ S, s ≠ 0 := by
  obtain ⟨hA, -, hAX, -, -, hπ⟩ := h
  obtain ⟨S₀, -, -, ⟨f, hf, hf0⟩, hS₀⟩ := F.idl A hA hAX
  have htop : (⊤ : Subalgebra k K) ∈ spec A := hB.top hA.2.1
  have hmem : f ∈ spanIn (⊤ : Subalgebra k K) S := by
    rw [← hπ ⊤ htop, hS₀ ⊤ htop]
    exact Submodule.subset_span hf
  exact exists_ne_zero_of_mem_spanIn hmem hf0

theorem exists_isInvariantGeneratingChart_mem_spec (hB : ChartAxioms k) (F : EquivariantBoundaryVariety k K j) {R : Subalgebra k K} (hR : R ∈ F.X) :
    ∃ A S, IsInvariantGeneratingChart F A S ∧ S.Finite ∧ R ∈ spec A := by
  obtain ⟨A, hA, hAi, hRA, hAX, S, hSA, hS0, hSg⟩ := F.πdeg0 R hR
  obtain ⟨T, -, hTf, hT, -⟩ := exists_finite_isInvariantGeneratingChart_subset hB ⟨hA, hAi, hAX, hSA, hS0, hSg⟩
  exact ⟨A, T, hT, hTf, hRA⟩

theorem finite_pow {S : Set K} (hS : S.Finite) (n : ℕ) : (S ^ n).Finite := by
  have : Finite S := hS.to_subtype
  refine (Set.finite_range (fun f : Fin n → S => ∏ i, (f i : K))).subset ?_
  intro x hx
  obtain ⟨s, hs, rfl⟩ := mem_pow_iff_exists_prod.1 hx
  exact ⟨fun i => ⟨s i, hs i⟩, rfl⟩

theorem generatorsMuAndPow_finite {S : Set K} (hS : S.Finite) (c₀ : ℕ) (μ : K') : (generatorsMuAndPow S c₀ μ).Finite :=
  (Set.finite_singleton μ).union ((finite_pow hS c₀).image _)

theorem cubeIdeal_eq_spanIn_and_pullToExtension_eq (hB : ChartAxioms k) (hV : VarietyProperties k) {F : EquivariantBoundaryVariety k K j} {A : Subalgebra k K} {S : Set K} (h : IsInvariantGeneratingChart F A S)
    (c₀ : ℕ) (μ : K') {R' : Subalgebra k K'} (hloc : IsLocalSubalgebra R') (hA : A ≤ comapBase R') :
    cubeIdeal F.X F.π c₀ μ R' = spanIn R' (generatorsMuAndPow S c₀ μ) ∧
      pullToExtension F.X (idealPow F.π c₀) R' = spanIn R' (algebraMap K K' '' (S ^ c₀)) := by
  have hpu : pullToExtension F.X (idealPow F.π c₀) R' = spanIn R' (algebraMap K K' '' (S ^ c₀)) :=
    pullToExtension_eq_spanIn_image hB hV F.var h.2.2.1 (fun R hR => idealPow_eq_spanIn_pow (h.2.2.2.2.2 R hR) c₀) hloc hA
  refine ⟨?_, hpu⟩
  unfold cubeIdeal generatorsMuAndPow
  rw [hpu]
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq]

variable [FaithfulSMul k K']

theorem isGeneratedOn_cubeIdeal (hB : ChartAxioms k) (hV : VarietyProperties k) {F : EquivariantBoundaryVariety k K j} {A : Subalgebra k K} {S : Set K}
    (h : IsInvariantGeneratingChart F A S) (c₀ : ℕ) (μ : K') {C : Subalgebra k K'} (hC : mapToExtensionField A ≤ C) (hμ : μ ∈ C) :
    IsGeneratedOn C (cubeIdeal F.X F.π c₀ μ) (generatorsMuAndPow S c₀ μ) ∧
      IsGeneratedOn C (pullToExtension F.X (idealPow F.π c₀)) (algebraMap K K' '' (S ^ c₀)) := by
  have hle : ∀ R' ∈ spec C, A ≤ comapBase R' := fun R' hR' a ha => le_of_mem_spec hR' (hC (algebraMap_mem_mapToExtensionField ha))
  have hsub : algebraMap K K' '' (S ^ c₀) ⊆ C := by
    rintro _ ⟨t, ht, rfl⟩
    exact hC (algebraMap_mem_mapToExtensionField (pow_subset_of_subset h.2.2.2.1 c₀ ht))
  refine ⟨⟨?_, fun R' hR' => (cubeIdeal_eq_spanIn_and_pullToExtension_eq hB hV h c₀ μ (hB.spec_iff.1 hR').1 (hle R' hR')).1⟩,
    ⟨hsub, fun R' hR' => (cubeIdeal_eq_spanIn_and_pullToExtension_eq hB hV h c₀ μ (hB.spec_iff.1 hR').1 (hle R' hR')).2⟩⟩
  rintro _ (hx | hx)
  · rw [Set.mem_singleton_iff.1 hx]
    exact hμ
  · exact hsub hx

theorem isHomogeneous_of_mem_generatorsMuAndPow {F : EquivariantBoundaryVariety k K j} {G' : TorusGrading k K' (j + 1)} {μ : K'} (hG' : G'.pc = extendedGradingPiece F.G μ)
    {A : Subalgebra k K} {S : Set K} (h : IsInvariantGeneratingChart F A S) (c₀ : ℕ) : ∀ f ∈ generatorsMuAndPow S c₀ μ, IsHomogeneous G' f := by
  rintro _ (hx | ⟨t, ht, rfl⟩)
  · rw [Set.mem_singleton_iff.1 hx]
    exact ⟨_, mem_piece_snoc_zero_one hG'⟩
  · exact ⟨_, algebraMap_mem_piece_snoc_zero hG' (forall_mem_pow_mem_piece_zero F.G h.2.2.2.2.1 c₀ t ht)⟩

theorem isHomogeneous_of_mem_image_pow {F : EquivariantBoundaryVariety k K j} {G' : TorusGrading k K' (j + 1)} {μ : K'} (hG' : G'.pc = extendedGradingPiece F.G μ)
    {A : Subalgebra k K} {S : Set K} (h : IsInvariantGeneratingChart F A S) (c₀ : ℕ) : ∀ f ∈ algebraMap K K' '' (S ^ c₀), IsHomogeneous G' f := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, algebraMap_mem_piece_snoc_zero hG' (forall_mem_pow_mem_piece_zero F.G h.2.2.2.2.1 c₀ t ht)⟩

theorem exists_isInvariantGeneratingChart_of_mem_productAffineLine (hB : ChartAxioms k) (hV : VarietyProperties k) (F : EquivariantBoundaryVariety k K j) {μ : K'} {R' : Subalgebra k K'}
    (hR' : R' ∈ productAffineLine F.X μ) : ∃ A S, IsInvariantGeneratingChart F A S ∧ S.Finite ∧ R' ∈ spec (adjoinElement A μ) := by
  obtain ⟨-, R, hR, hd⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_productAffineLine hB hR'
  obtain ⟨A, S, hp, hSf, hRA⟩ := exists_isInvariantGeneratingChart_mem_spec hB F hR
  exact ⟨A, S, hp, hSf, mem_spec_adjoinElement_of_mem_productAffineLine hB hV F.var hR' hp.2.2.1 hRA hd⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
