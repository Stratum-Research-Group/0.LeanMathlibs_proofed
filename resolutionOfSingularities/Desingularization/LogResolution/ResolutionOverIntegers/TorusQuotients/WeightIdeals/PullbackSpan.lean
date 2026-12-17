import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartExistence
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.TranscendentalLastCoordinate
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_singleton_eq {D : Subalgebra k K} {a b : K} (h1 : a ∈ spanIn D {b}) (h2 : b ∈ spanIn D {a}) :
    spanIn D {a} = spanIn D {b} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact h1
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact h2

theorem spanIn_eq_of_subset {D : Subalgebra k K} {S T : Set K} (h1 : S ⊆ spanIn D T) (h2 : T ⊆ spanIn D S) :
    spanIn D S = spanIn D T := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]; exact h1
  · rw [Submodule.span_le]; exact h2

theorem spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S :=
  fun _ hx => WeightIdealPullback.mem_spanIn_of_le h hx
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem pullToExtension_eq_spanIn (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} {R₃ : Subalgebra k K}
    (hR₃ : R₃ ∈ X) {R₀ : Subalgebra k K'} (hl : IsLocalSubalgebra (comapBase (K := K) R₀)) (hd : Dominates (comapBase (K := K) R₀) R₃)
    {g : K} (hg : J R₃ = spanIn R₃ {g}) : pullToExtension X J R₀ = spanIn R₀ {algebraMap K K' g} := by
  unfold pullToExtension spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨f, ⟨R₄, hR₄, hd₄, hf⟩, rfl⟩
    have he : R₄ = R₃ := hV.dom_eq hX hR₄ hR₃ hl hd₄ hd
    subst he
    rw [hg, WeightIdealPullback.mem_spanIn_singleton_iff] at hf
    obtain ⟨c, hc, rfl⟩ := hf
    have hcR : algebraMap K K' c ∈ R₀ := hd.1 hc
    rw [map_mul]
    exact Submodule.smul_mem _ (⟨_, hcR⟩ : R₀) (Submodule.subset_span rfl)
  · rw [Submodule.span_le]
    rintro x rfl
    apply Submodule.subset_span
    refine ⟨g, ⟨R₃, hR₃, hd, ?_⟩, rfl⟩
    rw [hg]; exact Submodule.subset_span rfl

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_pullback_eq_spanIn_of_le (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hI : IdealSheafProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {B E : Subalgebra k K}
    {Tg : Set K} (hBX : spec B ⊆ F.X) (hBgen : ∀ R' ∈ spec B, F.π R' = spanIn R' Tg) (hBE : B ≤ E) {f : K}
    (hT1 : Tg ⊆ spanIn E {f}) (hT2 : f ∈ spanIn E Tg) :
    ∀ S : Subalgebra k K, IsLocalSubalgebra S → E ≤ S → ∃ R₂ ∈ F.X, Dominates S R₂ ∧ pullback F.X F.π S = spanIn S {f} := by
  intro S hS hES
  obtain ⟨R₂, ⟨hR₂B, hdom⟩, -⟩ := hB.centre hS (hBE.trans hES)
  refine ⟨R₂, hBX hR₂B, hdom, ?_⟩
  rw [hI.pull_at F.var (hBX hR₂B) hS hdom, hBgen R₂ hR₂B, RatioLevelIdeal.spanIn_spanIn_of_le hdom.1]
  exact spanIn_eq_of_subset (fun t ht => spanIn_subset_of_le hES (hT1 ht))
    (by rw [Set.singleton_subset_iff]; exact spanIn_subset_of_le hES hT2)

end


section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem isLocalSubalgebra_comapBase_of_mem_space {j : ℕ} {F : EquivariantBoundaryVariety k K' j} {R : Subalgebra k K'} (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hR : R ∈ F.X) :
    IsLocalSubalgebra (comapBase (K := K) R) := by
  obtain ⟨A, -, hRA, -⟩ := ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset F.var hR
  exact CubeExtension.isLocalSubalgebra_comapBase (hB.spec_iff.mp hRA).1

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.TranscendentalLastCoordinate
