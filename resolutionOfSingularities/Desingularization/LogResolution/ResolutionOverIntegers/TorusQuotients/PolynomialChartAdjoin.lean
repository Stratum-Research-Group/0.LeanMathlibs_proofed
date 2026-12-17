import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SpanPowerNormalization
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem isHomogeneous_bot {j : ℕ} (G : TorusGrading k L j) : G.IsHomogeneous ⊥ := by
  intro x hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
  have h0 : algebraMap k L c ∈ G.pc 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (G.pc 0).smul_mem c G.one
  exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨h0, hx⟩)

theorem isHomogeneous_adjoin (hG : GradingProperties k) [FaithfulSMul k L] {j : ℕ} (G : TorusGrading k L j) {S : Set L}
    (hS : ∀ f ∈ S, IsHomogeneous G f) : G.IsHomogeneous (Algebra.adjoin k S) := by
  have h := hG.adjoin (A := ⊥) (isHomogeneous_bot G) hS
  have e : Algebra.adjoin k (((⊥ : Subalgebra k L) : Set L) ∪ S) = Algebra.adjoin k S := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · exact (bot_le (a := Algebra.adjoin k S)) hx
      · exact Algebra.subset_adjoin hx
    · exact Algebra.adjoin_mono Set.subset_union_right
  rwa [e] at h
end

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

def polynomialChart (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') : Subalgebra k K' :=
  Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v)

theorem adjoin_union_range_snoc_eq_adjoinElement (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') (μ : K'') :
    Algebra.adjoin k (((mapToExtensionField (K' := K'') A : Subalgebra k K'') : Set K'') ∪
      Set.range (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ : Fin (l + 1) → K'')) =
    adjoinElement (K := K') (K' := K'') (polynomialChart A v) μ := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := hx
      have e : (IsScalarTower.toAlgHom k K K'') a = algebraMap K' K'' (algebraMap K K' a) :=
        IsScalarTower.algebraMap_apply K K' K'' a
      have h := CubeVariety.mapToExtensionField_le_adjoinElement _ μ (CubeVariety.algebraMap_mem_mapToExtensionField (K' := K'')
        (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField (K' := K') ha)) : algebraMap K K' a ∈ polynomialChart A v))
      rw [← e] at h
      exact h
    · cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact CubeVariety.mem_adjoinElement_self _ μ
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact CubeVariety.mapToExtensionField_le_adjoinElement _ μ (CubeVariety.algebraMap_mem_mapToExtensionField (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  · rw [ToricExtensionNormalizedBlowup.adjoinElement_le_iff]
    refine ⟨?_, Algebra.subset_adjoin (Or.inr ⟨Fin.last l, Fin.snoc_last _ _⟩)⟩
    rw [polynomialChart, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := hx
      rw [SetLike.mem_coe]
      unfold comapBase
      rw [Subalgebra.mem_comap]
      have e : (IsScalarTower.toAlgHom k K K'') a = algebraMap K' K'' (algebraMap K K' a) :=
        IsScalarTower.algebraMap_apply K K' K'' a
      have h : (IsScalarTower.toAlgHom k K K'') a ∈
          Algebra.adjoin k (((mapToExtensionField (K' := K'') A : Subalgebra k K'') : Set K'') ∪
            Set.range (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ : Fin (l + 1) → K'')) :=
        Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
      rw [e] at h
      exact h
    · exact Algebra.subset_adjoin (Or.inr ⟨Fin.castSucc i, Fin.snoc_castSucc (α := fun _ => K'') _ _ _⟩)

theorem prodAffineSpace_snoc_eq_productAffineLine (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) [FaithfulSMul k K] {X : PointSpace k K} {l : ℕ}
    {v : Fin l → K'} (hY : IsNormalVariety (prodAffineSpace X v)) (hch : ∀ A, IsNormalAffineChart A → spec A ⊆ X → IsNormalAffineChart (polynomialChart A v))
    (μ : K'') : prodAffineSpace X (Fin.snoc (fun i => algebraMap K' K'' (v i)) μ : Fin (l + 1) → K'') =
      productAffineLine (prodAffineSpace X v) μ := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  ext R
  constructor
  · rintro ⟨A, hA, hAX, hR⟩
    rw [adjoin_union_range_snoc_eq_adjoinElement] at hR
    exact ⟨polynomialChart A v, hch A hA hAX, fun R' hR' => ⟨A, hA, hAX, hR'⟩, hR⟩
  · intro hR
    obtain ⟨-, RY, hRY, hd⟩ := CubeVariety.isLocalSubalgebra_and_exists_dominates_of_mem_productAffineLine hB hR
    obtain ⟨A, hA, hAX, hRYA⟩ := hRY
    refine ⟨A, hA, hAX, ?_⟩
    rw [adjoin_union_range_snoc_eq_adjoinElement]
    exact CubeVariety.mem_spec_adjoinElement_of_mem_productAffineLine hB hV hY hR (fun R' hR' => ⟨A, hA, hAX, hR'⟩) hRYA hd
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
