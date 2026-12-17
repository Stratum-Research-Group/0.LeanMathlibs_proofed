import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousProducts
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
  [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem pullToExtension_prodAffineSpace_eq_spanIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) [FaithfulSMul k K] {X : PointSpace k K} (hX : IsNormalVariety X)
    {l : ℕ} {v : Fin l → K'} {J : IdealSheaf k K'} {Cl : Subalgebra k K'} (hCl : spec Cl ⊆ prodAffineSpace X v) {S : Set K'}
    (hS : ∀ R ∈ spec Cl, J R = spanIn R S) {R' : Subalgebra k K''} (hloc : IsLocalSubalgebra R')
    (hle : mapToExtensionField (K' := K'') Cl ≤ R') : pullToExtension (prodAffineSpace X v) J R' = spanIn R' (algebraMap K' K'' '' S) := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K)
  have : FaithfulSMul k K'' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K')
  have hA := le_comapBase_of_mapToExtensionField_le hle
  have hdl := CubeExtension.isLocalSubalgebra_comapBase (K := K') hloc
  obtain ⟨R₀, ⟨hR₀A, hd₀⟩, _⟩ := hB.centre hdl hA
  have hup : ∀ a ∈ R₀, algebraMap K' K'' a ∈ R' := fun a ha => hd₀.1 ha
  apply Set.Subset.antisymm
  · show ((Submodule.span R' _ : Submodule R' K'') : Set K'') ⊆ ((Submodule.span R' _ : Submodule R' K'') : Set K'')
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
    have hRe : R = R₀ := eq_of_dominates_of_mem_prodAffineSpace hB hV hX hR (hCl hR₀A) hdl hd hd₀
    subst hRe
    rw [hS R hR₀A] at hf
    exact CubeExtension.algebraMap_mem_spanIn_image hup hf
  · show ((Submodule.span R' _ : Submodule R' K'') : Set K'') ⊆ ((Submodule.span R' _ : Submodule R' K'') : Set K'')
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    apply Submodule.subset_span
    refine ⟨s, ⟨R₀, hCl hR₀A, hd₀, ?_⟩, rfl⟩
    rw [hS R₀ hR₀A]
    exact Submodule.subset_span hs

theorem algebraMap_mem_polynomialChart_snoc (P : Subalgebra k K) {l : ℕ} (v : Fin l → K') (T : K'') {c : K'} (hc : c ∈ polynomialChart P v) :
    algebraMap K' K'' c ∈ polynomialChart P (Fin.snoc (fun i => algebraMap K' K'' (v i)) T : Fin (l + 1) → K'') := by
  have hle : polynomialChart P v ≤ comapBase (K := K') (polynomialChart P (Fin.snoc (fun i => algebraMap K' K'' (v i)) T :
      Fin (l + 1) → K'')) := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      refine (RadiusTorsor.mem_comapBase (K := K')).2 ?_
      show algebraMap K' K'' (algebraMap K K' p) ∈ polynomialChart P (Fin.snoc (fun i => algebraMap K' K'' (v i)) T :
        Fin (l + 1) → K'')
      rw [← IsScalarTower.algebraMap_apply]
      exact Algebra.subset_adjoin (Or.inl ⟨p, hp, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨i.castSucc, by simp⟩)
  exact hle hc

theorem radiusTorsorBlowupIdeal_eq_spanIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) [FaithfulSMul k K] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ}
    (v : Fin l → K') (T : K'') (e : ℕ) (b : Fin l → ℤ) (M : IdealSheaf k K) (I₀ : IdealSheaf k K') {P : Subalgebra k K}
    (hPc : IsNormalAffineChart P) (hPX : spec P ⊆ F₀.X) {S₀ : Set K'} (hS₀ : ∀ R ∈ spec (polynomialChart P v), I₀ R = spanIn R S₀) {SM : Set K}
    (hMEqSpanSM : ∀ R ∈ spec P, M R = spanIn R SM) {R : Subalgebra k K''}
    (hR : R ∈ spec (polynomialChart P (Fin.snoc (fun i => algebraMap K' K'' (v i)) T : Fin (l + 1) → K''))) :
    radiusTorsorBlowupIdeal (prodAffineSpace F₀.X v) I₀ F₀.X M (fun i => algebraMap K' K'' (v i)) T e b R =
      spanIn R {f | ∃ a ∈ algebraMap K' K'' '' S₀, ∃ c ∈ ({T ^ e * ∏ i, algebraMap K' K'' (v i) ^ (-b i).toNat} ∪
        (fun f => f * ∏ i, algebraMap K' K'' (v i) ^ (b i).toNat) '' (algebraMap K K'' '' SM)), f = a * c} := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K)
  have : FaithfulSMul k K'' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K')
  have hloc : IsLocalSubalgebra R := (hB.spec_iff.1 hR).1
  have hCR := NormalizedBlowupProperties.le_of_mem_spec hR
  have hClY : spec (polynomialChart P v) ⊆ prodAffineSpace F₀.X v := fun R' hR' => ⟨P, hPc, hPX, hR'⟩
  have hle0 : mapToExtensionField (K' := K'') P ≤ R := fun y hy => hCR (Algebra.subset_adjoin (Or.inl hy))
  have hle1 : mapToExtensionField (K' := K'') (polynomialChart P v) ≤ R := by
    rintro _ ⟨c, hc, rfl⟩; exact hCR (algebraMap_mem_polynomialChart_snoc P v T hc)
  have h1 := pullToExtension_prodAffineSpace_eq_spanIn hB hV F₀.var hClY hS₀ hloc hle1
  have h2 : radiusTorsorIdeal F₀.X M (fun i => algebraMap K' K'' (v i)) T e b R = spanIn R
      ({T ^ e * ∏ i, algebraMap K' K'' (v i) ^ (-b i).toNat} ∪
        (fun f => f * ∏ i, algebraMap K' K'' (v i) ^ (b i).toNat) '' (algebraMap K K'' '' SM)) := by
    show spanIn R (_ ∪ (fun f => f * _) '' pullToExtension F₀.X M R) = _
    rw [ExtensionFieldIdeal.pullToExtension_eq_spanIn_image hB hV F₀.var hPX hMEqSpanSM hloc hle0]
    exact spanIn_union_image_mul_spanIn _ _ _
  show spanIn R {f | ∃ a ∈ pullToExtension (prodAffineSpace F₀.X v) I₀ R,
    ∃ c ∈ radiusTorsorIdeal F₀.X M (fun i => algebraMap K' K'' (v i)) T e b R, f = a * c} = _
  rw [h1, h2]
  exact spanIn_mul_spanIn_eq_spanIn_mul _ _
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
