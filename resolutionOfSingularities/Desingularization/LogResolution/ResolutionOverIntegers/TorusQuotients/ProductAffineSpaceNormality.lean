import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PolynomialChartEquiv
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem exists_isUnitIn_mul_mem_polynomialChart (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {A₁ A₂ R : Subalgebra k K} (hA₁R : A₁ ≤ R) (hR : R ∈ spec A₂) {l : ℕ}
    (v : Fin l → K') {y : K'} (hy : y ∈ polynomialChart A₁ v) :
    ∃ d ∈ A₂, IsUnitIn R d ∧ algebraMap K K' d * y ∈ polynomialChart A₂ v := by
  have hloc := (hB.spec_iff.1 hR).2
  have hup : ∀ a ∈ A₂, algebraMap K K' a ∈ polynomialChart A₂ v := fun a ha =>
    Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField ha))
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨p, hp, q, hq, hqu, hpq⟩ := hloc.2 a (hA₁R ha)
      refine ⟨q, hq, hqu, ?_⟩
      have : q * a = p := by rw [hpq]; have := hqu.2.1; field_simp
      show algebraMap K K' q * algebraMap K K' a ∈ polynomialChart A₂ v
      rw [← map_mul, this]; exact hup p hp
    · exact ⟨1, A₂.one_mem, CubeVariety.isUnitIn_one R, by
        rw [map_one, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  | algebraMap r =>
    exact ⟨1, A₂.one_mem, CubeVariety.isUnitIn_one R, by rw [map_one, one_mul]; exact (polynomialChart A₂ v).algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hu₁, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hu₂, h₂⟩ := hy
    refine ⟨d₁ * d₂, A₂.mul_mem hd₁ hd₂, CubeVariety.isUnitIn_mul hu₁ hu₂, ?_⟩
    have : algebraMap K K' (d₁ * d₂) * (x + y) = algebraMap K K' d₂ * (algebraMap K K' d₁ * x) +
        algebraMap K K' d₁ * (algebraMap K K' d₂ * y) := by rw [map_mul]; ring
    rw [this]
    exact (polynomialChart A₂ v).add_mem ((polynomialChart A₂ v).mul_mem (hup _ hd₂) h₁) ((polynomialChart A₂ v).mul_mem (hup _ hd₁) h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hu₁, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hu₂, h₂⟩ := hy
    refine ⟨d₁ * d₂, A₂.mul_mem hd₁ hd₂, CubeVariety.isUnitIn_mul hu₁ hu₂, ?_⟩
    have : algebraMap K K' (d₁ * d₂) * (x * y) = (algebraMap K K' d₁ * x) * (algebraMap K K' d₂ * y) := by
      rw [map_mul]; ring
    rw [this]; exact (polynomialChart A₂ v).mul_mem h₁ h₂

theorem mem_spec_polynomialChart_of_le_comapBase (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {A₁ A₂ : Subalgebra k K}
    (hA₁X : spec A₁ ⊆ X) (hA₂X : spec A₂ ⊆ X) {l : ℕ} {v : Fin l → K'} {R' : Subalgebra k K'}
    (hR' : R' ∈ spec (polynomialChart A₁ v)) (h2 : A₂ ≤ comapBase R') : R' ∈ spec (polynomialChart A₂ v) := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨hloc, hle, hfrac⟩ := hB.spec_iff.1 hR'
  have h1 : A₁ ≤ comapBase R' := fun a ha => hle (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField ha)))
  obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase hloc) h1
  obtain ⟨R₂, ⟨hR₂, hd₂⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase hloc) h2
  have heq : R₁ = R₂ := hV.dom_eq hX (hA₁X hR₁) (hA₂X hR₂) (CubeExtension.isLocalSubalgebra_comapBase hloc) hd₁ hd₂
  have hA₁R : A₁ ≤ R₂ := heq ▸ CubeExtension.le_of_mem_spec hR₁
  have hup : ∀ a ∈ A₂, algebraMap K K' a ∈ polynomialChart A₂ v := fun a ha =>
    Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField ha))
  refine hB.spec_iff.2 ⟨hloc, ?_, ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact h2 ha
    · exact hle (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  · intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfrac x hx
    obtain ⟨d, hd, hdu, hda⟩ := exists_isUnitIn_mul_mem_polynomialChart hB hA₁R hR₂ v ha
    obtain ⟨e, he, heu, heb⟩ := exists_isUnitIn_mul_mem_polynomialChart hB hA₁R hR₂ v hb
    have hdu' : IsUnitIn R' (algebraMap K K' d) := CubeVariety.isUnitIn_algebraMap_of_isUnitIn_comapBase (CubeVariety.isUnitIn_of_dominates hd₂ hdu)
    have heu' : IsUnitIn R' (algebraMap K K' e) := CubeVariety.isUnitIn_algebraMap_of_isUnitIn_comapBase (CubeVariety.isUnitIn_of_dominates hd₂ heu)
    refine ⟨algebraMap K K' e * (algebraMap K K' d * a), (polynomialChart A₂ v).mul_mem (hup e he) hda,
      algebraMap K K' d * (algebraMap K K' e * b), (polynomialChart A₂ v).mul_mem (hup d hd) heb,
      CubeVariety.isUnitIn_mul hdu' (CubeVariety.isUnitIn_mul heu' hbu), ?_⟩
    have := hdu'.2.1; have := heu'.2.1; have := hbu.2.1
    field_simp

theorem isLocalSubalgebra_and_exists_dominates_of_mem (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {X : PointSpace k K} {l : ℕ} {v : Fin l → K'} {R' : Subalgebra k K'}
    (h : R' ∈ prodAffineSpace X v) : IsLocalSubalgebra R' ∧ ∃ R ∈ X, Dominates (comapBase R') R := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨A, -, hAX, hs⟩ := h
  obtain ⟨hloc, hle, -⟩ := hB.spec_iff.1 hs
  have h1 : A ≤ comapBase R' := fun a ha => hle (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField ha)))
  obtain ⟨R, ⟨hR, hd⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase hloc) h1
  exact ⟨hloc, R, hAX hR, hd⟩

theorem mem_spec_polynomialChart_of_mem_prodAffineSpace (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {l : ℕ}
    {v : Fin l → K'} {R' : Subalgebra k K'} (hR' : R' ∈ prodAffineSpace X v) {A R : Subalgebra k K} (hAX : spec A ⊆ X)
    (hRA : R ∈ spec A) (hd : Dominates (comapBase R') R) : R' ∈ spec (polynomialChart A v) := by
  obtain ⟨A₀, -, hA₀X, h⟩ := hR'
  exact mem_spec_polynomialChart_of_le_comapBase hB hV hX hA₀X hAX h ((CubeExtension.le_of_mem_spec hRA).trans hd.1)

theorem isNormalVariety_prodAffineSpace (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {l : ℕ}
    {v : Fin l → K'} (hind : AlgebraicIndependent K v) (hgen : IntermediateField.adjoin K (Set.range v) = ⊤) :
    IsNormalVariety (prodAffineSpace X v) := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨⟨s, hsf, hsne, hsc, hXs⟩, hsep⟩ := hX
  have hX' : IsNormalVariety X := ⟨⟨s, hsf, hsne, hsc, hXs⟩, hsep⟩
  have hsX : ∀ A ∈ s, spec A ⊆ X := fun A hA => hXs ▸ Set.subset_biUnion_of_mem hA
  refine ⟨⟨(fun A => polynomialChart A v) '' s, hsf.image _, hsne.image _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact isNormalAffineChart_polynomialChart (hsc A hA) hind hgen
  · ext R'
    constructor
    · intro hR'
      obtain ⟨-, R, hR, hd⟩ := isLocalSubalgebra_and_exists_dominates_of_mem hB hR'
      have hR2 := hR
      rw [hXs] at hR2
      simp only [Set.mem_iUnion] at hR2
      obtain ⟨A, hA, hRA⟩ := hR2
      exact Set.mem_biUnion ⟨A, hA, rfl⟩ (mem_spec_polynomialChart_of_mem_prodAffineSpace hB hV hX' hR' (hsX A hA) hRA hd)
    · intro h
      simp only [Set.mem_iUnion] at h
      obtain ⟨_, ⟨A, hA, rfl⟩, h⟩ := h
      exact ⟨A, hsc A hA, hsX A hA, h⟩
  · intro R₁' h₁ R₂' h₂ O hO d₁ d₂
    obtain ⟨-, R₁, hR₁, e₁⟩ := isLocalSubalgebra_and_exists_dominates_of_mem hB h₁
    obtain ⟨-, R₂, hR₂, e₂⟩ := isLocalSubalgebra_and_exists_dominates_of_mem hB h₂
    have hval := CubeVariety.forall_mem_or_inv_mem_comapBase (K := K) hO
    have := hsep R₁ hR₁ R₂ hR₂ (comapBase O) hval (CubeVariety.dominates_trans (CubeVariety.dominates_comapBase d₁) e₁)
      (CubeVariety.dominates_trans (CubeVariety.dominates_comapBase d₂) e₂)
    subst this
    obtain ⟨A, -, hRA, hAX⟩ := hV.pt hX' hR₁
    have m₁ := mem_spec_polynomialChart_of_mem_prodAffineSpace hB hV hX' h₁ hAX hRA e₁
    have m₂ := mem_spec_polynomialChart_of_mem_prodAffineSpace hB hV hX' h₂ hAX hRA e₂
    have hOl := (hB.val hO).1
    obtain ⟨_, -, huniq⟩ := hB.centre hOl ((CubeExtension.le_of_mem_spec m₂).trans d₂.1)
    exact (huniq R₁' ⟨m₁, d₁⟩).trans (huniq R₂' ⟨m₂, d₂⟩).symm
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe w

theorem prodAffineSpaceIsNormalVariety_of_chartAxioms (k : Type w) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) : ProdAffineSpaceIsNormalVariety k := by
  intro K K' _ _ _ _ _ _ _ X l v hX hind hgen
  exact ⟨CubeBlowupPolynomialChart.isNormalVariety_prodAffineSpace hB hV hX hind hgen, fun A hA _ => CubeBlowupPolynomialChart.isNormalAffineChart_polynomialChart hA hind hgen⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
