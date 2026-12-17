import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GenericFibers
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GenericFibers
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
universe u

section
variable {Λ K K₁ K₂ : Type u} [CommRing Λ] [Field K] [Field K₁] [Field K₂] [Algebra Λ K] [Algebra Λ K₁]
  [Algebra Λ K₂] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K K₂] [IsScalarTower Λ K K₁] [IsScalarTower Λ K₁ K₂]
  [IsScalarTower Λ K K₂]

theorem isUnitIn_comapBase_iff (hmap : ∀ x : K, algebraMap K K₂ x = algebraMap K₁ K₂ (algebraMap K K₁ x))
    {R₂ : Subalgebra Λ K₂} {x : K} : IsUnitIn (comapBase (K := K) R₂) x ↔ IsUnitIn (comapBase (K := K₁) R₂) (algebraMap K K₁ x) := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal.isUnitIn_comapBase_iff, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal.isUnitIn_comapBase_iff, hmap]

theorem dominates_comapBase_comapBase (hmap : ∀ x : K, algebraMap K K₂ x = algebraMap K₁ K₂ (algebraMap K K₁ x))
    {R₂ : Subalgebra Λ K₂} {R₁ : Subalgebra Λ K₁} (h : Dominates (comapBase R₂) R₁) :
    Dominates (comapBase (K := K) R₂) (comapBase (K := K) R₁) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · show algebraMap K K₂ x ∈ R₂
    rw [hmap]
    exact h.1 hx
  · have h1 := h.2 (algebraMap_mem_nonUnitsIn_of_mem_comapBase hx)
    refine ⟨(show algebraMap K K₂ x ∈ R₂ by rw [hmap]; exact h1.1), fun hu => h1.2 ?_⟩
    exact (isUnitIn_comapBase_iff hmap).1 hu

variable [FaithfulSMul Λ K] [FaithfulSMul Λ K₂]

theorem dominates_comapBase_comp (hmap : ∀ x : K, algebraMap K K₂ x = algebraMap K₁ K₂ (algebraMap K K₁ x))
    {R₂ : Subalgebra Λ K₂} {R₁ : Subalgebra Λ K₁} {R : Subalgebra Λ K} (h2 : Dominates (comapBase R₂) R₁)
    (h1 : Dominates (comapBase R₁) R) : Dominates (comapBase (K := K) R₂) R :=
  NormalAffineChart.dominates_trans (dominates_comapBase_comapBase hmap h2) h1

theorem hasGenericFibers_comp (hmap : ∀ x : K, algebraMap K K₂ x = algebraMap K₁ K₂ (algebraMap K K₁ x))
    {X : PointSpace Λ K} {X₁ : PointSpace Λ K₁} {X₂ : PointSpace Λ K₂} (hX : IsNormalVariety X) (hX₂ : IsNormalVariety X₂)
    (hG1 : HasGenericFibers X X₁) (hG2 : HasGenericFibers X₁ X₂)
    (hO1 : ∀ R₁ ∈ X₁, ∃ R ∈ X, Dominates (comapBase R₁) R) (hO2 : ∀ R₂ ∈ X₂, ∃ R₁ ∈ X₁, Dominates (comapBase R₂) R₁)
    (hB : ∀ R1 ∈ X₁, ∀ R ∈ X₁, R1 ≤ R → ∀ R1' ∈ X₂, Dominates (comapBase R1') R1 → ∀ η : Subalgebra Λ K₂,
      (∀ R' ∈ X₂, Dominates (comapBase R') R → R' ≤ η) → R1' ≤ η) :
    HasGenericFibers X X₂ := by
  intro R₀ hR₀
  obtain ⟨η₁, hη₁, hd₁, hg₁⟩ := hG1 R₀ hR₀
  obtain ⟨η₂, hη₂, hd₂, hg₂⟩ := hG2 η₁ hη₁
  refine ⟨η₂, hη₂, dominates_comapBase_comp hmap hd₂ hd₁, fun R' hR' hd' => ?_⟩
  obtain ⟨R₁, hR₁, hdR₁⟩ := hO2 R' hR'
  obtain ⟨R₀', hR₀', hdR₀'⟩ := hO1 R₁ hR₁
  have e : R₀' = R₀ := eq_of_dominates hX hR₀' hR₀ (isLocalSubalgebra_comapBase (isLocalSubalgebra_of_mem hX₂ hR')) (dominates_comapBase_comp hmap hdR₁ hdR₀') hd'
  subst e
  exact hB R₁ hR₁ η₁ hη₁ (hg₁ R₁ hR₁ hdR₀') R' hR' hdR₁ η₂ hg₂
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GenericFibers
