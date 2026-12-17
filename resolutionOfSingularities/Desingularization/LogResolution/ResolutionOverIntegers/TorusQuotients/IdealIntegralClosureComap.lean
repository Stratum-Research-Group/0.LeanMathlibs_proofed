import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialBlowupOpens
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProductBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def comapBaseInclusion (R' : Subalgebra k K') : comapBase (K := K) R' →+* R' where
  toFun a := ⟨algebraMap K K' a, a.2⟩
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp
  map_zero' := by ext; simp
  map_add' := by intro a b; ext; simp

theorem isNormal_comapBase {R' : Subalgebra k K'} (h : IsNormal R') : IsNormal (comapBase (K := K) R') := by
  intro x hx
  show algebraMap K K' x ∈ R'
  apply h
  exact IsIntegral.map_of_comp_eq (comapBaseInclusion (K := K) R') (algebraMap K K') (by ext a; rfl) hx

theorem le_comapBase_of_mapToExtensionField_le {A : Subalgebra k K} {R' : Subalgebra k K'} (h : mapToExtensionField (K' := K') A ≤ R') : A ≤ comapBase R' :=
  fun a ha => h ⟨a, ha, rfl⟩

theorem mapToExtensionField_le_of_le_comapBase {A : Subalgebra k K} {R' : Subalgebra k K'} (h : A ≤ comapBase R') : mapToExtensionField (K' := K') A ≤ R' := by
  rintro _ ⟨a, ha, rfl⟩
  exact h ha

theorem map_mem_idealIntegralClosure (hIc : IntegralClosureProperties k) [FaithfulSMul k K] {R : Subalgebra k K} {Q : Subalgebra k K'}
    (hRQ : ∀ a ∈ R, algebraMap K K' a ∈ Q) {I : Set K} {f : K} (hf : f ∈ idealIntegralClosure R I) :
    algebraMap K K' f ∈ idealIntegralClosure Q (algebraMap K K' '' I) := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K)
  rw [hIc.val] at hf ⊢
  intro O' hO' hQO'
  have hO : IsValuationSubalgebra (comapBase (K := K) O') := by
    intro x
    rcases hO' (algebraMap K K' x) with h | h
    · exact Or.inl h
    · right
      show algebraMap K K' x⁻¹ ∈ O'
      rw [map_inv₀]
      exact h
  have hRO : R ≤ comapBase (K := K) O' := fun a ha => hQO' (hRQ a ha)
  exact CubeExtension.algebraMap_mem_spanIn_image (fun a ha => ha) (hf _ hO hRO)

theorem eq_of_dominates_of_mem_prodAffineSpace (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) [FaithfulSMul k K] {X : PointSpace k K} (hX : IsNormalVariety X) {l : ℕ}
    {v : Fin l → K'} {R₁ R₂ S : Subalgebra k K'} (h₁ : R₁ ∈ prodAffineSpace X v) (h₂ : R₂ ∈ prodAffineSpace X v) (hS : IsLocalSubalgebra S)
    (d₁ : Dominates S R₁) (d₂ : Dominates S R₂) : R₁ = R₂ := by
  haveI : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (K := K)
  obtain ⟨A₁, -, hA₁X, hs₁⟩ := h₁
  obtain ⟨A₂, -, hA₂X, hs₂⟩ := h₂
  have hl₁ := (hB.spec_iff.1 hs₁).1
  have hl₂ := (hB.spec_iff.1 hs₂).1
  have hC₁ := NormalizedBlowupProperties.le_of_mem_spec hs₁
  have hC₂ := NormalizedBlowupProperties.le_of_mem_spec hs₂
  have hA₁ : A₁ ≤ comapBase (K := K) R₁ := fun a ha => hC₁ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
  have hA₂ : A₂ ≤ comapBase (K := K) R₂ := fun a ha => hC₂ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
  obtain ⟨Q₁, ⟨hQ₁, e₁⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase (K := K) hl₁) hA₁
  obtain ⟨Q₂, ⟨hQ₂, e₂⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase (K := K) hl₂) hA₂
  have f₁ := ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase (K := K) d₁) e₁
  have f₂ := ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase (K := K) d₂) e₂
  have hQ : Q₁ = Q₂ := hV.dom_eq hX (hA₁X hQ₁) (hA₂X hQ₂) (CubeExtension.isLocalSubalgebra_comapBase (K := K) hS) f₁ f₂
  subst hQ
  set D : Subalgebra k K' := Algebra.adjoin k (((mapToExtensionField (K' := K') Q₁ : Subalgebra k K') : Set K') ∪ Set.range v)
  have hvR : ∀ {R : Subalgebra k K'} {A : Subalgebra k K},
      Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v) ≤ R → Q₁ ≤ comapBase R →
      D ≤ R := by
    intro R A hAR hQR
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · exact mapToExtensionField_le_of_le_comapBase hQR
    · exact fun x hx => hAR (Algebra.subset_adjoin (Or.inr hx))
  have hAD : ∀ {A : Subalgebra k K}, Q₁ ∈ spec A →
      Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v) ≤ D := by
    intro A hQA
    refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, NormalizedBlowupProperties.le_of_mem_spec hQA ha, rfl⟩
  have hD₁ : R₁ ∈ spec D := hB.mid hs₁ (hAD hQ₁) (hvR hC₁ e₁.1)
  have hD₂ : R₂ ∈ spec D := hB.mid hs₂ (hAD hQ₂) (hvR hC₂ e₂.1)
  have hDS : D ≤ S := (hvR hC₁ e₁.1).trans d₁.1
  exact (hB.centre hS hDS).unique ⟨hD₁, d₁⟩ ⟨hD₂, d₂⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
