import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GenericFibersComp
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GenericPointsOfBoundaryTowerFibers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GenericFibers
universe u
variable {p : ℕ} [Fact p.Prime]

theorem hasGenericFibers (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.HasGenericPointOfFibersOfBoundaryTowers (p := p) Λ t := by
  intro K K₁ K₂ K₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jj r F F₁ A₁ F₂ AA₀ α X F₃ AA ι X₃ hT hι _ i13 t13 h13
  obtain ⟨-, ⟨-, -, hO1, hT1, -⟩, ⟨-, -, hO2, hT2, -⟩, ⟨-, -, hO3, hT3, -⟩⟩ := hT
  let : Algebra K K₂ := ((algebraMap K₁ K₂).comp (algebraMap K K₁)).toAlgebra
  have : IsScalarTower Λ K K₂ := IsScalarTower.of_algebraMap_eq (fun x => by
    show algebraMap Λ K₂ x = algebraMap K₁ K₂ (algebraMap K K₁ (algebraMap Λ K x))
    rw [← IsScalarTower.algebraMap_apply Λ K K₁, ← IsScalarTower.algebraMap_apply Λ K₁ K₂])
  have hm12 : ∀ x : K, algebraMap K K₂ x = algebraMap K₁ K₂ (algebraMap K K₁ x) :=
    fun _ => rfl
  have g12 : HasGenericFibers F.X F₂.X :=
    hasGenericFibers_comp hm12 F.var F₂.var (hasGenericFibers_of_isLocallyProductAffineTorusGraded F F₁ hT1 hO1) (hasGenericFibers_of_isLocallyProductAffineTorusGraded F₁ F₂ hT2 hO2) hO1.1 hO2.1
      (fun _ hR1 _ hR hle _ hR1' hd1 _ hgen => below F₁ F₂ hT2 hR1 hR hle hR1' hd1 hgen)
  have hO12 : ∀ R₂ ∈ F₂.X, ∃ R ∈ F.X, Dominates (comapBase (K := K) R₂) R := by
    intro R₂ hR₂
    obtain ⟨R₁, hR₁, hd2⟩ := hO2.1 R₂ hR₂
    obtain ⟨R, hR, hd1⟩ := hO1.1 R₁ hR₁
    exact ⟨R, hR, dominates_comapBase_comp hm12 hd2 hd1⟩
  have hm23 : ∀ x : K, algebraMap K K₃ x = algebraMap K₂ K₃ (algebraMap K K₂ x) :=
    fun x => by
      rw [h13, hι]
      rfl
  exact hasGenericFibers_comp hm23 F.var F₃.var g12 (hasGenericFibers_of_isLocallyProductAffineTorusGraded F₂ F₃ hT3 hO3) hO12 hO3.1
    (fun _ hR1 _ hR hle _ hR1' hd1 _ hgen => below F₂ F₃ hT3 hR1 hR hle hR1' hd1 hgen)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
