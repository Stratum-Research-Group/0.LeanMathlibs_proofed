import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueImageFiniteness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K']

theorem isOpenSubspace_self (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hX : IsSeparatedVariety W) :
    IsOpenSubspace W W := ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

theorem radical_eq_of_one_mem {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {S T : Set K} (hS : (1 : K) ∈ S)
    (hT : (1 : K) ∈ T) : radical R S = radical R T := by
  have key : ∀ U : Set K, (1 : K) ∈ U → ∀ f, f ∈ radical R U ↔ f ∈ R := by
    intro U hU f
    constructor
    · intro h
      exact h.1
    · intro h
      refine ⟨h, 1, ?_⟩
      have hmem : (⟨f, h⟩ : R) • (1 : K) ∈ Submodule.span R U :=
        Submodule.smul_mem _ _ (Submodule.subset_span hU)
      simpa [span, Subalgebra.smul_def] using hmem
  ext f
  rw [key S hS, key T hT]

def logCoordOfRadicalEq {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {π₁ π₂ : Set K} (C : LogCoordinates R π₁)
    (h : radical R π₂ = radical R π₁) : LogCoordinates R π₂ :=
  { C with bdry := by obtain ⟨a₀, ha, hb, hr⟩ := C.bdry; exact ⟨a₀, ha, hb, h.trans hr⟩ }

theorem residueImageSet_finite {K : Type u} [Field K] [Algebra k K] {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {S : Set K}
    (hS : S.Finite) : (residueImageSet ρ S).Finite := by
  have hpre : {f : ξ | (f : K) ∈ S}.Finite := Set.Finite.preimage Subtype.val_injective.injOn hS
  apply (hpre.image ρ).subset
  rintro z ⟨f, hf, rfl⟩
  exact ⟨f, hf, rfl⟩

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_affineChart_isGeneratedOn_restrictIdeal (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hI : IdealSheafProperties vk) (hNI : NormalizationGradingInvariant vk) (hRB : NormalizedClosureRestrictionProperties vk)
    (A : LocalizedFrame vk) {ξ : Subalgebra vk.integer A.K} {ρ : ξ →ₐ[vk.integer] K'} {φ : IdealSheaf vk A.K} (hξX : ξ ∈ A.variety) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStableIdeal φ) (h1 : (1 : A.K) ∈ φ ξ) {hind : iSupIndep (imageGradingPiece A.F.G ξ ρ)}
    {hfr : ∀ x : K', ∃ a ∈ ⨆ l, imageGradingPiece A.F.G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece A.F.G ξ ρ l, b ≠ 0 ∧ x = a / b}
    (R' : Subalgebra vk.integer K') (hR' : R' ∈ restrictedSpace A.variety ρ) :
    ∃ A' S', GlobalPrincipalization.IsAffineChart A' ∧ (imageGrading A.F.G ξ ρ hρ hind hfr).IsHomogeneousSubalgebra A' ∧ R' ∈ spec A' ∧ spec A' ⊆ restrictedSpace A.variety ρ ∧
      IsGeneratedOn A' (restrictIdeal A.variety ρ φ) S' ∧ (∀ f ∈ S', IsHomogeneous (imageGrading A.F.G ξ ρ hρ hind hfr) f) ∧ (∃ f ∈ S', f ≠ 0) ∧ S'.Finite := by
  obtain ⟨R, hBel, -⟩ := id hR'
  obtain ⟨hRX, hRξ, -⟩ := id hBel
  obtain ⟨O, hOc, hOi, hRO, hOX⟩ := A.F.inv R hRX
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  have hOξ : O ≤ ξ := hOR.trans hRξ
  obtain ⟨-, -, -, hch, -⟩ := hRB A.variety ξ ρ A.F.var hξX hρ
  obtain ⟨hξO, hNc, hspec, hgen⟩ := hch O hOc hOX hOξ
  obtain ⟨S, hSf, hSg, hSh, -, -⟩ := hI.inv_fin hφ.1.1 hφ.1.2.1 hOc hOi hOX
  refine ⟨_, residueImageSet ρ S, hNc, ?_, (hspec R').2 ⟨hR', R, hRO, hBel⟩, fun R'' h => ((hspec R'').1 h).1,
    hgen φ S hSg, isHomogeneous_of_mem_residueImageSet hSh, exists_ne_zero_mem_residueImageSet hB hρ hξO hSg h1, residueImageSet_finite ρ hSf⟩
  apply hNI
  · intro z hz
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hz
    exact apply_mem_iSup_imagePiece_inf_residueImage hG hOi hOξ f hf
  · exact residueImage_fg ρ hOξ hOc.1
  · exact isFractionSubalgebra_residueImage hB hρ hξO

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
