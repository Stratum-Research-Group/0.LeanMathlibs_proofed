import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.IsNormalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalityFromStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.FiniteBirationalLift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isIso_fromNormalization_of_isNormal {W : Scheme.{u}} [IsLocallyNoetherian W] (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W) (D : W.Opens)
    (hD : Dense (D : Set W)) : IsIso D.ι.fromNormalization := by
  have : IsReduced W := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hW
  have hDn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme D := fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normal_stalk_source_of_isIso_stalkMap D.ι x (hW (D.ι x))
  have hDpre : Dense ((D.ι ⁻¹ᵁ D : D.toScheme.Opens) : Set D) := by simp
  have hM : ∀ V : W.affineOpens, letI := (D.ι.fromNormalization.app V.1).hom.toAlgebra
      Nonempty (Γ(D.ι.normalization, D.ι.fromNormalization ⁻¹ᵁ V.1) ≃ₐ[Γ(W, V.1)]
        integralClosure Γ(W, V.1) (FractionRing Γ(W, V.1))) :=
    fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normalization_sections_integralClosure D.ι hDn D hD hDpre V _ rfl
  have hN : ∀ V : W.affineOpens, letI := (Scheme.Hom.app (𝟙 W) V.1).hom.toAlgebra
      Nonempty (Γ(W, (𝟙 W) ⁻¹ᵁ V.1) ≃ₐ[Γ(W, V.1)]
        integralClosure Γ(W, V.1) (FractionRing Γ(W, V.1))) :=
    fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.finite_normal_sections_integralClosure (𝟙 W) hW ⊤ dense_univ (by simp) V
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isIso_of_integralClosure_sections D.ι.fromNormalization (𝟙 W) D.ι.fromNormalization (Category.comp_id _) hM hN

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.liftThroughFiniteBirational : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.LiftThroughFiniteBirational.{u} := by
  intro B F W ν U h hfin hiso hN hWn hd
  have := hfin
  have := hiso
  have := hN
  let D : W.Opens := h ⁻¹ᵁ U
  let k : (D : Scheme.{u}) ⟶ F := (h ∣_ U) ≫ inv (ν ∣_ U) ≫ (ν ⁻¹ᵁ U).ι
  have hk : k ≫ ν = D.ι ≫ h := by
    simp only [k, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    exact morphismRestrict_ι h U
  let f₁ : (D : Scheme.{u}) ⟶ pullback h ν := pullback.lift D.ι k hk.symm
  have H : D.ι = f₁ ≫ pullback.fst h ν := (pullback.lift_fst _ _ _).symm
  have : IsIso D.ι.fromNormalization := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isIso_fromNormalization_of_isNormal hWn D hd
  refine ⟨inv D.ι.fromNormalization ≫ D.ι.normalizationDesc f₁ (pullback.fst h ν) H ≫ pullback.snd h ν, ?_⟩
  rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc (D.ι.normalizationDesc _ _ H),
    D.ι.normalizationDesc_comp, IsIso.inv_hom_id_assoc]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.FiniteBirationalLift
