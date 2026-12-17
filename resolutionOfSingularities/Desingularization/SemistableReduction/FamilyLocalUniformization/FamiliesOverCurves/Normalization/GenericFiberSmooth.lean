import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.ModelsOverCurve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.GenericFiberSmoothOfSmoothOnOpen

theorem smooth_of_isPullback_restrict {X S T P : Scheme.{u}} (f : X ⟶ S) (U₀ : S.Opens) (ψ : T ⟶ U₀)
    (t : P ⟶ X) (l : P ⟶ T) (H : IsPullback t l f (ψ ≫ U₀.ι)) (hsm : Smooth (f ∣_ U₀)) : Smooth l := by
  have s3 : IsPullback (f ⁻¹ᵁ U₀).ι (f ∣_ U₀) f U₀.ι := (isPullback_morphismRestrict f U₀).flip
  let h : P ⟶ (f ⁻¹ᵁ U₀).toScheme := s3.lift t (l ≫ ψ) (by rw [Category.assoc]; exact H.w)
  have hh : h ≫ (f ⁻¹ᵁ U₀).ι = t := s3.lift_fst _ _ _
  have left : IsPullback h l (f ∣_ U₀) ψ := by
    refine IsPullback.of_right ?_ (s3.lift_snd _ _ _) s3
    rw [hh]; exact H
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) left hsm

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.GenericFiberSmoothOfSmoothOnOpen

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.GenericFiberSmoothOfSmoothOnOpen

theorem genericFiberSmoothOfSmoothOnOpen : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.GenericFiberSmoothOfSmoothOnOpen.{u} := by
  intro S X f _ U₀ hne hsm s
  set O := S.presheaf.stalk s
  set γ := S.fromSpecStalk s
  set φ : Spec (CommRingCat.of (FractionRing O)) ⟶ Spec (CommRingCat.of O) :=
    Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))
  have hgen : ∀ x, (φ ≫ γ).base x = genericPoint S := by
    intro x
    have hp : ∀ z : Spec (CommRingCat.of O), φ.base x ⤳ z := by
      intro z
      have : x.asIdeal.IsPrime := x.isPrime
      have hx : x.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
      have hb : (φ.base x).asIdeal = ⊥ := by
        change Ideal.comap (algebraMap O (FractionRing O)) x.asIdeal = ⊥
        rw [hx]
        exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O (FractionRing O))
      exact (PrimeSpectrum.le_iff_specializes (φ.base x) z).1
        (show (φ.base x).asIdeal ≤ z.asIdeal by rw [hb]; exact bot_le)
    obtain ⟨z, hz⟩ : genericPoint S ∈ Set.range γ.base := by
      rw [Scheme.range_fromSpecStalk]; exact genericPoint_specializes _
    have h1 : (φ ≫ γ).base x ⤳ genericPoint S := by
      rw [← hz, Scheme.Hom.comp_base, TopCat.comp_app]
      exact (hp z).map γ.base.hom.continuous
    exact (h1.antisymm (genericPoint_specializes _)).eq
  have hU : Set.range (φ ≫ γ).base ⊆ Set.range U₀.ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, hgen]
    exact ((genericPoint_spec S).mem_open_set_iff U₀.isOpen).2 (by simpa using hne)
  let ψ := IsOpenImmersion.lift U₀.ι (φ ≫ γ) hU
  have hψ : ψ ≫ U₀.ι = φ ≫ γ := IsOpenImmersion.lift_fac _ _ _
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.GenericFiberSmoothOfSmoothOnOpen.smooth_of_isPullback_restrict f U₀ ψ (pullback.fst _ φ ≫ pullback.fst f γ) (pullback.snd _ φ) ?_ hsm
  rw [hψ]
  exact (IsPullback.of_hasPullback _ φ).paste_horiz (IsPullback.of_hasPullback f γ)

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
