import Desingularization.Statements
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionDefs

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

theorem isBlowup_of_isBlowupAlong {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I) : IsBlowup π I := h

theorem isRegularSemistable_of_isStrictlySemistable {W S : Scheme.{u}} {g : W ⟶ S} (h : Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable g) :
    IsRegularSemistable g := h

noncomputable def standardModelEquiv (O : Type u) [CommRing O] (r s : ℕ) (ϖ : O) :
    StandardSemistableModel O r s ϖ ≃ₐ[O] Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r 0 s ϖ :=
  (MvPolynomial.renameEquiv (NormalCrossingModel O r ϖ) (Equiv.emptySum (Fin 0) (Fin s)).symm).restrictScalars O

theorem isLocallyStandardSemistable_of_isLocallyEtaleOverStandardSemistableModel (O : Type u) [CommRing O] {W : Scheme.{u}}
    {g : W ⟶ Spec (CommRingCat.of O)} (h : Desingularization.SemistableReduction.LevelIdeals.IsLocallyEtaleOverStandardSemistableModel O g) : IsLocallyStandardSemistable O g := by
  intro w
  obtain ⟨V, r, s, ϖ, k, hw, hϖ, hk, hc⟩ := h w
  let e := standardModelEquiv O r s ϖ
  have hi : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.hom)
  refine ⟨V, r, s, ϖ, k ≫ Spec.map (CommRingCat.ofHom e.toRingHom), hw, hϖ, ?_, ?_⟩
  · have := hk
    infer_instance
  · rw [Category.assoc, ← Spec.map_comp, ← hc]
    have he : CommRingCat.ofHom (algebraMap O (StandardSemistableModel O r s ϖ)) ≫
        CommRingCat.ofHom e.toRingHom = CommRingCat.ofHom (algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r 0 s ϖ)) :=
      CommRingCat.hom_ext (RingHom.ext fun x => e.commutes x)
    rw [he]

theorem semistableReduction_of_ssrPlus (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h : Desingularization.SemistableReduction.LevelIdeals.SemistableReductionEtaleLocallyStandard O) : SemistableReduction O := by
  intro X f _ _ _ _ hsm
  obtain ⟨E, i1, i2, i3, i4, i5, M, i6, i7, a, W, π, U, hU, hb, ha, hp, hi, hss, hl⟩ := h X f hsm
  exact ⟨E, i1, i2, i3, i4, i5, M, i6, i7, a, W, π, U, hU, Desingularization.isBlowup_of_isBlowupAlong hb, ha, hp, hi,
    Desingularization.isRegularSemistable_of_isStrictlySemistable hss, Desingularization.isLocallyStandardSemistable_of_isLocallyEtaleOverStandardSemistableModel _ hl⟩

theorem semistableReductionResidueCharP_of_semistableReductionEtaleLocallyStandard (h : Desingularization.SemistableReduction.LevelIdeals.SemistableReductionEtaleLocallyStandardOfResidueCharP.{u}) :
    SemistableReductionResidueCharP.{u} := fun p _ O _ _ _ hp =>
  semistableReduction_of_ssrPlus O (h p O hp)

end Desingularization

