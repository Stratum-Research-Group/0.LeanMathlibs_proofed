import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableOfSmoothOverRegularDimLeOne

theorem isRegularLocalRing_closedFiber_localization (hRegularFiberStandardSmooth : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingFiberOfStandardSmooth.{u}) (R A Rb Ay : Type u) [CommRing R] [CommRing A] [CommRing Rb] [CommRing Ay]
    [Algebra R A] [Algebra.IsStandardSmooth R A] [Algebra R Rb] (M : Submonoid R) [IsLocalization M Rb]
    [Algebra A Ay] (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime Ay P] [IsLocalRing Rb]
    (f : Rb →+* Ay) [IsLocalHom f]
    (hc : f.comp (algebraMap R Rb) = (algebraMap A Ay).comp (algebraMap R A)) :
    IsRegularLocalRing (Ay ⧸ (maximalIdeal Rb).map f) := by
  have h0 := hRegularFiberStandardSmooth R A P
  have := IsLocalization.AtPrime.isLocalRing Ay P
  let e : Localization.AtPrime P ≃ₐ[A] Ay := IsLocalization.algEquiv P.primeCompl _ _
  have he : (e : Localization.AtPrime P →+* Ay).comp (algebraMap R (Localization.AtPrime P)) =
      (algebraMap A Ay).comp (algebraMap R A) := by
    rw [IsScalarTower.algebraMap_eq R A (Localization.AtPrime P), ← RingHom.comp_assoc]
    congr 1
    exact e.toAlgHom.comp_algebraMap
  have hP : P.comap (algebraMap R A) = (maximalIdeal Rb).comap (algebraMap R Rb) := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal Ay P, Ideal.comap_comap, ← hc, ← Ideal.comap_comap,
      IsLocalRing.maximalIdeal_comap]
  have hI : (maximalIdeal Rb).map f = ((P.comap (algebraMap R A)).map (algebraMap R (Localization.AtPrime P))).map
      (e : Localization.AtPrime P →+* Ay) := by
    rw [Ideal.map_map, he, ← hc, ← Ideal.map_map, hP, IsLocalization.map_under M Rb]
  exact IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv _ _ e.toRingEquiv hI)

theorem isRegularLocalRing_and_semistable_of_flat (hFieldOrDvr : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsFieldOrDvrOfRegularDimLeOne.{u}) (hRL : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingOfQuotientByNonZeroDivisor.{u}) (Rb Ay : Type u) [CommRing Rb] [CommRing Ay] [IsDomain Rb]
    [IsRegularLocalRing Rb] [IsLocalRing Ay] [IsNoetherianRing Ay] (hdim : ringKrullDim Rb ≤ 1)
    (f : Rb →+* Ay) [IsLocalHom f] (hfl : f.Flat) (hfib : IsRegularLocalRing (Ay ⧸ (maximalIdeal Rb).map f)) :
    IsRegularLocalRing Ay ∧ ∀ ϖ : Rb, Irreducible ϖ →
      ∃ (m : ℕ) (z : Fin m → Ay) (I : Finset (Fin m)) (e : Ayˣ),
        I.Nonempty ∧ Ideal.span (Set.range z) = maximalIdeal Ay ∧ ringKrullDim Ay = m ∧
        f ϖ = (e : Ay) * ∏ i ∈ I, z i := by
  rcases hFieldOrDvr Rb hdim with hF | hD
  · have hm : maximalIdeal Rb = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hF
    rw [hm, Ideal.map_bot] at hfib
    refine ⟨IsRegularLocalRing.of_ringEquiv (RingEquiv.quotientBot Ay), fun ϖ hϖ => ?_⟩
    exfalso
    obtain ⟨b, hb⟩ := hF.mul_inv_cancel hϖ.ne_zero
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ hb)
  · have key : ∀ ϖ : Rb, Irreducible ϖ → IsRegularLocalRing Ay ∧ ∃ (m : ℕ) (z : Fin (m + 1) → Ay), z 0 = f ϖ ∧
        Ideal.span (Set.range z) = maximalIdeal Ay ∧ ringKrullDim Ay = ((m + 1 : ℕ) : WithBot ℕ∞) := by
      intro ϖ hϖ
      have hsp : maximalIdeal Rb = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
      rw [hsp, Ideal.map_span, Set.image_singleton] at hfib
      have hmem : f ϖ ∈ maximalIdeal Ay := map_nonunit f ϖ (mem_maximalIdeal _ |>.mpr hϖ.not_isUnit)
      have hnzd : f ϖ ∈ nonZeroDivisors Ay := by
        algebraize [f]
        have hr : IsSMulRegular Ay ϖ :=
          Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
        have hl : IsLeftRegular (f ϖ) := fun a b hab => hr (by show ϖ • a = ϖ • b; rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra]; exact hab)
        exact ((Commute.isRegular_iff (fun b => Commute.all _ b)).mpr hl).mem_nonZeroDivisors
      exact hRL Ay (f ϖ) hmem hnzd hfib
    obtain ⟨ϖ0, h0⟩ := IsDiscreteValuationRing.exists_irreducible Rb
    refine ⟨(key ϖ0 h0).1, fun ϖ hϖ => ?_⟩
    obtain ⟨-, m, z, hz0, hspan, hdim⟩ := key ϖ hϖ
    refine ⟨m + 1, z, {0}, 1, Finset.singleton_nonempty _, hspan, hdim, ?_⟩
    simp [hz0]

theorem stalkMap_comp_germ_eq_germ_comp_appLE {Y B : Scheme.{u}} (h : Y ⟶ B) (U : B.Opens) (V : Y.Opens) (e : V ≤ h ⁻¹ᵁ U) (y : Y) (hyV : y ∈ V) :
    (h.stalkMap y).hom.comp (B.presheaf.germ U (h y) (show h y ∈ U from e hyV)).hom =
      (Y.presheaf.germ V y hyV).hom.comp (h.appLE U V e).hom := by
  have hyU : h y ∈ U := e hyV
  have key : B.presheaf.germ U (h y) hyU ≫ h.stalkMap y = h.appLE U V e ≫ Y.presheaf.germ V y hyV := by
    rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
  exact congrArg CommRingCat.Hom.hom key

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableOfSmoothOverRegularDimLeOne

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableOfSmoothOverRegularDimLeOne

theorem isStrictSemistableOfSmoothOverRegularDimLeOne : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableOfSmoothOverRegularDimLeOne.{u} := by
  intro hFieldOrDvr hRL hRegularFiberStandardSmooth Y B h _ _ _ hreg y
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian h
  obtain ⟨U, hU, V, hV, hyV, e, hst⟩ := Smooth.exists_isStandardSmooth h y
  let _ : Algebra Γ(B, U) Γ(Y, V) := (h.appLE U V e).hom.toAlgebra
  have : Algebra.IsStandardSmooth Γ(B, U) Γ(Y, V) := hst
  have hyU : h y ∈ U := e hyV
  let _ : Algebra Γ(B, U) (B.presheaf.stalk (h y)) := TopCat.Presheaf.algebra_section_stalk B.presheaf ⟨h y, hyU⟩
  let _ : Algebra Γ(Y, V) (Y.presheaf.stalk y) := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyV⟩
  have hlocB : IsLocalization.AtPrime (B.presheaf.stalk (h y)) (hU.primeIdealOf ⟨h y, hyU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨h y, hyU⟩
  have hlocY : IsLocalization.AtPrime (Y.presheaf.stalk y) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hyV⟩
  have hfib := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableOfSmoothOverRegularDimLeOne.isRegularLocalRing_closedFiber_localization hRegularFiberStandardSmooth Γ(B, U) Γ(Y, V) (B.presheaf.stalk (h y)) (Y.presheaf.stalk y)
    (hU.primeIdealOf ⟨h y, hyU⟩).asIdeal.primeCompl (hV.primeIdealOf ⟨y, hyV⟩).asIdeal (h.stalkMap y).hom
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableOfSmoothOverRegularDimLeOne.stalkMap_comp_germ_eq_germ_comp_appLE h U V e y hyV)
  have : IsRegularLocalRing (B.presheaf.stalk (h y)) := (hreg (h y)).1
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableOfSmoothOverRegularDimLeOne.isRegularLocalRing_and_semistable_of_flat hFieldOrDvr hRL _ _ (hreg (h y)).2 (h.stalkMap y).hom (Flat.stalkMap h y) hfib

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
