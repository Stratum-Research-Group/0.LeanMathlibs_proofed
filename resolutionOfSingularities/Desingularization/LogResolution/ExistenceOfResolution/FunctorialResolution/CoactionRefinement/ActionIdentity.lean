import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.SmallOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ActionMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ExtensionOfInjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.RefinementStep
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ActionIdentity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.const_mem_nonZeroDivisors {R : Type u} [CommRing R] (τ : R) (h : ∀ a : R, τ * a = 0 → a = 0) :
    (LaurentPolynomial.C τ : LaurentPolynomial R) ∈ nonZeroDivisors (LaurentPolynomial R) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  refine LaurentPolynomial.ext fun m => ?_
  have := congrArg (fun y : LaurentPolynomial R => y.coeff m) hx
  simp only [← LaurentPolynomial.smul_eq_C_mul] at this
  rw [AddMonoidAlgebra.coeff_smul] at this
  simpa using h _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.action_eq {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
    {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))}
    (hP : IsPullback q t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0)) (hT : Er.T' = t.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0))
    {Nu Y : Scheme.{u}} (ν : Nu ⟶ Er.I.subscheme) (φ : Y ⟶ Nu) (fY : Y ⟶ Er.EE)
    (hφ : φ ≫ ν ≫ Er.I.subschemeι = fY)
    [IsIso (ν ∣_ Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T'))] [IsSeparated ν]
    (htf : ∀ (V : Y.Opens) (a : Γ(Y, V)), Y.presheaf.map (homOfLE le_top).op (fY.appTop Er.T') * a = 0 → a = 0)
    (cN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu) (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y)
    (V : Y.affineOpens) (U0' : E.EE.affineOpens) (hV0 : V.1 ≤ fY ⁻¹ᵁ (q ⁻¹ᵁ U0'.1))
    (hV0w : ∀ g : Γ(E.EE, U0'.1), (fY ≫ q).appLE U0'.1 V.1 hV0 g ∈ cY.weight V 0)
    (hV1w : (fY ≫ t).appLE ⊤ V.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) ∈ cY.weight V 1)
    (hV2w : (fY ≫ t).appLE ⊤ V.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) ∈ cY.weight V (-(Er.r0 : ℤ)))
    (W : Nu.affineOpens) (U0 : E.EE.affineOpens) (hW0 : W.1 ≤ (ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U0.1))
    (hW0w : ∀ g : Γ(E.EE, U0.1), (ν ≫ Er.I.subschemeι ≫ q).appLE U0.1 W.1 hW0 g ∈ cN.weight W 0)
    (hW1w : (ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ W.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) ∈ cN.weight W 1)
    (hW2w : (ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ W.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) ∈ cN.weight W (-(Er.r0 : ℤ)))
    (g : Γ(Y, V.1)) (hg : Y.basicOpen g ≤ φ ⁻¹ᵁ W.1) :
    Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap cY V g)) ≫ V.2.fromSpec ≫ φ =
      Spec.map (CommRingCat.ofHom ((AddMonoidAlgebra.mapRingHom ℤ (φ.appLE W.1 (Y.basicOpen g) hg).hom).comp
        (cN.coaction W))) ≫ W.2.fromSpec := by
  have hA0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.refinement_step hP ν φ fY hφ cN cY V U0' hV0 hV0w hV1w hV2w W U0 hW0 hW0w hW1w hW2w g hg
  set β := (AddMonoidAlgebra.mapRingHom ℤ (φ.appLE W.1 (Y.basicOpen g) hg).hom).comp (cN.coaction W) with hβ
  obtain ⟨F1, hF1⟩ : ∃ F, F = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap cY V g)) ≫ V.2.fromSpec ≫ φ := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F, F = Spec.map (CommRingCat.ofHom β) ≫ W.2.fromSpec := ⟨_, rfl⟩
  rw [← hF1, ← hF2]
  have hA : F1 ≫ ν ≫ Er.I.subschemeι = F2 ≫ ν ≫ Er.I.subschemeι := by
    rw [hF1, hF2]; simp only [Category.assoc]; rw [hφ]; exact hA0
  have hA' : F1 ≫ ν = F2 ≫ ν := by
    rw [← cancel_mono Er.I.subschemeι]; simpa only [Category.assoc] using hA
  let τ : Γ(Y, Y.basicOpen g) := Y.presheaf.map (homOfLE le_top).op (fY.appTop Er.T')
  let Lr := Localization.Away (LaurentPolynomial.C τ : LaurentPolynomial Γ(Y, Y.basicOpen g))
  let j : Spec (CommRingCat.of Lr) ⟶ Spec (CommRingCat.of (LaurentPolynomial Γ(Y, Y.basicOpen g))) :=
    Spec.map (CommRingCat.ofHom (algebraMap _ Lr))
  have hinj : Function.Injective
      (CommRingCat.ofHom (algebraMap (LaurentPolynomial Γ(Y, Y.basicOpen g)) Lr)).hom :=
    IsLocalization.injective Lr (Submonoid.powers_le.mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.const_mem_nonZeroDivisors τ fun a ha => htf _ a ha))
  let O := Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T')
  have hmemO : ∀ x : Nu, Er.I.subschemeι (ν x) ∈ Er.EE.basicOpen Er.T' → x ∈ ν ⁻¹ᵁ O := by
    intro x hx
    show ν x ∈ Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T')
    rw [← Scheme.preimage_basicOpen_top]; exact hx
  have hsW : Nu.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op ((ν ≫ Er.I.subschemeι).appTop Er.T') =
      (ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ W.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) := by
    have e : (ν ≫ Er.I.subschemeι ≫ t).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) = (ν ≫ Er.I.subschemeι).appTop Er.T' := by
      rw [hT]; simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_top_eq, e]
  have hφτ : (φ.appLE W.1 (Y.basicOpen g) hg).hom
      (Nu.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op ((ν ≫ Er.I.subschemeι).appTop Er.T')) = τ := by
    have e2 : φ.appTop ((ν ≫ Er.I.subschemeι).appTop Er.T') = fY.appTop Er.T' := by
      rw [← hφ]; simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    calc (φ.appLE W.1 (Y.basicOpen g) hg).hom
          (Nu.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op ((ν ≫ Er.I.subschemeι).appTop Er.T')) =
        (φ.appLE ⊤ (Y.basicOpen g) le_top) ((ν ≫ Er.I.subschemeι).appTop Er.T') := by
          rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
      _ = Y.presheaf.map (homOfLE (le_top : Y.basicOpen g ≤ ⊤)).op (φ.appTop ((ν ≫ Er.I.subschemeι).appTop Er.T')) :=
          rfl
      _ = τ := by rw [e2]
  have hF2z : ∀ z, Er.I.subschemeι (ν (F2 (j z))) ∈ Er.EE.basicOpen Er.T' := by
    intro z
    have h1 : F2 (j z) ∈ Nu.basicOpen
        (Nu.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op ((ν ≫ Er.I.subschemeι).appTop Er.T')) := by
      rw [hF2, Scheme.Hom.comp_apply]
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fromSpec_mem_basicOpen_iff W _ _).mpr fun hmem => ?_
      change algebraMap _ Lr (β (Nu.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op
        ((ν ≫ Er.I.subschemeι).appTop Er.T'))) ∈ z.asIdeal at hmem
      rw [hβ, hsW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.mapRingHom_coaction_of_weight cN W _ _ 1 hW1w, ← hsW, hφτ, LaurentPolynomial.single_eq_C_mul_T, map_mul] at hmem
      have hu : IsUnit (algebraMap _ Lr (LaurentPolynomial.C τ : LaurentPolynomial Γ(Y, Y.basicOpen g)) *
          algebraMap _ Lr (LaurentPolynomial.T 1 : LaurentPolynomial Γ(Y, Y.basicOpen g))) :=
        (IsLocalization.Away.algebraMap_isUnit _).mul ((LaurentPolynomial.isUnit_T 1).map _)
      exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
    rw [Scheme.basicOpen_res] at h1
    have h2 : F2 (j z) ∈ (ν ≫ Er.I.subschemeι) ⁻¹ᵁ Er.EE.basicOpen Er.T' := by
      rw [Scheme.preimage_basicOpen_top]; exact h1.2
    exact h2
  have hr1 : Set.range (j ≫ F1) ⊆ Set.range (ν ⁻¹ᵁ O).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply hmemO
    have e : ((j ≫ F1) ≫ ν ≫ Er.I.subschemeι) z = ((j ≫ F2) ≫ ν ≫ Er.I.subschemeι) z := by
      simp only [Category.assoc, hA]
    change ((j ≫ F1) ≫ ν ≫ Er.I.subschemeι) z ∈ _
    rw [e]; exact hF2z z
  have hr2 : Set.range (j ≫ F2) ⊆ Set.range (ν ⁻¹ᵁ O).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hmemO _ (hF2z z)
  let G1 := IsOpenImmersion.lift (ν ⁻¹ᵁ O).ι (j ≫ F1) hr1
  let G2 := IsOpenImmersion.lift (ν ⁻¹ᵁ O).ι (j ≫ F2) hr2
  have hG1 : G1 ≫ (ν ⁻¹ᵁ O).ι = j ≫ F1 := IsOpenImmersion.lift_fac _ _ _
  have hG2 : G2 ≫ (ν ⁻¹ᵁ O).ι = j ≫ F2 := IsOpenImmersion.lift_fac _ _ _
  have hM : Mono ((ν ⁻¹ᵁ O).ι ≫ ν ≫ Er.I.subschemeι) := by
    rw [← Category.assoc, ← morphismRestrict_ι]; infer_instance
  have hGG : G1 = G2 := by
    rw [← cancel_mono ((ν ⁻¹ᵁ O).ι ≫ ν ≫ Er.I.subschemeι), reassoc_of% hG1, reassoc_of% hG2, hA]
  have hB : j ≫ F1 = j ≫ F2 := by rw [← hG1, ← hG2, hGG]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ext_of_injective _ hinj ν hA' hB

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ActionIdentity
