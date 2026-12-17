import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.SimpleNormalCrossingsPreimage
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncOpenImmersionPreimage

theorem SncOpenImmersionPreimage.isInvertibleAt_comap_iff (hGI : IsSncAtIffOfIsIsoStalkMap.{u}) {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (a : X.IdealSheafData)
    (x : U) : IsInvertibleAt (a.comap g) x ↔ IsInvertibleAt a (g.base x) :=
  (hGI U X g x inferInstance).2 a

theorem existsLogResolutionOfRegular_of_integral (hI : ExistsLogResolutionOfRegularIntegral.{u}) (hGI : IsSncAtIffOfIsIsoStalkMap.{u}) : ExistsLogResolutionOfRegular.{u} := by
  intro k _ p _ _ hF X f _ _ _ hreg Bd Z hBd hZ hZB hint hsnc
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  have hdom : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x => by
    have := hreg x
    exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  let ι := {C : Set X // C ∈ irreducibleComponents X}
  have : Finite ι := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let U : ι → X.Opens := fun i => ⟨i.1, isOpen_of_mem_irreducibleComponents_of_isDomain_stalk hdom i.2⟩
  have hUcl : ∀ i, IsClosed (U i : Set X) := fun i => isClosed_of_mem_irreducibleComponents _ i.2
  have hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ U i → x ∉ U j := fun i j hij x hi hj =>
    hij (Subtype.ext (eq_of_mem_irreducibleComponents hdom i.2 j.2 hi hj))
  have hcov : ∀ x : X, ∃ i, x ∈ U i := fun x =>
    ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩
  have hstep : ∀ i, ∃ (a : (U i).toScheme.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ (U i).toScheme),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set (U i).toScheme) ⊆ (U i).ι.base ⁻¹' Z ∧
      (∀ x, IsSimpleNormalCrossingsAt (U i).toScheme ((U i).ι.base ⁻¹' Bd) x → IsInvertibleAt a x) ∧
      ∀ w : W, IsSimpleNormalCrossingsAt W (ρ.base ⁻¹' ((U i).ι.base ⁻¹' Bd)) w := by
    intro i
    have hregU : ∀ x : (U i).toScheme, IsRegularLocalRing ((U i).toScheme.presheaf.stalk x) :=
      fun x => isRegularLocalRing_stalk_of_isOpenImmersion (U i).ι x (hreg _)
    have : IrreducibleSpace (U i).toScheme := Subtype.irreducibleSpace i.2.1
    have : ∀ x : (U i).toScheme, _root_.IsReduced ((U i).toScheme.presheaf.stalk x) := fun x => by
      have := hregU x
      have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain ((U i).toScheme.presheaf.stalk x)
      infer_instance
    have : IsReduced (U i).toScheme := isReduced_of_isReduced_stalk _
    have : IsIntegral (U i).toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
    refine hI k p hF (U i).toScheme ((U i).ι ≫ f) hregU _ _ (hBd.preimage (U i).ι.base.hom.continuous)
      (hZ.preimage (U i).ι.base.hom.continuous) (Set.preimage_mono hZB) ?_ ?_
    · intro h
      obtain ⟨x, hx⟩ := i.2.1.nonempty
      have hsub : (U i : Set X) ⊆ Bd := fun y hy => by
        have hy' : (⟨y, hy⟩ : (U i).toScheme) ∈ (U i).ι.base ⁻¹' Bd := h ▸ Set.mem_univ _
        exact hy'
      have hx' := interior_maximal hsub (U i).isOpen hx
      rw [hint] at hx'
      exact hx'
    · intro x hx
      exact isSimpleNormalCrossingsAt_preimage_of_isOpenImmersion (U i).ι Bd x (hsnc _ hx)
  choose A W' ρ' hbl hsupp hinv hsncW using hstep
  have hcomap : ∀ j, (⨅ i, (A i).map (U i).ι).comap (U j).ι = A j := comap_iInf_map_eq_of_isClosed_of_disjoint U hUcl hdisj A
  refine ⟨⨅ i, (A i).map (U i).ι, Desingularization.Blowup.blowup (⨅ i, (A i).map (U i).ι),
    Desingularization.Blowup.blowup.proj (⨅ i, (A i).map (U i).ι), Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj _, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := hcov x
    exact hsupp j (mem_support_of_mem_support_iInf_map U hUcl hdisj A x hx j hj)
  · intro x hx
    obtain ⟨j, hj⟩ := hcov x
    have h1 := hinv j ⟨x, hj⟩ (isSimpleNormalCrossingsAt_preimage_of_isOpenImmersion (U j).ι Bd ⟨x, hj⟩ hx)
    rw [← hcomap j] at h1
    exact (SncOpenImmersionPreimage.isInvertibleAt_comap_iff hGI (U j).ι _ _).mp h1
  · intro w
    obtain ⟨j, hj⟩ := hcov ((Desingularization.Blowup.blowup.proj (⨅ i, (A i).map (U i).ι)).base w)
    exact isSimpleNormalCrossingsAt_preimage_of_blowup_restrict _ _ (Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj _) (U j) (ρ' j) ((hcomap j).symm ▸ hbl j) Bd
      (hsncW j) w hj

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
