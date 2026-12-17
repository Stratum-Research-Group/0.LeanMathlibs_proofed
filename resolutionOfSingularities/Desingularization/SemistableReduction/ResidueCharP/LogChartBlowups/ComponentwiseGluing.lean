import Desingularization.SemistableReduction.ResidueCharP.LogChartBlowups.ReductionFromLogCharts
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.LocalToGlobalSemistability.ComponentwiseGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem exists_etale_standardChart_map_of_isOpenImmersion {O' : Type u} [CommRing O'] {W W' : Scheme.{u}} (j : W' ⟶ W) [IsOpenImmersion j]
    (g : W ⟶ Spec (CommRingCat.of O')) (y : W')
    (H : ∃ (V : W'.Opens) (r s : ℕ) (ϖ : O') (h : (V : Scheme.{u}) ⟶ Spec (CommRingCat.of (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s ϖ))),
      y ∈ V ∧ Irreducible ϖ ∧ Etale h ∧
      h ≫ Spec.map (CommRingCat.ofHom (algebraMap O' (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s ϖ))) = V.ι ≫ j ≫ g) :
    ∃ (V : W.Opens) (r s : ℕ) (ϖ : O') (h : (V : Scheme.{u}) ⟶ Spec (CommRingCat.of (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s ϖ))),
      j y ∈ V ∧ Irreducible ϖ ∧ Etale h ∧
      h ≫ Spec.map (CommRingCat.ofHom (algebraMap O' (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s ϖ))) = V.ι ≫ g := by
  obtain ⟨V, r, s, ϖ, h, hy, hϖ, het, hc⟩ := H
  refine ⟨j ''ᵁ V, r, s, ϖ, (j.isoImage V).inv ≫ h, ⟨y, hy, rfl⟩, hϖ, inferInstance, ?_⟩
  rw [Category.assoc, hc, ← Category.assoc V.ι, ← Scheme.Hom.isoImage_hom_ι, Category.assoc,
    Iso.inv_hom_id_assoc]

theorem componentwiseSemistableImpliesSemistableBlowup : ComponentwiseSemistableImpliesSemistableBlowup.{u} := by
  intro O _ O' _ _ _ _ X₀ f hC
  obtain ⟨hN, m, q, b, W, π, hbot, hle, hbl, hsupp, hss, hstd⟩ := hC
  obtain ⟨hcomap, hsplit⟩ := Desingularization.SemistableReduction.RegularSncBlowups.extensionByZero _ m q b hle
  set a := ⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k) with ha
  have hB : Desingularization.Blowup.IsBlowupAlongIdealSheaf (Sigma.desc fun i => π i ≫ (q i).subschemeι) a :=
    Desingularization.SemistableReduction.RegularSncBlowups.blowupSigmaOfComponents_of_effectiveCartierPullbackSplits Desingularization.SemistableReduction.RegularSncBlowups.effectiveCartierPullbackSplits _ m q a W π hbot hsplit
      (fun i => by rw [hcomap i]; exact hbl i)
  let Pc : (Spec (CommRingCat.of O')).Opens :=
    ⟨{IsLocalRing.closedPoint O'}ᶜ, (IsLocalRing.isClosed_singleton_closedPoint O').isOpen_compl⟩
  let U := (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ⁻¹ᵁ Pc
  have hU : ∀ x, x ∈ U ↔ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) x ≠
      IsLocalRing.closedPoint O' := fun x => Iff.rfl
  have hsa : ∀ x ∈ a.support, x ∉ U := by
    intro x hx hxU
    obtain ⟨i, hi⟩ := Desingularization.SemistableReduction.SemistableCharts.StrictSemistableLocus.exists_mem_support_of_iInf_eq_bot q hbot x
    have hr : x ∈ Set.range (q i).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hi
    obtain ⟨y, rfl⟩ := hr
    have hy : y ∈ (a.comap (q i).subschemeι).support := by
      rw [Scheme.IdealSheafData.support_comap]; exact hx
    rw [hcomap i] at hy
    exact (hU _).1 hxU (hsupp i y hy)
  refine ⟨a, ∐ W, Sigma.desc fun i => π i ≫ (q i).subschemeι, U, hU, hB, hsa, ?_, ?_, ?_, ?_⟩
  · exact Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hB
  · have h1 := hB.restrict U
    have htop : a.comap U.ι = ⊤ :=
      Desingularization.Blowup.comap_eq_top_of_notMem_support _ _ (fun x hx => hsa _ hx x.2)
    rw [htop] at h1
    exact h1.isIso_of_top
  · rw [Desingularization.SemistableReduction.SemistableCharts.StrictSemistableLocus.isStrictlySemistable_iff_forall_isStrictSemistableAt]
    intro w
    obtain ⟨i, y, rfl⟩ := Desingularization.SemistableReduction.RegularSncBlowups.SubschemeLifts.exists_mem_range_sigmaι_base W w
    refine Desingularization.SemistableReduction.SemistableCharts.StrictSemistableLocus.isStrictSemistableAt_of_isOpenImmersion_comp (Sigma.ι W i) _ y ?_
    rw [Sigma.ι_desc_assoc]
    exact hss i y
  · intro w
    obtain ⟨i, y, rfl⟩ := Desingularization.SemistableReduction.RegularSncBlowups.SubschemeLifts.exists_mem_range_sigmaι_base W w
    refine exists_etale_standardChart_map_of_isOpenImmersion (Sigma.ι W i) _ y ?_
    rw [Sigma.ι_desc_assoc, Category.assoc]
    exact hstd i y

end Desingularization.SemistableReduction.LevelIdeals
