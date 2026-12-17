import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.ComponentwiseSemistableReduction
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.LocalToGlobalSemistability.StrictSemistableAt
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.ExtensionByZero
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.EffectiveCartierPullbackSplits
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.BlowupSigmaOfComponents
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem globalSemistableBlowup_of_componentwise : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ComponentwiseToGlobalSemistableBlowup.{u} := by
  intro O _ O' _ _ _ _ X₀ f hC
  obtain ⟨hN, m, q, b, W, π, hbot, hle, hbl, hsupp, hss⟩ := hC
  obtain ⟨hcomap, hsplit⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.extensionByZero _ m q b hle
  set a := ⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k) with ha
  have hB : Desingularization.Blowup.IsBlowupAlongIdealSheaf (Sigma.desc fun i => π i ≫ (q i).subschemeι) a :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.blowupSigmaOfComponents_of_effectiveCartierPullbackSplits Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.effectiveCartierPullbackSplits _ m q a W π hbot hsplit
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
  refine ⟨a, ∐ W, Sigma.desc fun i => π i ≫ (q i).subschemeι, U, hU, hB, hsa, ?_, ?_, ?_⟩
  · exact Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hB
  · have h1 := hB.restrict U
    have htop : a.comap U.ι = ⊤ :=
      Desingularization.Blowup.comap_eq_top_of_notMem_support _ _ (fun x hx => hsa _ hx x.2)
    rw [htop] at h1
    exact h1.isIso_of_top
  · rw [Desingularization.SemistableReduction.SemistableCharts.StrictSemistableLocus.isStrictlySemistable_iff_forall_isStrictSemistableAt]
    intro w
    obtain ⟨i, y, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SubschemeLifts.exists_mem_range_sigmaι_base W w
    refine Desingularization.SemistableReduction.SemistableCharts.StrictSemistableLocus.isStrictSemistableAt_of_isOpenImmersion_comp (Sigma.ι W i) _ y ?_
    rw [Sigma.ι_desc_assoc]
    exact hss i y

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
