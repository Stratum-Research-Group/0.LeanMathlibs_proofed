import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PullbackSpanOfDominates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem monomialDirectImage_of_monomialExpansionPersists (hE : MonomialExpansionPersists.{u} p) : MonomialDirectImage.{u} p := by
  intro K _ _ _ F m D V V₁ hGS hBlowupMonomial mm' _ hmono hcos R hR
  obtain ⟨J, hJ, hJm, hJc, rfl⟩ := hBlowupMonomial
  first
    | unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt
    | unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialIdealAt
  apply le_antisymm (α := Set K)
  · intro f hf
    obtain ⟨hfR, hfI⟩ := hf
    obtain ⟨T, -, hTM, hfT, hTc⟩ := hE K F D V J hGS hJ hJm hJc R hR f hfR
    refine Submodule.span_mono ?_ hfT
    intro t ht
    refine ⟨⟨(hTM ht).1, fun R' hR' hRR' => ?_⟩, hTM ht⟩
    have hM := hmono R' hR'
    first
      | unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt at hM
      | unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialIdealAt at hM
    obtain ⟨n, hn⟩ := RadicalPullbackPowers.exists_pow_mem_spanIn_of_pullback_subset_radicalIn p F hGS hR' (hcos R' hR')
    have hn' : ∀ g ∈ pullback F.X F.π R',
        g ^ n ∈ spanIn R' (mm' R' ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R') := by
      intro g hg
      have h1 := hn g hg
      rw [hM, LogBlowupSequence.spanIn_spanIn_of_le le_rfl] at h1
      exact h1
    have hf' : f ∈ spanIn R' (mm' R' ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R') := by
      rw [← hM]
      exact hfI R' hR' hRR'
    have ht' := hTc R' hR' hRR'.1 _ Set.inter_subset_right ⟨n, hn'⟩ hf' ht
    rw [hM]
    exact ht'
  · intro f hf
    change f ∈ Submodule.span R _ at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx.1
    | zero =>
      refine ⟨R.zero_mem, fun R' h1 _ => ?_⟩
      have hM := hmono R' h1
      first
        | unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt at hM
        | unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialIdealAt at hM
      rw [hM]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      refine ⟨R.add_mem hx.1 hy.1, fun R' h1 h2 => ?_⟩
      have hM := hmono R' h1
      first
        | unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt at hM
        | unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialIdealAt at hM
      have hx' := hx.2 R' h1 h2
      have hy' := hy.2 R' h1 h2
      rw [hM] at hx' hy' ⊢
      exact Submodule.add_mem _ hx' hy'
    | smul r x _ hx =>
      refine ⟨R.mul_mem r.2 hx.1, fun R' h1 h2 => ?_⟩
      have hM := hmono R' h1
      first
        | unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt at hM
        | unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonomialIdealAt at hM
      have hx' := hx.2 R' h1 h2
      rw [hM] at hx' ⊢
      have : r • x = (⟨(r : K), h2.1 r.2⟩ : R') • x := rfl
      rw [this]
      exact Submodule.smul_mem _ _ hx'

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
