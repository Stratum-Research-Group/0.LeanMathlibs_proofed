import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueKernel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentPreimageGenerators

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem exists_finite_generators_componentPreimage_of_le {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O)
    {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hMM : IsCoherentIdeal h.FH.X MM) :
    ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
      ∀ R ∈ spec A, componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) R = spanIn R S := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  obtain ⟨Tf, hTff, hTfB, hTf⟩ := exists_finite_generators_blowupCenterIdeal h hA hAW hAO hMM
  obtain ⟨L, hLf, hLA, hLiftImage⟩ := exists_finite_lift_residueImageSet hTff hTfB
  obtain ⟨Gm, hGmk, hGmf, hGm⟩ := hb.fin_span (hb.chart hA).1 (S := residueKernel h A) (fun x hx => hx.1)
  obtain ⟨a0, ha0k, ha0⟩ := exists_ne_zero_mem_residueKernel hA hAO
  have hGm0 : ∃ f ∈ Gm, f ≠ 0 := by
    by_contra hc
    push Not at hc
    have hmem : a0 ∈ spanIn A Gm := by rw [hGm]; exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ha0k
    have hbot : Submodule.span A Gm = ⊥ := Submodule.span_eq_bot.2 hc
    unfold spanIn at hmem
    rw [hbot] at hmem
    exact ha0 (by simpa using hmem)
  have hsubA : L ∪ Gm ⊆ A := Set.union_subset hLA (fun x hx => (hGmk hx).1)
  refine ⟨L ∪ Gm, hLf.union hGmf, hsubA, ?_, ?_⟩
  · obtain ⟨f, hf, hf0⟩ := hGm0
    exact ⟨f, Or.inr hf, hf0⟩
  intro R hRA
  have hAR : A ≤ R := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hRA
  have hsubR : L ∪ Gm ⊆ R := fun x hx => hAR (hsubA hx)
  by_cases hRO : R ≤ h.O
  · obtain ⟨P, hP, hRe⟩ := id hRA
    have hSB : residueSubalgebra h.O h.ρ R ∈ spec (residueSubalgebra h.O h.ρ A) := by
      rw [hRe] at hRO ⊢
      exact MonomialBlowupCenter.residueSubalgebra_localizationAt_mem_spec h.O h.ρ (fun x hx => (h.res.2 x).1 hx) A P hP hRO
    have hjR := hTf _ hSB
    apply Set.Subset.antisymm
    · rintro x ⟨hxR, hx⟩
      have hx' := hx hRO
      rw [hjR, ← hLiftImage] at hx'
      obtain ⟨y, hyL, hyO, hye⟩ := exists_lift_of_mem_spanIn_residueSubalgebra hx'
      have hyR : y ∈ R := CompositeValuationRing.spanIn_subset_of_subset (fun z hz => hAR (hLA hz)) hyL
      have hd0 : h.ρ ⟨x - y, h.O.sub_mem (hRO hxR) hyO⟩ = 0 := by
        have e : (⟨x - y, h.O.sub_mem (hRO hxR) hyO⟩ : h.O) = ⟨x, hRO hxR⟩ - ⟨y, hyO⟩ := rfl
        rw [e, map_sub, hye, sub_self]
      have hdiff : x - y ∈ spanIn R Gm := mem_spanIn_of_residueMap_eq_zero hRA hRO hGm (R.sub_mem hxR hyR) _ hd0
      have e : x = y + (x - y) := by ring
      rw [e]
      exact add_mem (Submodule.span_mono Set.subset_union_left hyL)
        (Submodule.span_mono Set.subset_union_right hdiff)
    · intro x hx
      have hxR : x ∈ R := CompositeValuationRing.spanIn_subset_of_subset hsubR hx
      refine ⟨hxR, fun _ => ?_⟩
      obtain ⟨hxO, hρx⟩ := residueMap_mem_spanIn_residueImageSet (ρ := h.ρ) hRO hsubR hx
      rw [hjR]
      have himg : residueImageSet h.ρ (L ∪ Gm) ⊆ spanIn (residueSubalgebra h.O h.ρ R) Tf := by
        rintro _ ⟨y, hy, rfl⟩
        rcases hy with hy | hy
        · rw [← hLiftImage]
          exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ⟨y, hy, rfl⟩
        · obtain ⟨-, ha, h0⟩ := hGmk hy
          have h0' : h.ρ y = 0 := h0
          rw [h0']
          exact zero_mem (Submodule.span _ _)
      exact CompositeValuationRing.spanIn_subset_spanIn_of_subset himg hρx
  · have hpre : componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) R = R := by
      ext x
      constructor
      · rintro ⟨hx, -⟩
        exact hx
      · intro hx
        exact ⟨hx, fun h' => absurd h' hRO⟩
    rw [hpre]
    have h1 : (1 : K) ∈ spanIn R (L ∪ Gm) := by
      obtain ⟨x, hxR, hxO⟩ := SetLike.not_le_iff_exists.1 hRO
      obtain ⟨a, ha, b, hbA, hbu, rfl⟩ := (hb.spec_iff.1 hRA).2.2 x hxR
      have hbO : b ∈ h.O := hAO hbA
      have hρb : h.ρ ⟨b, hbO⟩ = 0 := by
        by_contra hne
        have hU := CompositeValuationRing.isUnitIn_of_residueMap_ne_zero h.res hne
        apply hxO
        rw [div_eq_mul_inv]
        exact h.O.mul_mem (hAO ha) hU.2.2
      have hbk : b ∈ spanIn R Gm := by
        have hbA' : b ∈ spanIn A Gm := by
          rw [hGm]
          exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ⟨hbA, hbO, hρb⟩
        exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hAR hbA'
      have hm := Submodule.smul_mem (Submodule.span R Gm) (⟨b⁻¹, hbu.2.2⟩ : R) hbk
      rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hbu.2.1] at hm
      exact Submodule.span_mono Set.subset_union_right hm
    apply Set.Subset.antisymm
    · intro x hx
      have hm := Submodule.smul_mem (Submodule.span R (L ∪ Gm)) (⟨x, hx⟩ : R) h1
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at hm
      exact hm
    · exact CompositeValuationRing.spanIn_subset_of_subset hsubR

theorem componentPreimage_eq_spanIn_one_of_not_le {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hAO : ¬ A ≤ h.O) (j : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) :
    ∀ R ∈ spec A, componentPreimage h.O h.ρ j R = spanIn R {1} := by
  intro R hRA
  have hRO : ¬ R ≤ h.O := fun hR => hAO ((NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hRA).trans hR)
  apply Set.Subset.antisymm
  · rintro x ⟨hx, -⟩
    have hm := Submodule.smul_mem (Submodule.span R {(1 : K)}) (⟨x, hx⟩ : R)
      (Submodule.subset_span (Set.mem_singleton 1))
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at hm
    exact hm
  · intro x hx
    exact ⟨CompositeValuationRing.spanIn_subset_of_subset (by simp [R.one_mem]) hx, fun h' => absurd h' hRO⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentPreimageGenerators
