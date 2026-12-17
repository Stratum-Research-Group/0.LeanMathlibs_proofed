import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.IntegralClosureInPushforward
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.PushforwardInIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.PushforwardEquality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_local_section_off_support {S W : Scheme.{u}} [IsNoetherian S] (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (K : S.IdealSheafData) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K) (y : π.normalization)
    (hy : y ∉ (K.comap π.fromNormalization).support) :
    ∃ (P : Scheme.{u}) (j : P ⟶ π.normalization) (_ : IsOpenImmersion j) (s : P ⟶ W),
      s ≫ π.toNormalization = j ∧ y ∈ Set.range j := by
  obtain ⟨B, b, ν, hb, hνb, hfin, -, -⟩ := hN
  set ι := Scheme.Opens.ι (X := S) K.support.compl
  have hbiso : IsIso (b ∣_ K.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b K hb
  have hsnd : IsIso (pullback.snd b ι) := by
    have e : b ∣_ K.support.compl =
        (pullbackRestrictIsoRestrict b K.support.compl).inv ≫ pullback.snd b ι := rfl
    rw [e] at hbiso
    exact IsIso.of_isIso_comp_left (pullbackRestrictIsoRestrict b K.support.compl).inv
      (pullback.snd b ι)
  have hint : IsFinite (pullback.snd π ι) := by
    subst hνb
    have e : pullback.snd (ν ≫ b) ι = (pullbackRightPullbackFstIso b ι ν).inv ≫
        pullback.snd ν (pullback.fst b ι) ≫ pullback.snd b ι := by
      rw [Iso.eq_inv_comp, pullbackRightPullbackFstIso_hom_snd]
    rw [e]
    infer_instance
  let nP := π.normalizationPullback ι
  let tN := (pullback.snd π ι).toNormalization
  refine ⟨pullback π.fromNormalization ι, pullback.fst _ _, inferInstance,
    inv nP ≫ inv tN ≫ pullback.fst π ι, ?_, ?_⟩
  · have h := π.toNormalization_normalizationPullback_fst ι
    rw [Category.assoc, Category.assoc, ← h]
    simp [nP, tN]
  · rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    have : π.fromNormalization y ∉ K.support := by
      rwa [Scheme.IdealSheafData.support_comap] at hy
    exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.integralClosure_eq_pushforward : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIdealPowerEqIntegralClosure.{u} := by
  intro S W _ _ π _ _ K _ hN d V
  have hπ : π.toNormalization ≫ π.fromNormalization = π := π.toNormalization_fromNormalization
  have hcomp : K.comap π = (K.comap π.fromNormalization).comap π.toNormalization := by
    conv_lhs => rw [← hπ]
    rw [Scheme.IdealSheafData.comap_comp]
  have hN' := hN
  obtain ⟨B, b, ν, hb, hνb, hfin, hW, -⟩ := hN'
  have hprop : IsProper π := by
    have : IsProper b := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
    rw [← hνb]; infer_instance
  have hpg : IsProper π.toNormalization := by
    have : IsProper (π.toNormalization ≫ π.fromNormalization) := by rw [hπ]; exact hprop
    exact IsProper.of_comp (f := π.toNormalization) (g := π.fromNormalization)
  have hval : ValuativeCriterion.Existence π.toNormalization := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) π.toNormalization := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  have hsurj : Function.Surjective π.toNormalization := by
    have hcl : IsClosed (Set.range π.toNormalization) :=
      π.toNormalization.isClosedMap.isClosed_range
    have hd : DenseRange π.toNormalization := π.toNormalization.denseRange
    have hr : Set.range π.toNormalization = Set.univ := by
      rw [← hcl.closure_eq]; exact hd.closure_range
    intro y
    have hy : y ∈ Set.range π.toNormalization := hr ▸ Set.mem_univ y
    exact hy
  have hec := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup hN
  rw [hcomp] at hec ⊢
  ext x
  rw [SetLike.mem_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_idealIntegralClosure_iff]
  exact ⟨fun hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.integralOverIdeal_of_mem_pushforward _ _ d hsurj hval (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_local_section_off_support π K hN) V hx,
    fun hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.mem_pushforward_of_integralOverIdeal _ _ d hW hec V hx⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.PushforwardEquality
