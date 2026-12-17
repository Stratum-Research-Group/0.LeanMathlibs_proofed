import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelSncPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolutionOfCenter
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
universe u

open Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.GlobalDomination in
theorem existsRegularSncBlowupOfNormalization_of_twoBlowups (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (n : ℕ) (hSK : ExistsTwoBlowupsRegularSncContainingSncPoints k n) : ExistsRegularSncBlowupOfNormalization k n := by
  intro K _ _ X₀ _ _ M₀ hNF I₀ htr hnr hgen
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k
  have hId := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k
  have hNb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k
  have hCG : ClosureExtensionOfIdeal k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.closureExtensionOfIdeal k
  have hBC : NormalizedBlowupCompEqBlowupMul k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupCompEqBlowupMul k
  have hRegularNormalIff := stalkRegularNormalIffSubalgebra k
  have hDU := modelPointDominatedUnique k
  have hPL := modelPointIsLocal k
  have hExistsBlowupModel := existsBlowupModel k hDU hPL
  have hNormalizationModel := exists_normalizationModel_of_normalizationFinite k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizationFinite k)
  have hNE := normalizedBlowup_eq_normalizationBlowup k
  have hVM := isVarietyOfIntegrallyClosedStalks k hB
  have hIM := idealSheafIsCoherentIdeal k hB
  have hPS := existsPullbackIdealSheaf k
  have hInitialFrame := existsInitialFrameOfNormalModel k hVM (goodOfRegularOfOneMem_of_sncIffRegularMonomialBoundary k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartProperties.sncIffRegularMonomialBoundary k))
  have hRN := isIntegrallyClosed_of_regularModelPoint k
  have hCC := isCompatibleComp k
  have hIO := notMemSupportOfOneMemIdeal k
  have hI₀ : I₀ ≠ ⊥ := by
    intro h
    exact hgen (by rw [h, Scheme.IdealSheafData.support_bot]; trivial)
  have hcN : IsCompatible M₀ (NormalizationModels.normalizationModel M₀ hNF) (NormalizationModels.normalizationMap X₀) := fun x' a => NormalizationModels.normalizationFunctionFieldHom_stalkToFunctionField_stalkMap M₀ x' a
  have hicN : ∀ x', IsIntegrallyClosed ((NormalizationModels.normalizationModel M₀ hNF).stalkSubalgebra x') := NormalizationModels.isIntegrallyClosed_normalizationModel_stalkSubalgebra M₀ hNF
  have hvarN : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space := hVM K _ (NormalizationModels.normalizationModel M₀ hNF) hicN
  have hdN := NormalizationModels.dominates_normalizationModel_stalkSubalgebra M₀ hNF
  obtain ⟨I1, hI1, hI1e⟩ := hPS K X₀ _ M₀ (NormalizationModels.normalizationModel M₀ hNF) (NormalizationModels.normalizationMap X₀) I₀ hI₀ hcN
  have hI0N : IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space ((NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1) := hIM K _ _ I1 hI1 hvarN
  obtain ⟨S, hS, M, f, -, hc, -, hsp0, hd, hic, hpr0, heq⟩ :=
    NormalizedBlowupModels.exists_normalization_blowup_model hExistsBlowupModel hNormalizationModel hCC hPL hDU (NormalizationModels.normalizationModel M₀ hNF) I1 hI1 ⊥ (fun x hx => by simp at hx)
  have hsp : M.space = normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space ((NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1) := by
    have hloc : ∀ R ∈ (NormalizationModels.normalizationModel M₀ hNF).space, R ∈ spec R := by
      rintro _ ⟨x, rfl⟩; exact hPL K _ _ x
    have hspan : ∀ R ∈ (NormalizationModels.normalizationModel M₀ hNF).space, ∃ T ⊆ (R : Set K), (NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1 R = spanIn R T := by
      rintro _ ⟨x, rfl⟩
      exact ⟨NormalizedBlowupModels.idealGermsInField _ I1 x, NormalizedBlowupModels.idealGermsInField_subset _ I1 x,
        NormalizedBlowupModels.idealOfSheaf_stalkSubalgebra_eq_spanIn _ (fun a b h => NormalizedBlowupModels.eq_of_stalkSubalgebra_eq _ hPL hDU h) I1 x⟩
    rw [hsp0, ← hNE K _ _ hloc hspan]
  have hcS : IsCompatible M₀ M (f ≫ NormalizationModels.normalizationMap X₀) := hCC K X₀ _ S M₀ (NormalizationModels.normalizationModel M₀ hNF) M (NormalizationModels.normalizationMap X₀) f hcN hc
  obtain ⟨I', hI', hI'e⟩ := hPS K X₀ S M₀ M (f ≫ NormalizationModels.normalizationMap X₀) I₀ hI₀ hcS
  have hvarS : IsNormalSeparatedVariety M.space := hVM K S M hic
  have hI'd : IsCoherentIdeal M.space (M.idealOfSheaf I') := hIM K S M I' hI' hvarS
  have hlocS : ∀ x, IsLocalSubalgebra (M.stalkSubalgebra x) := fun x => (hB.spec_iff.mp (hPL K S M x)).1
  have hdS : ∀ x, Dominates (M.stalkSubalgebra x) (M₀.stalkSubalgebra ((NormalizationModels.normalizationMap X₀).base (f.base x))) := fun x =>
    NormalizedBlowupModels.dominates_trans (hdN _) (hd x)
  have hPN : ∀ O, IsLocalSubalgebra O → ∀ y, Dominates O ((NormalizationModels.normalizationModel M₀ hNF).stalkSubalgebra y) →
      pullback M₀.space (M₀.idealOfSheaf I₀) O = spanIn O ((NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1 ((NormalizationModels.normalizationModel M₀ hNF).stalkSubalgebra y)) := by
    intro O hO y hdy
    rw [hI1e y]; exact pullback_eq_spanIn_of_dominates hB hDU hPL M₀ _ _ (hdN y) hO hdy
  have hPS' : ∀ O, IsLocalSubalgebra O → ∀ x, Dominates O (M.stalkSubalgebra x) →
      pullback M₀.space (M₀.idealOfSheaf I₀) O = spanIn O (pullback M₀.space (M₀.idealOfSheaf I₀) (M.stalkSubalgebra x)) := fun O hO x hdx =>
    pullback_eq_spanIn_of_dominates hB hDU hPL M₀ _ M (hdS x) hO hdx
  have hpullS : ∀ O, IsLocalSubalgebra O → ∀ x, Dominates O (M.stalkSubalgebra x) →
      pullback M.space (M.idealOfSheaf I') O = pullback M₀.space (M₀.idealOfSheaf I₀) O := by
    intro O hO x hdx
    rw [NormalizedBlowupModels.pullback_eq_spanIn_of_dominates M hDU (hB.self hO) hdx (M.idealOfSheaf I'), hI'e x, hPS' O hO x hdx]
  have hPNS : ∀ x, pullback (NormalizationModels.normalizationModel M₀ hNF).space ((NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1) (M.stalkSubalgebra x) =
      pullback M₀.space (M₀.idealOfSheaf I₀) (M.stalkSubalgebra x) := by
    intro x
    rw [NormalizedBlowupModels.pullback_eq_spanIn_of_dominates _ hDU (hPL K S M x) (hd x) ((NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1), hPN _ (hlocS x) _ (hd x)]
  have hpr : ∀ x, IsPrincipalAt (M.idealOfSheaf I') (M.stalkSubalgebra x) := by
    intro x
    unfold IsPrincipalAt
    rw [hI'e x, ← hPNS x]
    exact hpr0 x
  have hreg : ∀ x, (1 : K) ∈ M.idealOfSheaf I' (M.stalkSubalgebra x) → IsRegularLocalRing (M.stalkSubalgebra x) := by
    intro x h1
    rw [hI'e x] at h1
    have h0 := NormalizedBlowupModels.one_mem_idealOfSheaf_of_one_mem_pullback M₀ hDU hPL M I₀ (hdS x) h1
    have hx0 : IsRegularLocalRing (X₀.presheaf.stalk ((NormalizationModels.normalizationMap X₀).base (f.base x))) := by
      have := hIO K X₀ M₀ I₀ _ h0
      by_contra hn
      exact this (hnr _ hn)
    have hr0 := (hRegularNormalIff K X₀ M₀ _).1.mp hx0
    have e1 := NormalizationModels.normalizationModel_stalkSubalgebra_eq_of_isIntegrallyClosed M₀ hNF (f.base x) (hRN K X₀ M₀ _ hr0)
    have h1N : (1 : K) ∈ (NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1 ((NormalizationModels.normalizationModel M₀ hNF).stalkSubalgebra (f.base x)) := by
      rw [hI1e]; exact NormalizedBlowupModels.one_mem_pullback_of_one_mem M₀ _ _ (hdN _) h0
    rw [heq x h1N (hicN _), e1]
    exact hr0
  obtain ⟨F, hFX, hFπ, hPP⟩ := hInitialFrame K S M (M.idealOfSheaf I') hic hI'd hpr hreg
  obtain ⟨I, m, hIi, hmi, hvI, hvIm, hIu, hmu, hregW, hsncW, hkeep⟩ := hSK K F hPP htr
  rw [hFX] at hIi hmi hvI hvIm hIu hmu hregW hsncW hkeep
  rw [hFπ] at hIu hmu hsncW hkeep
  have hvar1 := (hNb.var hvarN hI0N).1
  have hov1 := (hNb.var hvarN hI0N).2.1.1
  have hIN : IsCoherentIdeal (normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space ((NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1)) I := hsp ▸ hIi
  obtain ⟨d, hd2⟩ := hBC hvarN hI0N hIN
  obtain ⟨-, hnbl2⟩ := hd2 d le_rfl
  have hpull1 := (hId.pull_idl hvarN (isOpenIn_self hV hvar1) hov1 hI0N).1
  have hmul1 := (hId.ops ((hId.ops hpull1 hpull1).2.2.1 d) hIN).1
  obtain ⟨J2, hJ2def⟩ : ∃ J2, J2 = extendFromOpen (normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space ((NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1))
      (mulIdeal (powIdeal (pullback (NormalizationModels.normalizationModel M₀ hNF).space ((NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1)) d) I) := ⟨_, rfl⟩
  have hJ2 : IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space J2 := hJ2def ▸ (hCG hvarN hvar1 hmul1).1
  rw [← hJ2def] at hnbl2
  have hmN : IsCoherentIdeal (normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J2) m := by rw [hnbl2, ← hsp]; exact hmi
  obtain ⟨d', hd3⟩ := hBC hvarN hJ2 hmN
  obtain ⟨-, hnbl3⟩ := hd3 d' le_rfl
  have hvar2 := (hNb.var hvarN hJ2).1
  have hov2 := (hNb.var hvarN hJ2).2.1.1
  have hpull2 := (hId.pull_idl hvarN (isOpenIn_self hV hvar2) hov2 hJ2).1
  have hmul2 := (hId.ops ((hId.ops hpull2 hpull2).2.2.1 d') hmN).1
  obtain ⟨J3, hJ3def⟩ : ∃ J3, J3 = extendFromOpen (normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J2)
      (mulIdeal (powIdeal (pullback (NormalizationModels.normalizationModel M₀ hNF).space J2) d') m) := ⟨_, rfl⟩
  have hJ3 : IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space J3 := hJ3def ▸ (hCG hvarN hvar2 hmul2).1
  rw [← hJ3def] at hnbl3
  have hfin : normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J3 = normalizedBlowup (normalizedBlowup M.space I) m := by rw [hnbl3, hnbl2, ← hsp]
  have h2u : ∀ R ∈ (NormalizationModels.normalizationModel M₀ hNF).space, (1 : K) ∈ (NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1 R → (1 : K) ∈ J2 R := by
    intro R hR h1
    rw [hJ2def]
    refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
    obtain ⟨hl, R₁, hR₁, hd1⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB hR'
    have h1₁ := one_mem_of_le_of_one_mem hId hvarN hI0N hR hR₁ (le_of_le_of_dominates hB hV hvarN hR hR₁ hl hle hd1) h1
    have hp : (1 : K) ∈ pullback (NormalizationModels.normalizationModel M₀ hNF).space ((NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1) R' :=
      Submodule.subset_span ⟨R₁, hR₁, hd1, h1₁⟩
    rw [← hsp] at hR'
    obtain ⟨x, rfl⟩ := hR'
    have hIx : (1 : K) ∈ I (M.stalkSubalgebra x) := hIu _ ⟨x, rfl⟩ (by rw [hI'e x, ← hPNS x]; exact hp)
    exact one_mem_spanIn_mul_of_one_mem (one_mem_span_pow_of_one_mem hp d) hIx
  have h3u : ∀ R ∈ (NormalizationModels.normalizationModel M₀ hNF).space, (1 : K) ∈ (NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1 R → (1 : K) ∈ J3 R := by
    intro R hR h1
    rw [hJ3def]
    refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
    obtain ⟨hl, R₁, hR₁, hd1⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB hR'
    have h1₁ := one_mem_of_le_of_one_mem hId hvarN hI0N hR hR₁ (le_of_le_of_dominates hB hV hvarN hR hR₁ hl hle hd1) h1
    have hp : (1 : K) ∈ pullback (NormalizationModels.normalizationModel M₀ hNF).space J2 R' :=
      Submodule.subset_span ⟨R₁, hR₁, hd1, h2u R₁ hR₁ h1₁⟩
    have hR'2 : R' ∈ normalizedBlowup M.space I := by rw [hsp, ← hnbl2]; exact hR'
    obtain ⟨-, R'', ⟨x, rfl⟩, hdx⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB hR'2
    obtain ⟨y, rfl⟩ := hR₁
    have hm : (1 : K) ∈ m R' := hmu R' hR'2 (by
      rw [hpullS R' hl x hdx, hPN R' hl y hd1]; exact Submodule.subset_span h1₁)
    exact one_mem_spanIn_mul_of_one_mem (one_mem_span_pow_of_one_mem hp d') hm
  refine ⟨J3, hvarN, hJ3, ?_, ?_, ?_, ?_, ?_⟩
  · intro R' hR'
    rw [hfin] at hR'
    exact hregW R' hR'
  · intro R' hR'
    rw [hfin] at hR'
    obtain ⟨hl, R'', hR'', hd''⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB hR'
    obtain ⟨-, R₀, ⟨x, rfl⟩, hdx⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB hR''
    have e := hpullS R' hl x (NormalizedBlowupModels.dominates_trans hdx hd'')
    have hs := hsncW R' hR'
    unfold IsSimpleNormalCrossingsAt at hs ⊢
    rw [e] at hs
    exact hs
  · intro R' hR'
    rw [hfin] at hR'
    obtain ⟨hl, R'', hR'', hd''⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB hR'
    obtain ⟨-, R₀, ⟨x, rfl⟩, hdx⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB hR''
    have hdom := NormalizedBlowupModels.dominates_trans hdx hd''
    obtain ⟨g, hg⟩ := hpr x
    rw [hI'e x] at hg
    unfold IsPrincipalAt
    exact ⟨g, by rw [hPS' R' hl x hdom, hg, NormalizedBlowupModels.spanIn_spanIn_of_le hdom.1]⟩
  · intro R hR h1
    obtain ⟨y, rfl⟩ := hR
    rw [← hI1e y] at h1
    exact h3u _ ⟨y, rfl⟩ h1
  · intro x hxr hxp hxs
    have hfsurj : ∀ y : X₀, ∃ y' : NormalizationModels.normalization X₀, (NormalizationModels.normalizationMap X₀).base y' = y := by
      have := NormalizationModels.isFinite_normalizationMap M₀ hNF
      have hcl : IsClosed (Set.range (NormalizationModels.normalizationMap X₀).base) := (NormalizationModels.normalizationMap X₀).isClosedMap.isClosed_range
      intro y
      exact ((genericPoint_spec X₀).specializes (Set.mem_univ y)).mem_closed hcl
        ⟨genericPoint _, NormalizationModels.normalizationMap_genericPoint⟩
    obtain ⟨x', hx'⟩ := hfsurj x
    have hr0 := (hRegularNormalIff K X₀ M₀ x).1.mp hxr
    have e1 : (NormalizationModels.normalizationModel M₀ hNF).stalkSubalgebra x' = M₀.stalkSubalgebra x := by
      rw [NormalizationModels.normalizationModel_stalkSubalgebra_eq_of_isIntegrallyClosed M₀ hNF x' (by rw [hx']; exact hRN K X₀ M₀ _ hr0), hx']
    obtain ⟨g, hg⟩ := hxp
    have hpx : pullback M₀.space (M₀.idealOfSheaf I₀) (M₀.stalkSubalgebra x) = M₀.idealOfSheaf I₀ (M₀.stalkSubalgebra x) := by
      rw [NormalizedBlowupModels.pullback_eq_spanIn_of_dominates M₀ hDU (hPL K X₀ M₀ x) (NormalizedBlowupModels.dominates_refl _), hg, NormalizedBlowupModels.spanIn_spanIn_of_le le_rfl]
    have hRN' : M₀.stalkSubalgebra x ∈ (NormalizationModels.normalizationModel M₀ hNF).space := ⟨x', e1⟩
    have hprN : IsPrincipalAt ((NormalizationModels.normalizationModel M₀ hNF).idealOfSheaf I1) (M₀.stalkSubalgebra x) := by
      refine ⟨g, ?_⟩
      rw [← e1, hI1e x', e1, hpx, hg]
    have hRS : M₀.stalkSubalgebra x ∈ M.space := by
      rw [hsp]; exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.mem_normalizedBlowup_iff_isPrincipalAt hB hV hId hvarN hI0N hRN').2 hprN
    obtain ⟨s, hs⟩ := hRS
    have hsnc : IsSimpleNormalCrossingsAt (M.idealOfSheaf I') (M₀.stalkSubalgebra x) := by
      unfold IsSimpleNormalCrossingsAt
      rw [← hs, hI'e s, hs, hpx]
      exact hxs
    rw [hfin]
    exact hkeep _ ⟨s, hs⟩ hsnc

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
