import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.MonomialNormDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorMonomialDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.PushforwardProductIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialNormDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
universe u

variable (Λ : Type u) [CommRing Λ] {mt : ℕ} (t : Fin mt → Λ)

theorem existsLiftsWithEqualIdealNorms_of_factorization [CharZero Λ] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : VarietyProperties Λ) (hM : ModelProperties Λ) (hp : ValuativePointProperties Λ) (hIdealSheafProperties : IdealSheafProperties Λ)
    (hGrad : GradingProperties Λ) (hNI : NormalizationInvariant Λ) (hNormalizedBlowupProperties : NormalizedBlowupProperties Λ) (hTC : RadiusTorsorChartsCover Λ) (hTT : RadiusTorsorRestrictMemSpecOfMemChart Λ)
    (hTG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorIsLogRegular Λ t) (hBC : BlowupBlowupEqBlowupMul Λ) (hPM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.PushforwardProductIdealMonomial Λ t) (hCG : ExtensionByClosure Λ) (hTM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorMonomialFactorization Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ExistsLiftsWithEqualIdealNorms Λ t := by
  intro K K' _ _ _ _ _ _ _ _ j F hsc W Vt Nn Dd r T F' mp hS J' hJ'Q hJ'M w hw u hu hcen hmono
  obtain ⟨w', hw'T, u', hu'T, hresw, hresu, Rw, hRwX, Ru, hRuX, hcw, hcu, hle, hval⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialNormDescent.exists_restrictsTo_pair_eq_on_boundaryMonoid Λ t hB hV hM hp hIdealSheafProperties hGrad hNI hTC hTT hTM K K' j F hsc W Vt Nn Dd r T F' mp hS w hw.2 u hu.2 hcen hmono
  obtain ⟨hW, hVt, hne, hinv, hgood, hr, htors, hisT, hmpI, hmpInv, hmpM⟩ := hS
  obtain ⟨htr, hadj, hX, hπ, -, -, -, -⟩ := id hisT
  have hVtv : IsNormalVariety Vt := hV.openVar K Vt W (hM.var hW).1 hVt hne
  have hpr' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_of_isRadiusTorsorFrame hB hV hVtv (fun R hR => (hgood R hR).2) hisT
  have hTH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W Vt Nn Dd r := ⟨hW, hVt, hne, hinv, hr, htors⟩
  have key : ∀ I, IsCoherentIdeal F'.X I → (∀ R ∈ F'.X, IsMonomialIdealAt (pullback F'.X F'.π) I R) →
      idealNorm F'.X I u' = idealNorm F'.X I w' :=
    fun I hI hIM => idealNorm_eq_of_isMonomialIdealAt_of_le hB hp hV hIdealSheafProperties F'.var hI hRwX hRuX hcw hcu hle (hIM Rw hRwX) hval
  have hmpM' : ∀ R ∈ F'.X, IsMonomialIdealAt (pullback F'.X F'.π) mp R := fun R hR => by
    have h := hmpM R hR
    unfold IsMonomialIdealAt boundaryMonoid at h ⊢
    rw [hIdealSheafProperties.pull_self F'.var F'.idl hR]
    exact h
  have hmpEq := key mp hmpI hmpM'
  have hYvar : IsNormalVariety (normalizedBlowup F'.X mp) := (hNormalizedBlowupProperties.var F'.var hmpI).1
  have hYover : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup F'.X mp) F'.X := (hNormalizedBlowupProperties.var F'.var hmpI).2.1.1
  have hYopen : IsOpenSubspace (normalizedBlowup F'.X mp) (normalizedBlowup F'.X mp) := ⟨subset_rfl, fun R hR => hV.pt hYvar hR⟩
  have hXopen : IsOpenSubspace F'.X F'.X := ⟨subset_rfl, fun R hR => hV.pt F'.var hR⟩
  have hmpQ : F'.IsAdmissibleIdeal F'.X mp := by
    refine ⟨hmpI, hmpInv, fun R hR => ?_⟩
    rw [hIdealSheafProperties.pull_self F'.var F'.idl hR]
    obtain ⟨_, _, T0, _, ⟨f, hfT, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt hXopen hmpI hR
    have hf : f ∈ mp R := by rw [hT]; exact Submodule.subset_span hfT
    exact MonomialIdealLocalization.subset_radicalIn_of_isMonomialIdealAt (hmpM R hR) hf hf0
  have hModY : F'.IsBlowupModel (normalizedBlowup F'.X mp) := ⟨mp, hmpQ, rfl⟩
  obtain ⟨Rw', ⟨hRw'Y, hcw'⟩, -⟩ := hM.centre hModY hw'T
  obtain ⟨Ru', ⟨hRu'Y, hcu'⟩, -⟩ := hM.centre hModY hu'T
  obtain ⟨d, hd⟩ := hBC F'.var hmpI hJ'Q.1
  have hdd := (hd d le_rfl).1
  have hpullmp : IsCoherentIdeal (normalizedBlowup F'.X mp) (pullback F'.X mp) := (hIdealSheafProperties.pull_idl F'.var hYopen hYover hmpI).1
  have hpowI : IsCoherentIdeal (normalizedBlowup F'.X mp) (idealPow (pullback F'.X mp) d) := (hIdealSheafProperties.ops hpullmp hpullmp).2.2.1 d
  have hmulI : IsCoherentIdeal (normalizedBlowup F'.X mp) (idealMul (idealPow (pullback F'.X mp) d) J') := (hIdealSheafProperties.ops hpowI hJ'Q.1).1
  have hJ''I : IsCoherentIdeal F'.X (extendByClosure (normalizedBlowup F'.X mp) (idealMul (idealPow (pullback F'.X mp) d) J')) := (hCG F'.var hYvar hmulI).1
  have hGS : IsGoodOverBase F'.X F'.π F'.X := by
    refine ⟨F'.var, F'.idl, F'.var, fun R hR => ⟨R, hR, RadiusTorsor.dominates_refl R⟩, fun R hR => ?_⟩
    have hg := hTG K j F hsc W Vt Nn Dd r hTH K' T htr hadj (fun R hR => hgood R hR) R (hX ▸ hR)
    unfold IsLogRegular at hg ⊢
    rw [hIdealSheafProperties.pull_self F'.var F'.idl hR, hπ R hR]
    exact hg
  have hJ''M : ∀ R ∈ F'.X, IsMonomialIdealAt (pullback F'.X F'.π) (extendByClosure (normalizedBlowup F'.X mp) (idealMul (idealPow (pullback F'.X mp) d) J')) R :=
    fun R hR => hPM K' F'.X F'.π F'.X mp J' d F'.p F'.p_prime F'.p_nonunit F'.pπ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_of_isRadiusTorsorFrame hsc hisT) hGS hmpI
      hmpM' hJ'Q.1 hJ'M R hR (Or.inl (by
        obtain ⟨g, hg⟩ := hpr' R hR
        exact ⟨g, by rw [hIdealSheafProperties.pull_self F'.var F'.idl hR]; exact hg⟩))
  have nf : ∀ x' : LocalSeminorm Λ K', (∃ R ∈ normalizedBlowup F'.X mp, x'.IsCentredAt R) →
      idealNorm F'.X (extendByClosure (normalizedBlowup F'.X mp) (idealMul (idealPow (pullback F'.X mp) d) J')) x' =
        idealNorm F'.X mp x' ^ d * idealNorm (normalizedBlowup F'.X mp) J' x' := by
    intro x' hx'
    rw [← hp.norm_pull F'.var hYvar hYover hJ''I hx', Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent.idealNorm_congr Λ hdd, (hp.norm_ops hYvar hpowI hJ'Q.1 hx').1,
      (hp.norm_ops hYvar hpullmp hpullmp hx').2.2.1 d, hp.norm_pull F'.var hYvar hYover hmpI hx']
  have hpos : 0 < idealNorm F'.X mp w' := hM.pos (hM.self F').1 hXopen hmpI hmpQ.2.2 hw'T
  refine ⟨w', hw'T, u', hu'T, hresw, hresu, hmpEq, ?_⟩
  have e := key _ hJ''I hJ''M
  rw [nf u' ⟨Ru', hRu'Y, hcu'⟩, nf w' ⟨Rw', hRw'Y, hcw'⟩, hmpEq] at e
  exact mul_left_cancel₀ (pow_ne_zero _ hpos.ne') e

theorem monomialNormDescendsFromSliceTorsor_of_existsLifts (hV : VarietyProperties Λ) (hM : ModelProperties Λ) (hp : ValuativePointProperties Λ) (hNP : ExistsPosNormOfCenter Λ) (hMH : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ExistsMonomialHull Λ t)
    (hLM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ExistsLiftsWithEqualIdealNorms Λ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.MonomialNormDescendsFromSliceTorsor Λ t := by
  intro K K' _ _ _ _ _ _ _ _ j F hsc W Vt Nn Dd r T F' mp hS J' Jbar d hJ'Q hJ'M hJbarQ _hlift hnorm R hR
  obtain ⟨hW, hVt, -, -, hsnc, -⟩ := id hS
  obtain ⟨hWv, -, hMod, hQ, htubeW, -⟩ := hM.var hW
  have hVv : IsNormalVariety Vt := hV.openVar K Vt W hWv hVt ⟨R, hR⟩
  obtain ⟨mh, hmI, hmM, hmon⟩ := hMH K j F hsc W Vt Jbar hW hVt hsnc hJbarQ.1 hJbarQ.2.2
  have hL : ∀ w ∈ F.normSphere ∩ F.tube Vt, idealNorm Vt Jbar w = idealNorm Vt mh w := by
    intro w hw
    obtain ⟨u, hu, hcen, hmono, hJ⟩ := hmon w hw
    obtain ⟨w', hw', u', hu', hrw, hru, hmp, hJ'⟩ :=
      hLM K K' j F hsc W Vt Nn Dd r T F' mp hS J' hJ'Q hJ'M w hw u hu hcen hmono
    rw [← hJ, hnorm w' hw' w hrw, hnorm u' hu' u hru, hmp, hJ']
  refine ⟨Vt, mh, IdealNormsSeparatePoints.isOpenSubspace_self_of_isOpenSubspace hVt, hR, hmI, fun R₁ h => (hmM R₁ h).1, fun w hw => ?_⟩
  obtain ⟨x, hx, cx⟩ := hw.2.2
  have hc : ∃ R ∈ Vt, w.IsCentredAt R := ⟨x, hx, cx⟩
  have hP : IsCoherentIdeal Vt (pullback F.X F.π) := IdealNormsSeparatePoints.isCoherentIdeal_mono hQ.1 hVt.1
  have hOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver Vt F.X := fun R hR => hMod.1 R (hVt.1 hR)
  have q : idealNorm Vt (pullback F.X F.π) w = idealNorm F.X F.π w := hp.norm_pull F.var hVv hOver F.idl hc
  obtain ⟨-, -, -, -, -, hP1, hPiff⟩ := hp.norm_ops hVv hP hP hc
  obtain ⟨-, -, -, -, hJ0, -, hJiff⟩ := hp.norm_ops hVv hJbarQ.1 hJbarQ.1 hc
  obtain ⟨-, -, -, -, hm0, -, hmiff⟩ := hp.norm_ops hVv hmI hmI hc
  by_cases h1 : idealNorm F.X F.π w = 1
  · have h1x : (1 : K) ∈ pullback F.X F.π x := (hPiff x hx cx).1 (q.trans h1)
    obtain ⟨-, n, hn⟩ := hJbarQ.2.2 x hx h1x
    rw [one_pow] at hn
    have hJx : (1 : K) ∈ Jbar x := by
      obtain ⟨S, -, -, -, hSe⟩ := ValuativePointProperties.exists_finite_generators hVv hJbarQ.1 hx
      rw [hSe] at hn ⊢
      unfold spanIn at hn ⊢
      rwa [Submodule.span_eq] at hn
    rw [(hJiff x hx cx).2 hJx, (hmiff x hx cx).2 ((hmM x hx).2 hJx)]
  · have hwX : w ∈ F.tube F.X := by
      rw [← htubeW]; exact ⟨hw.1, hw.2.1, x, hVt.1 hx, cx⟩
    obtain ⟨y, hy, cy⟩ := hwX.2.2
    obtain ⟨f, hf, hfpos⟩ := hNP K j F F.π (hM.self F).2 w hwX y hy cy
    obtain ⟨S, hSf, hSR, ⟨f0, hf0, -⟩, hSeq⟩ := ValuativePointProperties.exists_finite_generators F.var F.idl hy
    have hs0 : 0 < idealNorm F.X F.π w :=
      lt_of_lt_of_le hfpos ((hp.norm F.var hy cy hSf ⟨f0, hf0⟩ hSR hSeq).2 f hf)
    have hs1 : idealNorm F.X F.π w < 1 := lt_of_le_of_ne (q ▸ hP1) h1
    have hlog : Real.log (idealNorm F.X F.π w) < 0 := Real.log_neg hs0 hs1
    have ht : 0 < -1 / Real.log (idealNorm F.X F.π w) := div_pos_of_neg_of_neg (by norm_num) hlog
    obtain ⟨w₁, ⟨hR1, -⟩, hcen1, hpow⟩ := hp.pow w _ ht
    have hw1V : w₁ ∈ F.tube Vt := by
      refine ⟨?_, ?_, x, hx, (hcen1 x).2 cx⟩
      · rw [hR1]; exact hw.1
      · rw [hR1]; exact hw.2.1
    have hw1L : w₁ ∈ F.normSphere := by
      refine ⟨⟨hw1V.1, hw1V.2.1, y, hy, (hcen1 y).2 cy⟩, ?_⟩
      rw [hpow F.X F.π F.var F.idl, Real.rpow_def_of_pos hs0]
      congr 1
      field_simp [hlog.ne]
    have e := hL w₁ ⟨hw1L, hw1V⟩
    rw [hpow Vt Jbar hVv hJbarQ.1, hpow Vt _ hVv hmI] at e
    exact (Real.rpow_left_inj hJ0 hm0 ht.ne').1 e

theorem monomialNormDescendsFromSliceTorsor_of_factorization [CharZero Λ] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hV : VarietyProperties Λ) (hM : ModelProperties Λ) (hp : ValuativePointProperties Λ) (hIdealSheafProperties : IdealSheafProperties Λ)
    (hGrad : GradingProperties Λ) (hNI : NormalizationInvariant Λ) (hNormalizedBlowupProperties : NormalizedBlowupProperties Λ) (hTC : RadiusTorsorChartsCover Λ) (hTT : RadiusTorsorRestrictMemSpecOfMemChart Λ)
    (hTG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorIsLogRegular Λ t) (hBC : BlowupBlowupEqBlowupMul Λ) (hPM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.PushforwardProductIdealMonomial Λ t) (hCG : ExtensionByClosure Λ) (hNP : ExistsPosNormOfCenter Λ)
    (hMH : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ExistsMonomialHull Λ t) (hTM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorMonomialFactorization Λ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.MonomialNormDescendsFromSliceTorsor Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialNormDescent.monomialNormDescendsFromSliceTorsor_of_existsLifts Λ t hV hM hp hNP hMH
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialNormDescent.existsLiftsWithEqualIdealNorms_of_factorization Λ t hB hV hM hp hIdealSheafProperties hGrad hNI hNormalizedBlowupProperties hTC hTT hTG hBC hPM hCG hTM)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialNormDescent
