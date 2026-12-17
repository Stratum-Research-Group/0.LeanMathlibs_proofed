import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ReducedDivisorIdealPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryMonomialGeneration

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (m : ℕ)

theorem existsQuotientLevelData (hV4 : NormalizedBlowupProperties.ExistsLogBlowupPrincipalizingMonomialIdeals.{u} p) (hDI : ReducedDivisorIdealIsPrincipal.{u} p) : NormalizedBlowupProperties.ExistsQuotientLevelData.{u} p m := by
  classical
  intro c Vs0 Vs1 V0a Ja f1 Wb Vb f3
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hP := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hOV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.openSubsetIsVariety.{u} p
  have hPQ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.pullbackIsQIdeal.{u} p
  have ml := f1.2.2.2.1
  have hsep := f1.2.2.2.2.1
  have hV0W := f1.2.2.2.2.2.2.2.1
  have hV0snc := f1.2.2.2.2.2.2.2.2.1
  have hNear3 := f1.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hWbm, hWbov, hVbW, hlogN, hVNsub, hD1Vb, hπVb, hdich⟩ := f3
  set Wa := normalizedBlowup c.F.X Ja with hWadef
  have hWam : c.F.IsBlowupModel Wa := ⟨Ja, ml.1, rfl⟩
  have hWav : IsNormalVariety Wa := (hM.var hWam).1
  have hWao : IsOpenSubspace Wa Wa := ComponentHypersurface.isOpenSubspace_self hWav
  have hXv := c.F.var
  have hXo : IsOpenSubspace c.F.X c.F.X := ComponentHypersurface.isOpenSubspace_self hXv
  have hOvX : LiesOver Wa c.F.X := (hM.var hWam).2.2.1.1
  have hWbv : IsNormalVariety Wb := (hM.var hWbm).1
  set N := levelOpen c.F V0a c.a c.b c.r c.n₂ with hNdef
  have hNV : IsOpenSubspace N V0a := ComponentHypersurface.isOpenSubspace_levelOpen p c.F c.qa c.qb hWam hV0W c.r c.n₂
  have hNW : IsOpenSubspace N Wa := ComponentHypersurface.isOpenSubspace_trans hNV hV0W
  have hπWa : IsCoherentIdeal Wa (pullback c.F.X c.F.π) := (hM.var hWam).2.2.2.1.1
  have hone : IsCoherentIdeal Wa unitIdeal := (hI.ops hπWa hπWa).2.2.2.2
  have hIDidl : IsCoherentIdeal Wa (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (c.D 0)) := by
    let Dfam : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K := fun O =>
      if O ∈ c.D 0 then Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} else unitIdeal
    have hfin : (c.D 0).Finite := (c.dd.1 0).1
    let L := hfin.toFinset.toList
    have hL : ∀ O, O ∈ L ↔ O ∈ c.D 0 := fun O => by simp [L]
    have hLnd : L.Nodup := Finset.nodup_toList _
    have hDfam : ∀ O, IsCoherentIdeal Wa (Dfam O) := by
      intro O
      by_cases hO : O ∈ c.D 0
      · have e : Dfam O = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} := if_pos hO
        rw [e]
        obtain ⟨hOX, hdvr, hO1⟩ := (c.dd.1 0).2 O hO
        have hOW : O ∈ Wa := (((hM.var hWam).2.2.2.2.2 O).2 ⟨hOX, hO1⟩).1
        have hOt : O ≠ ⊤ := by
          obtain ⟨x, hx⟩ := hdvr.2.2
          intro ht; exact hx (ht ▸ Algebra.mem_top)
        exact SeparatingIdeal.isCoherentIdeal_divisorIdeal_singleton hI hWav hOW hOt
      · have e : Dfam O = unitIdeal := if_neg hO
        rw [e]; exact hone
    have ha_D : ∀ R O, ¬ R ≤ O → Dfam O R = (R : Set c.K) := by
      intro R O hRO
      by_cases hO : O ∈ c.D 0
      · have e : Dfam O = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} := if_pos hO
        rw [e]; ext x
        refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun O' hO' h => ?_⟩⟩
        obtain rfl := Set.mem_singleton_iff.1 hO'
        exact absurd h hRO
      · have e : Dfam O = unitIdeal := if_neg hO
        rw [e]; rfl
    have hsepL : ∀ R ∈ Wa, ∀ O ∈ L, ∀ O' ∈ L, O ≠ O' → ¬ (R ≤ O ∧ R ≤ O') :=
      fun R hR O hO O' hO' hne => hsep R hR O ((hL O).1 hO) O' ((hL O').1 hO') hne
    have hIDeq : ∀ R ∈ Wa, ComponentHypersurface.listProdIdeal Dfam L R = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (c.D 0) R := by
      intro R hR
      rw [ComponentHypersurface.listProdIdeal_eq_inter_of_separated Dfam R (ha_D R)
        (fun O => ⟨(hI.at_pt hWao (hDfam O) hR).2.1, (hI.at_pt hWao (hDfam O) hR).1⟩) L hLnd (hsepL R hR)]
      ext x
      constructor
      · rintro ⟨hx, hall⟩
        refine ⟨hx, fun O hO hRO => ?_⟩
        have h1 := hall O ((hL O).2 hO)
        have e : Dfam O = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} := if_pos hO
        rw [e] at h1
        exact h1.2 O rfl hRO
      · rintro ⟨hx, hall⟩
        refine ⟨hx, fun O hO => ?_⟩
        have e : Dfam O = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} := if_pos ((hL O).1 hO)
        rw [e]
        refine ⟨hx, fun O' hO' hRO' => ?_⟩
        obtain rfl := Set.mem_singleton_iff.1 hO'
        exact hall O' ((hL O').1 hO) hRO'
    exact ComponentHypersurface.isCoherentIdeal_congr (ComponentHypersurface.isCoherentIdeal_listProdIdeal hI Dfam hone L (fun O _ => hDfam O)) hIDeq
  obtain ⟨ν₀, hν₀⟩ := NormalizedBlowupProperties.normSublevelSet_subset_tube p c.K c.F c.okF c.D c.dd c.sat Wa Wb Vb hWam hWbm hWbov hVbW hD1Vb
  set cI : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K :=
    idealAdd (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (c.D 0)) (idealPow (pullback c.F.X c.F.π) (ν₀ + 2)) with hcIdef
  have hππ : IsCosupportedIn Wa (pullback c.F.X c.F.π) (pullback c.F.X c.F.π) := (hM.var hWam).2.2.2.1.2.2
  have hpowπ : IsCoherentIdeal Wa (idealPow (pullback c.F.X c.F.π) (ν₀ + 2)) := (hI.ops hπWa hπWa).2.2.1 _
  have hpowcos : IsCosupportedIn Wa (idealPow (pullback c.F.X c.F.π) (ν₀ + 2)) (pullback c.F.X c.F.π) :=
    (hI.ops_cos hWao hπWa hπWa hππ).2.2.2.1 _
  have hcI : IsCoherentIdeal Wa cI := (hI.ops hIDidl hpowπ).2.1
  have hcIcos : IsCosupportedIn Wa cI (pullback c.F.X c.F.π) := (hI.ops_cos hWao hpowπ hIDidl hpowcos).2.2.1
  obtain ⟨a', b', qa', qb', hnorm, hprinc⟩ :=
    exists_isAdmissibleIdeal_levelQuotient p c.K c.F c.okF Wa hWam c.a c.b cI c.qa c.qb hcI hcIcos c.r c.n₃ (ν₀ + 1) c.hr
  have qπX : c.F.IsAdmissibleIdeal c.F.X c.F.π := (hM.self c.F).2
  obtain ⟨a₂, b₂, qa₂, qb₂, hnorm₂, -⟩ :=
    NormalizedBlowupProperties.existsMinQuotientAdmissibleIdeals p c.K c.F c.okF Wa hWam c.F.π c.F.π cI qπX qπX hcI hcIcos 1 0 ν₀ one_pos
  have qA : c.F.IsAdmissibleIdeal Wa (pullback c.F.X c.a) := hPQ c.K 0 c.F Wa Wa c.a hWam hWao c.qa
  have qB : c.F.IsAdmissibleIdeal Wa (pullback c.F.X c.b) := hPQ c.K 0 c.F Wa Wa c.b hWam hWao c.qb
  have qπ : c.F.IsAdmissibleIdeal Wa (pullback c.F.X c.F.π) := (hM.var hWam).2.2.2.1
  have qC : c.F.IsAdmissibleIdeal Wa cI := ⟨hcI, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters.isHomogeneousIdeal_zero c.F.G hcI, hcIcos⟩
  have qmul : ∀ {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K}, c.F.IsAdmissibleIdeal Wa I → c.F.IsAdmissibleIdeal Wa J → c.F.IsAdmissibleIdeal Wa (idealMul I J) :=
    fun h1 h2 => (hM.qops hWam hWao h1 h2).1
  have qadd : ∀ {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K}, c.F.IsAdmissibleIdeal Wa I → c.F.IsAdmissibleIdeal Wa J → c.F.IsAdmissibleIdeal Wa (idealAdd I J) :=
    fun h1 h2 => (hM.qops hWam hWao h1 h2).2.1
  have qpow : ∀ {I : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K}, c.F.IsAdmissibleIdeal Wa I → ∀ n, c.F.IsAdmissibleIdeal Wa (idealPow I n) :=
    fun h n => (hM.qops hWam hWao h h).2.2.1 n
  have qNum : c.F.IsAdmissibleIdeal Wa (NormalizedBlowupProperties.levelQuotientNum c.F.X c.a cI c.r) := qmul (qpow qA c.r) (qpow qC c.r)
  have qDen : c.F.IsAdmissibleIdeal Wa (NormalizedBlowupProperties.levelQuotientDen c.F.X c.F.π c.a c.b cI c.r (ν₀ + 1) c.n₃) :=
    qadd (qmul (qpow qA c.r) (qpow qπ (c.r * (ν₀ + 1)))) (qmul (qpow qC c.r) (qmul (qpow qB c.r) (qpow qπ c.n₃)))
  have hOvbWa : LiesOver Vb Wa := fun R hR => hWbov R (hVbW.1 hR)
  have hVbo : IsOpenSubspace Vb Vb := ComponentHypersurface.isOpenSubspace_self_of_isOpenSubspace hVbW
  have hc₁ := hI.pull_idl hWav hVbo hOvbWa qNum.1
  have hc₂ := hI.pull_idl hWav hVbo hOvbWa qDen.1
  have hlocVb : ∀ R ∈ Vb, IsLocalSubalgebra R := fun R hR => PrincipalityTransfer.isLocalSubalgebra_of_mem_of_isNormalVariety hB hWbv (hVbW.1 hR)
  have hpullπ : ∀ R ∈ Vb, pullback Wa (pullback c.F.X c.F.π) R = pullback c.F.X c.F.π R := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hOvbWa R hR
    exact hI.pull_pull hXv hWav hOvX (hlocVb R hR) ⟨R₀, hR₀, hd⟩
  have hcos₁ : IsCosupportedIn Vb (pullback Wa (NormalizedBlowupProperties.levelQuotientNum c.F.X c.a cI c.r)) (pullback c.F.X c.F.π) := by
    intro R hR; rw [← hpullπ R hR]; exact hc₁.2.1 _ qNum.2.2 R hR
  have hcos₂ : IsCosupportedIn Vb (pullback Wa (NormalizedBlowupProperties.levelQuotientDen c.F.X c.F.π c.a c.b cI c.r (ν₀ + 1) c.n₃)) (pullback c.F.X c.F.π) := by
    intro R hR; rw [← hpullπ R hR]; exact hc₂.2.1 _ qDen.2.2 R hR
  have hNsnc : ∀ R ∈ N, (1 : c.K) ∉ pullback c.F.X c.F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback c.F.X c.F.π) c.D R :=
    fun R hR _ => (hV0snc R (hNV.1 hR)).1.1
  have hNπ : ∀ R ∈ N, IsPrincipalAt (pullback c.F.X c.F.π) R := fun R hR => (hV0snc R (hNV.1 hR)).1.2
  have hmono : ∀ R ∈ Vb, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback c.F.X c.F.π) c.D (pullback Wa (NormalizedBlowupProperties.levelQuotientNum c.F.X c.a cI c.r)) R ∧
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback c.F.X c.F.π) c.D
        (pullback Wa (NormalizedBlowupProperties.levelQuotientDen c.F.X c.F.π c.a c.b cI c.r (ν₀ + 1) c.n₃)) R := by
    intro R hR
    obtain ⟨R₀, hR₀, hd₀⟩ := hOvbWa R hR
    obtain ⟨R₁, hR₁, hd₁⟩ := hOvX R₀ hR₀
    have hdX : Dominates R R₁ := dominates_trans hd₀ hd₁
    have hlocR := hlocVb R hR
    have hlocR₀ : IsLocalSubalgebra R₀ := PrincipalityTransfer.isLocalSubalgebra_of_mem_of_isNormalVariety hB hWav hR₀
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, ⟨ϖ, hϖ⟩, -⟩ := c.prX R₁ hR₁
    obtain ⟨hα0, hαR⟩ := ne_zero_and_mem_of_eq_spanIn_singleton hI hXo c.qa.1 hR₁ hα
    obtain ⟨hβ0, hβR⟩ := ne_zero_and_mem_of_eq_spanIn_singleton hI hXo c.qb.1 hR₁ hβ
    obtain ⟨hϖ0, hϖR⟩ := ne_zero_and_mem_of_eq_spanIn_singleton hI hXo c.F.idl hR₁ hϖ
    have pX : ∀ {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K} {x : c.K}, J R₁ = spanIn R₁ {x} → pullback c.F.X J R₀ = spanIn R₀ {x} :=
      fun e => by rw [hI.pull_at hXv hR₁ hlocR₀ hd₁, e, ComponentHypersurface.spanIn_spanIn_of_le hd₁.1]
    have hπR : pullback c.F.X c.F.π R = spanIn R {ϖ} := by
      rw [hI.pull_at hXv hR₁ hlocR hdX, hϖ, ComponentHypersurface.spanIn_spanIn_of_le hdX.1]
    set Bd : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback c.F.X c.F.π) c.D with hBd
    have hBdπ : Bd R ⊆ spanIn R {ϖ} := by
      rw [← hπR]; exact boundaryIdealWithDivisors_subset (pullback c.F.X c.F.π) c.D R _ rfl
    have hup : ∀ {x : c.K}, x ∈ R₁ → spanIn R₁ {x} ⊆ spanIn R {x} := fun _ y hy => by
      rw [← ComponentHypersurface.spanIn_spanIn_of_le hdX.1]; exact Submodule.subset_span hy
    have mϖ : ϖ ∈ boundaryMonoid Bd R := ⟨hdX.1 hϖR, hϖ0, hBdπ.trans (spanIn_subset_radicalIn_of_pow_mem (n := 1) (hdX.1 hϖR)
      (by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton ϖ)))⟩
    have mcos : ∀ {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K} {x : c.K}, c.F.IsAdmissibleIdeal c.F.X J → J R₁ = spanIn R₁ {x} → x ≠ 0 →
        x ∈ R₁ → x ∈ boundaryMonoid Bd R := by
      intro J x hJ e hx0 hxR
      have hϖJ : ϖ ∈ pullback c.F.X c.F.π R₁ := by
        rw [hI.pull_self hXv c.F.idl hR₁, hϖ]; exact Submodule.subset_span (Set.mem_singleton ϖ)
      obtain ⟨-, n, hn⟩ := hJ.2.2 R₁ hR₁ hϖJ
      rw [e, spanIn_spanIn] at hn
      exact ⟨hdX.1 hxR, hx0, hBdπ.trans (spanIn_subset_radicalIn_of_pow_mem (hdX.1 hϖR) (hup hxR hn))⟩
    have mα := mcos c.qa hα hα0 hαR
    have mβ := mcos c.qb hβ hβ0 hβR
    obtain ⟨g, hgR₀, hg0, hIDg, hgup⟩ :=
      hDI c.K c.F c.okF c.D c.dd Wa hWam (fun R' hR' => (ml.2 R' hR').1) hsep R₀ hR₀
    have mg : g ∈ boundaryMonoid Bd R := ⟨hd₀.1 hgR₀, hg0, hgup Wb hWbm R (hVbW.1 hR) hd₀⟩
    have m1 : (1 : c.K) ∈ boundaryMonoid Bd R := one_mem_boundaryMonoid_of_mem mϖ
    have pgA : IsGeneratedByBoundaryMonomials Bd R₀ R (pullback c.F.X c.a) := ⟨{α}, Set.singleton_subset_iff.2 mα, pX hα⟩
    have pgB : IsGeneratedByBoundaryMonomials Bd R₀ R (pullback c.F.X c.b) := ⟨{β}, Set.singleton_subset_iff.2 mβ, pX hβ⟩
    have pgπ : IsGeneratedByBoundaryMonomials Bd R₀ R (pullback c.F.X c.F.π) := ⟨{ϖ}, Set.singleton_subset_iff.2 mϖ, pX hϖ⟩
    have pgD : IsGeneratedByBoundaryMonomials Bd R₀ R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (c.D 0)) := ⟨{g}, Set.singleton_subset_iff.2 mg, hIDg⟩
    have pgC : IsGeneratedByBoundaryMonomials Bd R₀ R cI := isGeneratedByBoundaryMonomials_idealAdd pgD (isGeneratedByBoundaryMonomials_idealPow m1 pgπ _)
    have pgNum : IsGeneratedByBoundaryMonomials Bd R₀ R (NormalizedBlowupProperties.levelQuotientNum c.F.X c.a cI c.r) := isGeneratedByBoundaryMonomials_idealMul (isGeneratedByBoundaryMonomials_idealPow m1 pgA _) (isGeneratedByBoundaryMonomials_idealPow m1 pgC _)
    have pgDen : IsGeneratedByBoundaryMonomials Bd R₀ R (NormalizedBlowupProperties.levelQuotientDen c.F.X c.F.π c.a c.b cI c.r (ν₀ + 1) c.n₃) :=
      isGeneratedByBoundaryMonomials_idealAdd (isGeneratedByBoundaryMonomials_idealMul (isGeneratedByBoundaryMonomials_idealPow m1 pgA _) (isGeneratedByBoundaryMonomials_idealPow m1 pgπ _))
        (isGeneratedByBoundaryMonomials_idealMul (isGeneratedByBoundaryMonomials_idealPow m1 pgC _) (isGeneratedByBoundaryMonomials_idealMul (isGeneratedByBoundaryMonomials_idealPow m1 pgB _) (isGeneratedByBoundaryMonomials_idealPow m1 pgπ _)))
    have fin : ∀ {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K}, IsGeneratedByBoundaryMonomials Bd R₀ R J →
        Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback c.F.X c.F.π) c.D (pullback Wa J) R := by
      intro J hJ
      obtain ⟨T, hT, e⟩ := hJ
      exact isMonomialIdealAt_of_eq_spanIn hT (by rw [hI.pull_at hWav hR₀ hlocR hd₀, e, ComponentHypersurface.spanIn_spanIn_of_le hd₀.1])
    exact ⟨fin pgNum, fin pgDen⟩
  obtain ⟨V'', hlog'', hsnc'', hpr'', W'', hW''m, hV''W''⟩ :=
    hV4 c.K c.F c.okF c.D c.dd Wa N Wb Vb _ _ hWam hNW hNsnc hNπ hlogN hWbm hVbW hπVb hdich hc₁.1 hc₂.1 hmono
      hcos₁ hcos₂
  have hlocV'' : ∀ R ∈ V'', IsLocalSubalgebra R := fun R hR => PrincipalityTransfer.isLocalSubalgebra_of_mem_of_isNormalVariety hB (hM.var hW''m).1 (hV''W''.1 hR)
  have hdomV'' : ∀ R ∈ V'', ∃ R₁ ∈ Vb, Dominates R R₁ := by
    obtain ⟨J'', -, -, -, hV''eq⟩ := hlog''
    intro R hR
    rw [hV''eq] at hR
    obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR
    exact ⟨R₁, hR₁, hd⟩
  have hnn : ∀ (W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (w : LocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K), 0 ≤ idealNorm W J w :=
    fun W J w => Real.sSup_nonneg (fun t ⟨_, _, _, f, _, ht⟩ => ht ▸ w.nonneg f)
  have hXm : c.F.IsBlowupModel c.F.X := (hM.self c.F).1
  have hbpos : ∀ w ∈ c.F.normSphere, 0 < idealNorm c.F.X c.b w := fun w hw => hM.pos hXm hXo c.qb.1 c.qb.2.2 hw.1
  have hx₃ : 0 < Real.exp (-((c.n₃ : ℝ) / c.r)) := Real.exp_pos _
  have hcIn : ∀ w ∈ c.F.normSphere, idealNorm Wa cI w =
      max (idealNorm Wa (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (c.D 0)) w) (Real.exp (-1) ^ (ν₀ + 2)) := by
    intro w hw
    have hcen : ∃ R ∈ Wa, w.IsCentredAt R := by
      obtain ⟨R, ⟨hRW, hcR⟩, -⟩ := hM.centre hWam hw.1
      exact ⟨R, hRW, hcR⟩
    rw [hcIdef, (hP.norm_ops hWav hIDidl hpowπ hcen).2.1, (hP.norm_ops hWav hπWa hπWa hcen).2.2.1,
      hP.norm_pull hXv hWav hOvX c.F.idl hcen, hw.2]
  have e1 : Real.exp (-(((1 : ℚ)) : ℝ)) = Real.exp (-1) := by norm_num
  have e0 : Real.exp (-(((0 : ℚ)) : ℝ)) = 1 := by norm_num
  refine ⟨a', b', W'', V'', 1, qa', qb', one_pos, ⟨hW''m, hV''W'', hsnc'', fun R hR => (hpr'' R hR).1, ?_⟩, ?_, hlog'', ?_, ?_⟩
  · obtain ⟨-, O₁, hO₁, hK3O₁, hO₁t⟩ := hNear3
    letI := c.F.topology
    have hcosπ : ∀ {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K}, c.F.IsAdmissibleIdeal c.F.X J → IsCosupportedIn c.F.X J c.F.π := fun hJ R hR => by
      rw [← hI.pull_self hXv c.F.idl hR]; exact hJ.2.2 R hR
    have hcont : ∀ {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K}, c.F.IsAdmissibleIdeal c.F.X J → Continuous (idealNorm c.F.X J) :=
      fun hJ => continuous_iInf_dom (i := ⟨_, hJ.1, hcosπ hJ⟩) continuous_induced_dom
    have hT2 : c.F.tube V'' ∩ c.F.normSphere = c.F.tube Vb ∩ c.F.normSphere := NormalizedBlowupProperties.tubeLogBlowupEq p c.K c.F c.D c.okF Wb Vb V'' hWbm hVbW hlog''
    have hT1 := NormalizedBlowupProperties.tubeLogBlowupEq p c.K c.F c.D c.okF Wa N _ hWam hNW hlogN
    have htmono : ∀ {A B : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K}, A ⊆ B → c.F.tube A ⊆ c.F.tube B :=
      fun hAB w ⟨h1, h2, R, hR, hc⟩ => ⟨h1, h2, R, hAB hR, hc⟩
    have hVb_to : ∀ w, w ∈ c.F.tube Vb → w ∈ c.F.normSphere → w ∈ c.F.tube V'' := fun w h hL => by
      have : w ∈ c.F.tube V'' ∩ c.F.normSphere := by rw [hT2]; exact ⟨h, hL⟩
      exact this.1
    refine ⟨fun w hw => hw.1, O₁ ∪ {w | idealNorm c.F.X a₂ w < idealNorm c.F.X b₂ w},
      hO₁.union (isOpen_lt (hcont qa₂) (hcont qb₂)), ?_, ?_⟩
    · rintro w ⟨hwL, hw⟩
      obtain ⟨hb'pos, ha'eq⟩ := hnorm w hwL
      rw [e0, one_mul, ha'eq] at hw
      rcases le_one_or_le_one_of_min_pow_mul_le hw c.hr (div_nonneg (hnn _ _ _) (mul_pos hx₃ (hbpos w hwL)).le)
        (div_nonneg (hnn _ _ _) (Real.exp_pos _).le) hb'pos with hA | hB
      · left
        exact hK3O₁ ⟨hwL, (div_le_one (mul_pos hx₃ (hbpos w hwL))).1 hA⟩
      · right
        show idealNorm c.F.X a₂ w < idealNorm c.F.X b₂ w
        obtain ⟨hb₂pos, ha₂eq⟩ := hnorm₂ w hwL
        rw [ha₂eq, pow_one]
        apply mul_lt_of_lt_one_left hb₂pos
        apply min_lt_of_right_lt
        rw [div_lt_one (Real.exp_pos _)]
        refine lt_of_le_of_lt ((div_le_one (Real.exp_pos _)).1 hB) ?_
        rw [Real.exp_lt_exp]; push_cast; linarith
    · rintro w ⟨hwO | hwO, hwL⟩
      · have h1 : w ∈ c.F.tube N := hO₁t ⟨hwO, hwL⟩
        have h2 : w ∈ c.F.tube {R' ∈ Wb | ∃ T ∈ N, Dominates R' T} ∩ c.F.normSphere := by rw [hT1]; exact ⟨h1, hwL⟩
        exact hVb_to w (htmono hVNsub h2.1) hwL
      · obtain ⟨hb₂pos, ha₂eq⟩ := hnorm₂ w hwL
        have hwO' : idealNorm c.F.X a₂ w < idealNorm c.F.X b₂ w := hwO
        rw [ha₂eq, pow_one] at hwO'
        have hm := (mul_lt_iff_lt_one_left hb₂pos).1 hwO'
        have hfirst : idealNorm c.F.X c.F.π w / (Real.exp (-(((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) * idealNorm c.F.X c.F.π w)
            = 1 := by
          rw [hwL.2]; simp [Real.exp_ne_zero]
        rw [hfirst] at hm
        have hY : idealNorm Wa cI w / Real.exp (-(ν₀ : ℝ)) < 1 := by
          rcases min_lt_iff.1 hm with h | h
          · exact absurd h (lt_irrefl 1)
          · exact h
        have hc : idealNorm Wa cI w < Real.exp (-(ν₀ : ℝ)) := (div_lt_one (Real.exp_pos _)).1 hY
        have h3 : max (idealNorm Wa (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (c.D 0)) w) (Real.exp (-1) ^ (ν₀ + 2)) ≤
            Real.exp (-(ν₀ : ℝ)) := by
          rw [← hcIn w hwL]; exact hc.le
        have hID : idealNorm Wa (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (c.D 0)) w ≤ Real.exp (1 - (ν₀ : ℝ)) := by
          refine le_trans (le_max_left _ _) (le_trans h3 ?_)
          rw [Real.exp_le_exp]; linarith
        exact hVb_to w (hν₀ ν₀ le_rfl ⟨hwL, hID⟩) hwL
  · intro R hR
    obtain ⟨R₁, hR₁, hd₁⟩ := hdomV'' R hR
    obtain ⟨R₀, hR₀, hd₀⟩ := hOvbWa R₁ hR₁
    have hVbv : IsNormalVariety Vb := hOV c.K Vb Wb hWbv hVbW ⟨R₁, hR₁⟩
    have e : ∀ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K, pullback Vb (pullback Wa J) R = pullback Wa J R := fun J =>
      hI.pull_pull hWav hVbv hOvbWa (hlocV'' R hR) ⟨R₁, hR₁, hd₁⟩
    have h1 := (hpr'' R hR).2.1
    have h2 := (hpr'' R hR).2.2
    rw [IsPrincipalAt, e] at h1 h2
    exact hprinc R (hlocV'' R hR) R₀ hR₀ (dominates_trans hd₁ hd₀) h1 h2
  · rintro w ⟨hwL, hw⟩
    refine ⟨hwL, ?_⟩
    obtain ⟨hb'pos, ha'eq⟩ := hnorm w hwL
    rw [e1, ha'eq]
    have hb := hbpos w hwL
    unfold NormalizedBlowupProperties.level at hw
    refine min_pow_mul_le_exp_neg_one_mul (u := Real.exp (-((c.n' : ℝ) / c.r)) / Real.exp (-((c.n₃ : ℝ) / c.r))) c.r
      (div_nonneg (hnn _ _ _) (mul_pos hx₃ hb).le) (div_nonneg (hnn _ _ _) (Real.exp_pos _).le)
      (Or.inl ?_) ?_ _ hb'pos.le
    · rw [div_le_div_iff₀ (mul_pos hx₃ hb) hx₃]
      calc idealNorm c.F.X c.a w * Real.exp (-((c.n₃ : ℝ) / c.r))
          ≤ (Real.exp (-((c.n' : ℝ) / c.r)) * idealNorm c.F.X c.b w) * Real.exp (-((c.n₃ : ℝ) / c.r)) :=
            mul_le_mul_of_nonneg_right hw hx₃.le
        _ = _ := by ring
    · rw [← Real.exp_sub, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hr : (c.r : ℝ) ≠ 0 := by have := c.hr; positivity
      have hn : (c.n₃ : ℝ) + 1 ≤ c.n' := by exact_mod_cast c.hn.2.2.2
      have e : (c.r : ℝ) * (-((c.n' : ℝ) / c.r) - -((c.n₃ : ℝ) / c.r)) = (c.n₃ : ℝ) - c.n' := by
        field_simp; ring
      rw [e]; linarith
  · rintro w hwL ⟨O, hO, hwR⟩
    refine ⟨hwL, ?_⟩
    obtain ⟨hb'pos, ha'eq⟩ := hnorm w hwL
    rw [e1, ha'eq]
    have hcw : idealNorm Wa cI w = Real.exp (-1) ^ (ν₀ + 2) := by
      rw [hcIn w hwL, idealNorm_divisorIdeal_eq_zero Wa hO hwR]; exact max_eq_right (by positivity)
    refine min_pow_mul_le_exp_neg_one_mul (u := Real.exp (-1)) c.r (div_nonneg (hnn _ _ _) (mul_pos hx₃ (hbpos w hwL)).le)
      (div_nonneg (hnn _ _ _) (Real.exp_pos _).le) (Or.inr ?_) ?_ _ hb'pos.le
    · rw [hcw, div_le_iff₀ (Real.exp_pos _), ← Real.exp_nat_mul, ← Real.exp_add]
      apply le_of_eq; congr 1; push_cast; ring
    · exact pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by norm_num))
        (Nat.pos_iff_ne_zero.1 c.hr)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
