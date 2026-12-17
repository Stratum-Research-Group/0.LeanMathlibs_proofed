import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentHypersurfaceData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogBlowupInModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncPrincipalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentHypersurface

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (m : ℕ)

theorem existsComponentSncBlowupData (hEF : NormalizedBlowupProperties.SncOnNormalizedBlowupOfTraceSnc.{u} p) (hCB : NormalizedBlowupProperties.MonomialComponentIdealOfMonomialTrace.{u} p) (hPJ : PreimageIdealIsCoherent.{u} p) :
    NormalizedBlowupProperties.ExistsComponentSncBlowupData.{u} p m := by
  classical
  intro c Vs0 Vs1 V0a Ja f1 h2
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hNb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have ml := f1.2.2.2.1
  have hsep := f1.2.2.2.2.1
  have hV0W := f1.2.2.2.2.2.2.2.1
  have hV0snc := f1.2.2.2.2.2.2.2.2.1
  have hWam : c.F.IsBlowupModel (normalizedBlowup c.F.X Ja) := ⟨Ja, ml.1, rfl⟩
  have hWav : IsNormalVariety (normalizedBlowup c.F.X Ja) := (hM.var hWam).1
  have hWao := isOpenSubspace_self hWav
  have hOvX : LiesOver (normalizedBlowup c.F.X Ja) c.F.X := fun R hR => MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM hWam hR
  have hNV := isOpenSubspace_levelOpen p c.F c.qa c.qb hWam hV0W c.r c.n₂
  have hNW := isOpenSubspace_trans hNV hV0W
  have hπWa : IsCoherentIdeal (normalizedBlowup c.F.X Ja) (pullback c.F.X c.F.π) := (hM.var hWam).2.2.2.1.1
  have hone : IsCoherentIdeal (normalizedBlowup c.F.X Ja) unitIdeal := (hI.ops hπWa hπWa).2.2.2.2
  let d : ∀ O, O ∈ c.D 0 → ComponentHypersurfaceData c V0a Ja O := fun O hO => Classical.choice (ComponentHypersurfaceData.nonempty_of_componentIdealData (h2 O hO))
  let H : ∀ O, O ∈ c.D 0 → ComponentSetting p c.K := fun O hO => (d O hO).toHypersurfaceSetting hO hWam
  let Ifam : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K := fun O =>
    if hO : O ∈ c.D 0 then componentPreimage O (d O hO).ρ ((H O hO).blowupCenterIdeal (d O hO).MM) else unitIdeal
  let Dfam : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K := fun O =>
    if O ∈ c.D 0 then Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} else unitIdeal
  have hfin : (c.D 0).Finite := (c.dd.1 0).1
  let L := hfin.toFinset.toList
  have hL : ∀ O, O ∈ L ↔ O ∈ c.D 0 := fun O => by simp [L]
  have hLnd : L.Nodup := Finset.nodup_toList _
  let JJ := listProdIdeal Ifam L
  have hIfam : ∀ O, IsCoherentIdeal (normalizedBlowup c.F.X Ja) (Ifam O) := by
    intro O
    by_cases hO : O ∈ c.D 0
    · have e : Ifam O = componentPreimage O (d O hO).ρ ((H O hO).blowupCenterIdeal (d O hO).MM) := dif_pos hO
      rw [e]
      exact hPJ c.K (H O hO) (d O hO).MM (d O hO).s2.2.2.2.2.1
    · have e : Ifam O = unitIdeal := dif_neg hO
      rw [e]; exact hone
  have hDfam : ∀ O, IsCoherentIdeal (normalizedBlowup c.F.X Ja) (Dfam O) := by
    intro O
    by_cases hO : O ∈ c.D 0
    · have e : Dfam O = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} := if_pos hO
      rw [e]
      obtain ⟨hOX, hdvr, hO1⟩ := (c.dd.1 0).2 O hO
      have hOW : O ∈ normalizedBlowup c.F.X Ja := (((hM.var hWam).2.2.2.2.2 O).2 ⟨hOX, hO1⟩).1
      have hOt : O ≠ ⊤ := by
        obtain ⟨x, hx⟩ := hdvr.2.2
        intro ht; exact hx (ht ▸ Algebra.mem_top)
      exact SeparatingIdeal.isCoherentIdeal_divisorIdeal_singleton hI hWav hOW hOt
    · have e : Dfam O = unitIdeal := if_neg hO
      rw [e]; exact hone
  have ha_I : ∀ R O, ¬ R ≤ O → Ifam O R = (R : Set c.K) := by
    intro R O hRO
    by_cases hO : O ∈ c.D 0
    · have e : Ifam O = componentPreimage O (d O hO).ρ ((H O hO).blowupCenterIdeal (d O hO).MM) := dif_pos hO
      rw [e]; ext x
      exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, fun h => absurd h hRO⟩⟩
    · have e : Ifam O = unitIdeal := dif_neg hO
      rw [e]; rfl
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
  have hsepL : ∀ R ∈ normalizedBlowup c.F.X Ja, ∀ O ∈ L, ∀ O' ∈ L, O ≠ O' → ¬ (R ≤ O ∧ R ≤ O') :=
    fun R hR O hO O' hO' hne => hsep R hR O ((hL O).1 hO) O' ((hL O').1 hO') hne
  have hJJeq : ∀ R ∈ normalizedBlowup c.F.X Ja, JJ R = {x | x ∈ R ∧ ∀ O ∈ L, x ∈ Ifam O R} := fun R hR =>
    listProdIdeal_eq_inter_of_separated Ifam R (ha_I R)
      (fun O => ⟨(hI.at_pt hWao (hIfam O) hR).2.1, (hI.at_pt hWao (hIfam O) hR).1⟩) L hLnd (hsepL R hR)
  have hIDeq : ∀ R ∈ normalizedBlowup c.F.X Ja, listProdIdeal Dfam L R = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (c.D 0) R := by
    intro R hR
    rw [listProdIdeal_eq_inter_of_separated Dfam R (ha_D R)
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
  have hIDidl : IsCoherentIdeal (normalizedBlowup c.F.X Ja) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (c.D 0)) :=
    isCoherentIdeal_congr (isCoherentIdeal_listProdIdeal hI Dfam hone L (fun O _ => hDfam O)) hIDeq
  have hJJidl : IsCoherentIdeal (normalizedBlowup c.F.X Ja) JJ := isCoherentIdeal_listProdIdeal hI Ifam hone L (fun O _ => hIfam O)
  have hagree : ∀ O (hO : O ∈ c.D 0), ∀ R ∈ normalizedBlowup c.F.X Ja, (H O hO).OffOtherComponents R →
      JJ R = componentPreimage O (d O hO).ρ ((H O hO).blowupCenterIdeal (d O hO).MM) R := by
    intro O hO R hR hoff
    have e : Ifam O = componentPreimage O (d O hO).ρ ((H O hO).blowupCenterIdeal (d O hO).MM) := dif_pos hO
    rw [hJJeq R hR]
    ext x
    constructor
    · rintro ⟨-, hall⟩
      have h1 := hall O ((hL O).2 hO)
      rwa [e] at h1
    · intro hx
      have hxR : x ∈ R := by obtain ⟨h, -⟩ := hx; exact h
      refine ⟨hxR, fun O' hO' => ?_⟩
      by_cases he : O' = O
      · rw [he, e]; exact hx
      · rw [ha_I R O' (hoff O' ((hL O').1 hO') he)]; exact hxR
  have hJJunit : ∀ R ∈ normalizedBlowup c.F.X Ja, (∀ O ∈ c.D 0, ¬ R ≤ O) → JJ R = (R : Set c.K) := by
    intro R hR hex
    rw [hJJeq R hR]
    ext x
    exact ⟨fun h => h.1, fun hx => ⟨hx, fun O hO => by rw [ha_I R O (hex O ((hL O).1 hO))]; exact hx⟩⟩
  have hE : ∀ O (hO : O ∈ c.D 0), ∃ e₀ : ℕ, ∀ e, e₀ ≤ e →
      ∀ R' ∈ normalizedBlowup (normalizedBlowup c.F.X Ja) (idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e)), R' ≤ O →
        (1 : c.K) ∉ pullback c.F.X c.F.π R' → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback c.F.X c.F.π) c.D R' := by
    intro O hO
    have s2 := (d O hO).s2
    exact hEF c.K (H O hO) (d O hO).j0 (d O hO).MM JJ
      (fun R hR => (ml.2 R hR).1) (fun R hR => (ml.2 R hR).2.1)
      (fun R hR O' hO' hne => hsep R hR O hO O' hO' (Ne.symm hne))
      s2.2.2.2.1 s2.2.2.2.2.2.1 s2.2.2.2.2.2.2.1 s2.2.2.2.2.2.2.2.1 s2.2.2.2.2.2.2.2.2.1 s2.2.2.2.2.2.2.2.2.2.1
      hJJidl (hagree O hO)
  choose E hEspec using hE
  obtain ⟨e, hEle⟩ : ∃ e : ℕ, ∀ O (hO : O ∈ c.D 0), E O hO ≤ e := by
    obtain ⟨e, he⟩ := (hfin.image (fun O => if hO : O ∈ c.D 0 then E O hO else 0)).bddAbove
    refine ⟨e, fun O hO => ?_⟩
    have h1 := he ⟨O, hO, rfl⟩
    simp only [dif_pos hO] at h1
    exact h1
  have hJidl : IsCoherentIdeal (normalizedBlowup c.F.X Ja) (idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e)) :=
    (hI.ops hJJidl (hI.ops ((hI.ops hJJidl hJJidl).2.2.1 e) hIDidl).2.1).1
  have hJcos : IsCosupportedIn (normalizedBlowup c.F.X Ja) (idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e)) (pullback c.F.X c.F.π) := by
    intro R hR
    by_cases hex : ∃ O ∈ c.D 0, R ≤ O
    · obtain ⟨O, hO, hRO⟩ := hex
      exact boundaryIdeal_subset_radicalIn_of_le_component (H O hO) (d O hO).MM JJ e hR hRO
        (hagree O hO R hR (fun O' hO' hne h => hsep R hR O hO O' hO' (Ne.symm hne) ⟨hRO, h⟩))
        (d O hO).s2.2.2.2.2.2.2.2.2.1
    · push Not at hex
      exact (isMonomialAt_powAddDivisorIdeal_of_eq_unit c.F c.D JJ (c.D 0) e R (hJJunit R hR hex)).2
  have hWbm : c.F.IsBlowupModel (normalizedBlowup (normalizedBlowup c.F.X Ja) (idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e))) :=
    hM.isModel_blowup hWam ⟨hJidl, NormalizationAtCenters.isHomogeneousIdeal_zero c.F.G hJidl, hJcos⟩
  have hWbv := (hM.var hWbm).1
  have hres := hNb.res hWav hJidl hNW
  have hprincWb : ∀ R' ∈ normalizedBlowup (normalizedBlowup c.F.X Ja) (idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e)), IsPrincipalAt (pullback c.F.X c.F.π) R' := by
    intro R' hR'
    obtain ⟨R, hR, hd⟩ := TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR'
    exact isPrincipalAt_of_dominates hI c.F hWav hOvX hR (isLocalSubalgebra_of_mem_normalizedBlowup hR') hd (ml.2 R hR).2.1
  have hmc : ∀ R ∈ levelOpen c.F V0a c.a c.b c.r c.n₂,
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback c.F.X c.F.π) c.D (idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e)) R ∧
        pullback c.F.X c.F.π R ⊆ radicalIn R (idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e) R) := by
    intro R hR
    have hRW := hNW.1 hR
    by_cases hex : ∃ O ∈ c.D 0, R ≤ O
    · obtain ⟨O, hO, hRO⟩ := hex
      have s2 := (d O hO).s2
      exact hCB c.K (H O hO) (d O hO).MM JJ (levelOpen c.F V0a c.a c.b c.r c.n₂) e hNW
        (fun R hR _ => (hV0snc R (hNV.1 hR)).1.1) (fun R hR => (hV0snc R (hNV.1 hR)).1.2)
        (hagree O hO) s2.2.2.2.2.2.2.2.2.2.2 s2.2.2.2.2.2.2.2.2.1 s2.2.2.2.2.2.2.2.2.2.1 R hR
        (fun O' hO' hne h => hsep R hRW O hO O' hO' (Ne.symm hne) ⟨hRO, h⟩)
    · push Not at hex
      exact isMonomialAt_powAddDivisorIdeal_of_eq_unit c.F c.D JJ (c.D 0) e R (hJJunit R hRW hex)
  refine ⟨normalizedBlowup (normalizedBlowup c.F.X Ja) (idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e)),
    {R ∈ normalizedBlowup (normalizedBlowup c.F.X Ja) (idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e)) | Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback c.F.X c.F.π) c.D R} ∪
      {R' ∈ normalizedBlowup (normalizedBlowup c.F.X Ja) (idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e)) |
        ∃ T ∈ levelOpen c.F V0a c.a c.b c.r c.n₂, Dominates R' T},
    hWbm, fun R' hR' => TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR', ?_, ?_, Set.subset_union_right, ?_, ?_, ?_⟩
  · refine isOpenSubspace_union (sncPrincipalLocusIsOpen p c.K c.F c.D c.okF c.dd _ _ hWbm (isOpenSubspace_self hWbv)) ?_
    rw [← hres.1]; exact hres.2
  · exact ⟨idealMul JJ (powAddDivisorIdeal JJ (c.D 0) e), isCoherentIdeal_of_subset hJidl hNW.1, fun R hR => (hmc R hR).1,
      fun R hR => (hmc R hR).2, hres.1.symm⟩
  · rintro R' hR' h1 ⟨O, hO, hRO⟩
    exact Or.inl ⟨hR', hEspec O hO e (hEle O hO) R' hR' hRO h1, hprincWb R' hR'⟩
  · rintro R (⟨-, hs⟩ | ⟨hR', -⟩)
    · exact hs.2
    · exact hprincWb R hR'
  · rintro R (⟨-, hs⟩ | ⟨-, hT⟩) _
    · exact Or.inl hs.1
    · exact Or.inr hT

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
