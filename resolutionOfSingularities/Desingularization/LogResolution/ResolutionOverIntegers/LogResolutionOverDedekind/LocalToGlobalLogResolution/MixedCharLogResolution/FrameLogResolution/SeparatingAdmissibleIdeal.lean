import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SeparatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTail
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SeparatingIdeal

universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_piece_zero_of_rank_zero (G : TorusGrading k K 0) (x : K) : x ∈ G.pc 0 := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  have hsup : (⨆ l, G.pc l) = G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [Subsingleton.elim l 0]) (le_iSup G.pc 0)
  rw [hsup] at ha hb
  have h2 := G.mul 0 (-0) a b⁻¹ ha (G.inv 0 b hb)
  simpa [div_eq_mul_inv] using h2

theorem isHomogeneousIdeal_of_rank_zero (G : TorusGrading k K 0) {W : PointSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) : G.IsHomogeneousIdeal W J := by
  intro A hA _ hAW
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAW
  exact ⟨S, hSA, fun f _ => ⟨0, mem_piece_zero_of_rank_zero G f⟩, hS⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SeparatingIdeal

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SeparatingIdeal

universe u

theorem exists_separating_admissibleIdeal (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ExistsSeparatingAdmissibleIdeal.{u} p := by
  intro K _ _ _ F _ m D hDD C Ws Vs hstr O hO O' hO' hne
  have hB := chartAxioms_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  have hMo := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hBC : BlowupBlowupEqBlowupMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.blowupBlowupEqBlowupMul.{u} p
  have hCG : ExtensionByClosure (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.extensionByClosure.{u} p
  have hPQ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.pullbackIsQIdeal.{u} p
  obtain ⟨hWsM, hVsWs, hVsnc, -, -⟩ := hstr
  obtain ⟨hWs, -, -, hπWs, -, hiff⟩ := hMo.var hWsM
  obtain ⟨Js, hJs, rfl⟩ := hWsM
  have hX := F.var
  have hdO := (hDD.1 0).2 O hO
  have hdO' := (hDD.1 0).2 O' hO'
  have hOWs : O ∈ normalizedBlowup F.X Js := ((hiff O).2 ⟨hdO.1, hdO.2.2⟩).1
  have hO'Ws : O' ∈ normalizedBlowup F.X Js := ((hiff O').2 ⟨hdO'.1, hdO'.2.2⟩).1
  have hoff : ∀ S ∈ normalizedBlowup F.X Js, S ≤ O → S ≤ O' → (1 : K) ∉ pullback F.X F.π S := by
    intro S hS hSO hSO' h1
    obtain ⟨hSX, hS1⟩ := (hiff S).1 ⟨hS, h1⟩
    exact hne ((hDD.2 S hSX hS1).2 0 ⟨hO, hSO⟩ ⟨hO', hSO'⟩)
  have hnotboth : ∀ R ∈ Vs, ¬ (R ≤ O ∧ R ≤ O') := by
    rintro R hR ⟨hRO, hRO'⟩
    by_cases h1 : (1 : K) ∈ pullback F.X F.π R
    · exact hoff R (hVsWs.1 hR) hRO hRO' h1
    · exact hne ((hVsnc R hR h1).2 0 ⟨hO, hRO⟩ ⟨hO', hRO'⟩)
  have hne_top : ∀ O2 : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O2 → O2 ≠ ⊤ := by
    rintro O2 ⟨-, -, x, hx⟩ h
    rw [h] at hx; exact hx Algebra.mem_top
  have hc : IsCoherentIdeal (normalizedBlowup F.X Js) (separatingIdeal O O') :=
    (hI.ops (isCoherentIdeal_divisorIdeal_singleton hI hWs hOWs (hne_top O hdO.2.1)) (isCoherentIdeal_divisorIdeal_singleton hI hWs hO'Ws (hne_top O' hdO'.2.1))).2.1
  have hcc : IsCosupportedIn (normalizedBlowup F.X Js) (separatingIdeal O O') (pullback F.X F.π) :=
    isCosupportedIn_separatingIdeal hV hI hWs hπWs.1 hdO.2.1.1 hdO'.2.1.1 hoff
  obtain ⟨d, hd⟩ := hBC hX hJs.1 hc
  have hd' := hd d le_rfl
  have hop := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.isOpenSubspace_self hWs
  have hPJ : F.IsAdmissibleIdeal (normalizedBlowup F.X Js) (pullback F.X Js) := hPQ K 0 F (normalizedBlowup F.X Js) (normalizedBlowup F.X Js) Js ⟨Js, hJs, rfl⟩ hop hJs
  have hpowI : IsCoherentIdeal (normalizedBlowup F.X Js) (idealPow (pullback F.X Js) d) := (hI.ops hPJ.1 hc).2.2.1 d
  have hJdI : IsCoherentIdeal (normalizedBlowup F.X Js) (idealMul (idealPow (pullback F.X Js) d) (separatingIdeal O O')) := (hI.ops hpowI hc).1
  have hpowc : IsCosupportedIn (normalizedBlowup F.X Js) (idealPow (pullback F.X Js) d) (pullback F.X F.π) :=
    (hI.ops_cos hop hPJ.1 hc hPJ.2.2).2.2.2.1 d
  have hJdc : IsCosupportedIn (normalizedBlowup F.X Js) (idealMul (idealPow (pullback F.X Js) d) (separatingIdeal O O')) (pullback F.X F.π) :=
    (hI.ops_cos hop hpowI hc hpowc).1 hcc
  obtain ⟨hIsI, -, hIsC, -⟩ := hCG hX hWs hJdI
  refine ⟨extendByClosure (normalizedBlowup F.X Js) (idealMul (idealPow (pullback F.X Js) d) (separatingIdeal O O')),
    ⟨hIsI, isHomogeneousIdeal_of_rank_zero F.G hIsI, fun R hR => ?_⟩, fun R hR => ?_, ?_⟩
  · rw [hI.pull_self hX F.idl hR]; exact hIsC F.π F.idl hJdc R hR
  · have hRW := hVsWs.1 hR
    unfold IsPrincipalAt
    rw [hd'.1 R hRW]
    obtain ⟨g, hg⟩ := (hN.var hX hJs.1).2.2.1 R hRW
    have hnb := hnotboth R hR
    have h1 : (1 : K) ∈ separatingIdeal O O' R := by
      apply Submodule.subset_span
      by_cases h : R ≤ O
      · refine Or.inr ⟨R.one_mem, fun O2 h2 hle => ?_⟩
        rw [Set.mem_singleton_iff] at h2; subst h2; exact absurd ⟨h, hle⟩ hnb
      · refine Or.inl ⟨R.one_mem, fun O2 h2 hle => ?_⟩
        rw [Set.mem_singleton_iff] at h2; subst h2; exact absurd hle h
    have hcR : separatingIdeal O O' R ⊆ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.ideal_subset hop hc hRW
    exact ⟨g ^ d, idealMul_idealPow_eq_spanIn_pow hg h1 hcR d⟩
  · intro W hW hprin R hRW ⟨hRO, hRO'⟩
    obtain ⟨hWv, -, hWm, -⟩ := hMo.var hW
    obtain ⟨R0, hR0X, hdom⟩ := hWm.1 R hRW
    have hLR : IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.isLocalSubalgebra_of_isNormalVariety hB hWv hRW
    have hNR : IsNormal R := (hB.pt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.isChartPoint_of_isNormalVariety hWv hRW)).2.1
    obtain ⟨g, hg⟩ := hprin R hRW
    rw [hI.pull_at hX hR0X hLR hdom] at hg
    obtain ⟨R1, hR1, hdom1⟩ := hN.up hX hIsI hR0X hLR hNR hdom ⟨g, hg⟩
    rw [hd'.2] at hR1
    have hNc := hN.var hWs hc
    obtain ⟨g1, hg1⟩ := hNc.2.2.1 R1 hR1
    obtain ⟨R2, hR2, hdom2⟩ := hNc.2.1.1 R1 hR1
    have hLR1 : IsLocalSubalgebra R1 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.isLocalSubalgebra_of_isNormalVariety hB hNc.1 hR1
    rw [hI.pull_at hWs hR2 hLR1 hdom2] at hg1
    have h21 : R2 ≤ R1 := hdom2.1
    have h1O : R1 ≤ O := hdom1.1.trans hRO
    have h1O' : R1 ≤ O' := hdom1.1.trans hRO'
    have hss := spanIn_spanIn_of_le h21 (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} R2 ∪ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O'} R2)
    have hg1' : spanIn R1 (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} R2 ∪ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O'} R2) = spanIn R1 {g1} := by
      rw [← hss]; exact hg1
    obtain ⟨e, heR, heO', heO⟩ :=
      exists_separating_element_of_ne hV hWs hR2 hOWs hO'Ws hdO.2.1 hdO'.2.1 hne (h21.trans h1O) (h21.trans h1O')
    obtain ⟨e', he'R, he'O, he'O'⟩ :=
      exists_separating_element_of_ne hV hWs hR2 hO'Ws hOWs hdO'.2.1 hdO.2.1 (Ne.symm hne) (h21.trans h1O') (h21.trans h1O)
    refine spanIn_union_ne_spanIn_singleton hLR1 hdO.2.1.1 hdO'.2.1.1 h1O h1O' (by intro x hx; exact h21 hx.1)
      (by intro x hx; exact hx.2 O (Set.mem_singleton O) (h21.trans h1O)) (by intro x hx; exact h21 hx.1)
      (by intro x hx; exact hx.2 O' (Set.mem_singleton O') (h21.trans h1O')) hg1' (e := e) (e' := e') ?_ heO ?_ he'O'
    · refine ⟨heR, fun O2 h2 _ => ?_⟩
      rw [Set.mem_singleton_iff] at h2; subst h2; exact heO'
    · refine ⟨he'R, fun O2 h2 _ => ?_⟩
      rw [Set.mem_singleton_iff] at h2; subst h2; exact he'O

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
