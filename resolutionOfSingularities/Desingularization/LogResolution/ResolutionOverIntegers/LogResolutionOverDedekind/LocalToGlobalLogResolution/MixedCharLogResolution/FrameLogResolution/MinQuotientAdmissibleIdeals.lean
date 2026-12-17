import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalIdealOperations
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalityTransfer

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalityTransfer

theorem isOpenSubspace_self {k K : Type u} [CommRing k] [Field K] [Algebra k K] {W : PointSpace k K} (hW : IsNormalVariety W) :
    IsOpenSubspace W W := by
  obtain ⟨⟨s, -, -, hch, hWs⟩, -⟩ := hW
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  exact ⟨A, hch A hA, hRA, by rw [hWs]; exact Set.subset_biUnion_of_mem hA⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalityTransfer

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem existsMinQuotientAdmissibleIdeals : ExistsMinQuotientAdmissibleIdeals.{u} p := by
  intro K _ _ _ F _ Wa hWa a b c ha hb hc hcπ r n₃ ν hr
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hP := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hNb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hCG : ExtensionByClosure (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.extensionByClosure.{u} p
  have hBC : BlowupBlowupEqBlowupMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.blowupBlowupEqBlowupMul.{u} p
  have hPQ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.pullbackIsQIdeal.{u} p
  obtain ⟨hWv, -, hWmod, qπ, htube, -⟩ := hM.var (K := K) hWa
  have hXv := F.var
  have hOv : LiesOver Wa F.X := hWmod.1
  obtain ⟨Ja, hJa, hWaJ⟩ := id hWa
  have hWo : IsOpenSubspace Wa Wa := isOpenSubspace_self hWv
  have hXo : IsOpenSubspace F.X F.X := isOpenSubspace_self hXv
  have qA : F.IsAdmissibleIdeal Wa (pullback F.X a) := hPQ K 0 F Wa Wa a hWa hWo ha
  have qB : F.IsAdmissibleIdeal Wa (pullback F.X b) := hPQ K 0 F Wa Wa b hWa hWo hb
  have qJ : F.IsAdmissibleIdeal Wa (pullback F.X Ja) := hPQ K 0 F Wa Wa Ja hWa hWo hJa
  have qC : F.IsAdmissibleIdeal Wa c := ⟨hc, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters.isHomogeneousIdeal_zero F.G hc, hcπ⟩
  have qmul : ∀ {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → F.IsAdmissibleIdeal Wa J → F.IsAdmissibleIdeal Wa (idealMul I J) :=
    fun h1 h2 => (hM.qops (K := K) hWa hWo h1 h2).1
  have qadd : ∀ {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → F.IsAdmissibleIdeal Wa J → F.IsAdmissibleIdeal Wa (idealAdd I J) :=
    fun h1 h2 => (hM.qops (K := K) hWa hWo h1 h2).2.1
  have qpow : ∀ {I : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → ∀ n, F.IsAdmissibleIdeal Wa (idealPow I n) :=
    fun h n => (hM.qops (K := K) hWa hWo h h).2.2.1 n
  have qNum : F.IsAdmissibleIdeal Wa (levelQuotientNum F.X a c r) := qmul (qpow qA r) (qpow qC r)
  have qDen : F.IsAdmissibleIdeal Wa (levelQuotientDen F.X F.π a b c r ν n₃) :=
    qadd (qmul (qpow qA r) (qpow qπ (r * ν))) (qmul (qpow qC r) (qmul (qpow qB r) (qpow qπ n₃)))
  obtain ⟨d₁, hd₁⟩ := hBC hXv hJa.1 (by rw [← hWaJ]; exact qNum.1)
  obtain ⟨d₂, hd₂⟩ := hBC hXv hJa.1 (by rw [← hWaJ]; exact qDen.1)
  have eN := (hd₁ (max d₁ d₂) (le_max_left _ _)).1
  have eD := (hd₂ (max d₁ d₂) (le_max_right _ _)).1
  rw [← hWaJ] at eN eD
  generalize max d₁ d₂ = d at eN eD
  have qN' := qmul (qpow qJ d) qNum
  have qD' := qmul (qpow qJ d) qDen
  have cN := hCG hXv hWv qN'.1
  have cD := hCG hXv hWv qD'.1
  have cos : ∀ {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, IsCosupportedIn F.X J F.π → IsCosupportedIn F.X J (pullback F.X F.π) :=
    fun h R hR => by rw [hI.pull_self (K := K) hXv F.idl hR]; exact h R hR
  refine ⟨_, _, ⟨cN.1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters.isHomogeneousIdeal_zero F.G cN.1, cos (cN.2.2.1 F.π F.idl qN'.2.2)⟩,
    ⟨cD.1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters.isHomogeneousIdeal_zero F.G cD.1, cos (cD.2.2.1 F.π F.idl qD'.2.2)⟩, ?_, ?_⟩
  · intro w hw
    have hcen : ∃ R ∈ Wa, w.IsCentredAt R := by
      obtain ⟨R, ⟨hRW, hcR⟩, -⟩ := hM.centre (K := K) hWa hw.1
      exact ⟨R, hRW, hcR⟩
    have nm : ∀ {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → F.IsAdmissibleIdeal Wa J →
        idealNorm Wa (idealMul I J) w = idealNorm Wa I w * idealNorm Wa J w :=
      fun h1 h2 => (hP.norm_ops (K := K) hWv h1.1 h2.1 hcen).1
    have na : ∀ {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → F.IsAdmissibleIdeal Wa J →
        idealNorm Wa (idealAdd I J) w = max (idealNorm Wa I w) (idealNorm Wa J w) :=
      fun h1 h2 => (hP.norm_ops (K := K) hWv h1.1 h2.1 hcen).2.1
    have np : ∀ {I : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → ∀ n, idealNorm Wa (idealPow I n) w = idealNorm Wa I w ^ n :=
      fun h n => (hP.norm_ops (K := K) hWv h.1 h.1 hcen).2.2.1 n
    have nX : ∀ {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, IsCoherentIdeal F.X J → idealNorm Wa (pullback F.X J) w = idealNorm F.X J w :=
      fun h => hP.norm_pull (K := K) hXv hWv hOv h hcen
    have eA : idealNorm F.X (extendByClosure Wa (idealMul (idealPow (pullback F.X Ja) d) (levelQuotientNum F.X a c r))) w =
        idealNorm Wa (pullback F.X Ja) w ^ d * (idealNorm F.X a w ^ r * idealNorm Wa c w ^ r) := by
      rw [← nX cN.1, idealNorm_congr eN w, nm (qpow qJ d) qNum, np qJ]
      unfold levelQuotientNum
      rw [nm (qpow qA r) (qpow qC r), np qA, np qC, nX ha.1]
    have eB : idealNorm F.X (extendByClosure Wa (idealMul (idealPow (pullback F.X Ja) d) (levelQuotientDen F.X F.π a b c r ν n₃))) w =
        idealNorm Wa (pullback F.X Ja) w ^ d * max (idealNorm F.X a w ^ r * Real.exp (-1) ^ (r * ν))
          (idealNorm Wa c w ^ r * (idealNorm F.X b w ^ r * Real.exp (-1) ^ n₃)) := by
      rw [← nX cD.1, idealNorm_congr eD w, nm (qpow qJ d) qDen, np qJ]
      unfold levelQuotientDen
      rw [na (qmul (qpow qA r) (qpow qπ (r * ν))) (qmul (qpow qC r) (qmul (qpow qB r) (qpow qπ n₃))),
        nm (qpow qA r) (qpow qπ (r * ν)), nm (qpow qC r) (qmul (qpow qB r) (qpow qπ n₃)),
        nm (qpow qB r) (qpow qπ n₃), np qA, np qπ, np qπ, np qC, np qB, nX ha.1, nX hb.1, nX F.idl, hw.2]
    have hXm : F.IsBlowupModel F.X := (hM.self (K := K) F).1
    have posA : 0 < idealNorm F.X a w := hM.pos (K := K) hXm hXo ha.1 ha.2.2 hw.1
    have posB : 0 < idealNorm F.X b w := hM.pos (K := K) hXm hXo hb.1 hb.2.2 hw.1
    have hwW : w ∈ F.tube Wa := by rw [htube]; exact hw.1
    have posC : 0 < idealNorm Wa c w := hM.pos (K := K) hWa hWo hc hcπ hwW
    have posJ : 0 < idealNorm Wa (pullback F.X Ja) w := hM.pos (K := K) hWa hWo qJ.1 qJ.2.2 hwW
    refine ⟨?_, ?_⟩
    · rw [eB]
      exact mul_pos (pow_pos posJ d) (lt_max_of_lt_left (mul_pos (pow_pos posA r) (pow_pos (Real.exp_pos _) _)))
    · rw [eA, eB]; exact mul_pow_eq_min_pow_mul_max d r n₃ ν posJ posA posB posC hr
  · intro W' hW' hdom R' hR' hNp hDp
    obtain ⟨R0, hR0, hdR⟩ := hdom R' hR'
    have hloc := isLocalSubalgebra_of_mem_of_isNormalVariety hB (hM.var (K := K) hW').1 hR'
    have hPJ : IsPrincipalAt (pullback F.X Ja) R0 := (hNb.var (K := K) hXv hJa.1).2.2.1 R0 (hWaJ ▸ hR0)
    exact ⟨isPrincipalAt_pullback_of_dominates hI hXv hWv hOv hR0 hloc hdR hPJ hNp eN,
      isPrincipalAt_pullback_of_dominates hI hXv hWv hOv hR0 hloc hdR hPJ hDp eD⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
