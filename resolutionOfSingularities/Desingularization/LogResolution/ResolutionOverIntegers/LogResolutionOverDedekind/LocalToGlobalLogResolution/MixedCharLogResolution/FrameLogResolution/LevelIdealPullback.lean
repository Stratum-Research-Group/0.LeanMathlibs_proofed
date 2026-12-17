import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem levelIdealPullbackAlong : LevelIdealPullbackAlong.{u} p := by
  intro K _ _ _ h _ a b ha hb r n R hR hRO hSX
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hG := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.gradingProperties p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p
  have hWv : IsNormalVariety h.Wa := (hM.var h.model).1
  have hWo : IsOpenSubspace h.Wa h.Wa := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  have hOv : LiesOver h.Wa h.F.X := fun R hR => MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM h.model hR
  have hQa := (hI.pull_idl h.F.var hWo hOv ha.1).1
  have hQb := (hI.pull_idl h.F.var hWo hOv hb.1).1
  have hQπ := (hI.pull_idl h.F.var hWo hOv h.F.idl).1
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hWv hR
  obtain ⟨hRl, hAR, -⟩ := hB.spec_iff.1 hRA
  obtain ⟨Xa, -, hXaA, -, hXa⟩ := hQa A hA hAW
  obtain ⟨Xb, -, hXbA, -, hXb⟩ := hQb A hA hAW
  obtain ⟨Xπ, -, hXπA, -, hXπ⟩ := hQπ A hA hAW
  have hSl : IsLocalSubalgebra (residueSubalgebra h.O h.ρ R) := AdmissibleIdealPullback.isLocalSubalgebra_imagePoint h.ρ hRO hRl
  have hAS : imagePoint h.O h.ρ A ≤ residueSubalgebra h.O h.ρ R := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hAR hx, rfl⟩
  have eH : ∀ (J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (X : Set K), IsCoherentIdeal h.Wa (pullback h.F.X J) → X ⊆ A →
      (∀ R' ∈ spec A, pullback h.F.X J R' = spanIn R' X) →
      pullbackAlong h.Wa h.O h.ρ (pullback h.F.X J) (residueSubalgebra h.O h.ρ R) = spanIn (residueSubalgebra h.O h.ρ R) (residueImage h.O h.ρ X) :=
    fun J X hJ hXA hX => pullbackAlong_eq_spanIn_image hB hV hI hWv hJ h.res.2 hAW (hAR.trans hRO) ⟨hXA, hX⟩ hSl hAS
  have hXO : ∀ {X : Set K}, X ⊆ A → X ⊆ h.O := fun hX => hX.trans (hAR.trans hRO)
  have hXR : ∀ {X : Set K}, X ⊆ A → X ⊆ R := fun hX => hX.trans hAR
  have haH := eH a Xa hQa hXaA hXa
  have hbH := eH b Xb hQb hXbA hXb
  have hπH : h.FH.π (residueSubalgebra h.O h.ρ R) = spanIn _ (residueImage h.O h.ρ Xπ) :=
    (h.hfr.2.1 _ hSX).trans (eH h.F.π Xπ hQπ hXπA hXπ)
  obtain ⟨levH, mulH⟩ := levelIdeals_eq_spanIn (T := residueSubalgebra h.O h.ρ R) r n haH hbH hπH
  have hpullH : ∀ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH, pullback h.FH.X J (residueSubalgebra h.O h.ρ R) =
      spanIn (residueSubalgebra h.O h.ρ R) (J (residueSubalgebra h.O h.ρ R)) :=
    fun J => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CoherentIdealSheaf.pullback_eq_spanIn_of_dominates (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.torusGradingAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p)
      h.FH.var hSX hSl ⟨le_rfl, subset_rfl⟩
  obtain ⟨R0, hR0, hd⟩ := hOv R hR
  obtain ⟨B, hBc, hR0B, hBX⟩ := hV.pt h.F.var hR0
  obtain ⟨Ya, -, -, -, hYa⟩ := ha.1 B hBc hBX
  obtain ⟨Yb, -, -, -, hYb⟩ := hb.1 B hBc hBX
  obtain ⟨Yπ, -, -, -, hYπ⟩ := h.F.idl B hBc hBX
  have hpF : ∀ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, pullback h.F.X J R = spanIn R (J R0) :=
    fun J => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.pullback_eq_spanIn_of_dominates hB hG hV h.F.var hR0 hRl hd
  have hss : ∀ X : Set K, spanIn R (spanIn R0 X) = spanIn R X := fun X => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hd.1 X
  obtain ⟨lev0, mul0⟩ := levelIdeals_eq_spanIn (T := R0) r n (hYa R0 hR0B) (hYb R0 hR0B) (hYπ R0 hR0B)
  have pa : pullback h.F.X a R = spanIn R Ya := by rw [hpF, hYa R0 hR0B, hss]
  have pb : pullback h.F.X b R = spanIn R Yb := by rw [hpF, hYb R0 hR0B, hss]
  have pπ : pullback h.F.X h.F.π R = spanIn R Yπ := by rw [hpF, hYπ R0 hR0B, hss]
  obtain ⟨levY, mulY⟩ := levelIdeals_eq_spanIn (T := R) r n pa pb pπ
  obtain ⟨levX, mulX⟩ := levelIdeals_eq_spanIn (T := R) r n (hXa R hRA) (hXb R hRA) (hXπ R hRA)
  have eLev : pullback h.F.X (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal h.F a b r n) R = spanIn R (Xa ^ r ∪ Xb ^ r * Xπ ^ n) := by
    rw [hpF]; unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal; rw [lev0, hss, ← levY, levX]
  have eMul : pullback h.F.X (idealMul (idealPow b r) (idealPow h.F.π n)) R = spanIn R (Xb ^ r * Xπ ^ n) := by
    rw [hpF, mul0, hss, ← mulY, mulX]
  have hY'R : Xb ^ r * Xπ ^ n ⊆ R := mul_subset_of_subset (pow_subset_of_subset (hXR hXbA) r) (pow_subset_of_subset (hXR hXπA) n)
  have hYR : Xa ^ r ∪ Xb ^ r * Xπ ^ n ⊆ R := Set.union_subset (pow_subset_of_subset (hXR hXaA) r) hY'R
  have eimgM : residueImage h.O h.ρ (Xb ^ r * Xπ ^ n) = residueImage h.O h.ρ Xb ^ r * residueImage h.O h.ρ Xπ ^ n := by
    rw [image_mul _ _ (pow_subset_of_subset (hXO hXbA) r) (pow_subset_of_subset (hXO hXπA) n), image_pow _ _ (hXO hXbA),
      image_pow _ _ (hXO hXπA)]
  have eimgY : residueImage h.O h.ρ (Xa ^ r ∪ Xb ^ r * Xπ ^ n) =
      residueImage h.O h.ρ Xa ^ r ∪ residueImage h.O h.ρ Xb ^ r * residueImage h.O h.ρ Xπ ^ n := by
    rw [image_union, eimgM, image_pow _ _ (hXO hXaA)]
  have hHlev : pullback h.FH.X (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal h.FH (pullbackAlong h.Wa h.O h.ρ (pullback h.F.X a)) (pullbackAlong h.Wa h.O h.ρ (pullback h.F.X b)) r n)
      (residueSubalgebra h.O h.ρ R) = spanIn (residueSubalgebra h.O h.ρ R) (residueImage h.O h.ρ (Xa ^ r ∪ Xb ^ r * Xπ ^ n)) := by
    rw [hpullH]; unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal; rw [levH, eimgY]; simp only [spanIn, Submodule.span_eq]
  have hHmul : pullback h.FH.X (idealMul (idealPow (pullbackAlong h.Wa h.O h.ρ (pullback h.F.X b)) r) (idealPow h.FH.π n)) (residueSubalgebra h.O h.ρ R) =
      spanIn (residueSubalgebra h.O h.ρ R) (residueImage h.O h.ρ (Xb ^ r * Xπ ^ n)) := by
    rw [hpullH, mulH, eimgM]; simp only [spanIn, Submodule.span_eq]
  refine ⟨fun ⟨g, hg⟩ => ?_, fun hE => ?_⟩
  · have hY : spanIn R (Xa ^ r ∪ Xb ^ r * Xπ ^ n) = spanIn R {g} := by rw [← eLev]; exact hg
    have hgR : g ∈ R := mem_of_mem_span hYR g (by
      have : g ∈ spanIn R {g} := Submodule.subset_span rfl
      rw [← hY] at this; exact this)
    refine ⟨h.ρ ⟨g, hRO hgR⟩, ?_⟩
    rw [hHlev, ← spanIn_image_spanIn h.O h.ρ hRO hYR, hY,
      spanIn_image_spanIn h.O h.ρ hRO (Set.singleton_subset_iff.2 hgR)]
    congr 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [show y = ⟨g, hRO hgR⟩ from Subtype.ext hy]; rfl
    · rintro rfl; exact ⟨⟨g, hRO hgR⟩, rfl, rfl⟩
  · rw [hHlev, hHmul, ← spanIn_image_spanIn h.O h.ρ hRO hYR, ← spanIn_image_spanIn h.O h.ρ hRO hY'R, ← eLev, ← eMul, hE]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart
