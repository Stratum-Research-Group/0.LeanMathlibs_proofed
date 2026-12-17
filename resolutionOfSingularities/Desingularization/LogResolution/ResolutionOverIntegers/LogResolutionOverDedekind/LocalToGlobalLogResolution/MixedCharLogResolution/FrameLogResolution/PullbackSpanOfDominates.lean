import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupSequences
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RadicalPullbackPowers

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]
variable {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem dominates_trans {R1 R2 R3 : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (h12 : Dominates R1 R2) (h23 : Dominates R2 R3) :
    Dominates R1 R3 := ⟨h23.1.trans h12.1, h23.2.trans h12.2⟩

theorem pullback_eq_spanIn_of_dominates {X : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hX : IsNormalVariety X) (π : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
    {R' R₀ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hloc : IsLocalSubalgebra R') (hR₀ : R₀ ∈ X) (hd : Dominates R' R₀) :
    pullback X π R' = spanIn R' (π R₀) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R₂, hR₂, hd2, hf⟩
    rw [(Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).dom_eq hX hR₂ hR₀ hloc hd2 hd] at hf
    exact hf
  · intro hf
    exact ⟨R₀, hR₀, hd, hf⟩

theorem exists_pow_mem_spanIn_of_singleton_subset_radicalIn {R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {P I : Set K} {g : K} (hP : P = spanIn R' {g})
    (hrad : P ⊆ radicalIn R' I) : ∃ n : ℕ, ∀ h ∈ P, h ^ n ∈ spanIn R' I := by
  have hg : g ∈ P := by
    rw [hP]
    exact Submodule.subset_span rfl
  obtain ⟨-, n, hn⟩ := hrad hg
  refine ⟨n, fun h hh => ?_⟩
  rw [hP, ToricExtensionLocalChart.mem_spanIn_singleton_iff] at hh
  obtain ⟨r, hr, rfl⟩ := hh
  have hrn : r ^ n ∈ R' := R'.pow_mem hr n
  have key : (r * g) ^ n = (⟨r ^ n, hrn⟩ : R') • g ^ n := by
    rw [mul_pow]
    rfl
  rw [key]
  exact Submodule.smul_mem _ _ hn

theorem exists_pow_mem_spanIn_of_pullback_subset_radicalIn (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {m : ℕ} {D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)}
    {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hGS : IsGoodChartSpace p F D V)
    {R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR' : R' ∈ normalizedBlowup V J) {I : Set K}
    (hrad : pullback F.X F.π R' ⊆ radicalIn R' I) : ∃ n : ℕ, ∀ g ∈ pullback F.X F.π R', g ^ n ∈ spanIn R' I := by
  obtain ⟨R₂, hR₂, j, -, -, A, -, hA, hd⟩ := hR'
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p
  have hlocR' : IsLocalSubalgebra R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec hB hA
  obtain ⟨A₂, -, hA₂, -⟩ := hV.pt hGS.2.2.1 hR₂
  have hlocR₂ : IsLocalSubalgebra R₂ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec hB hA₂
  obtain ⟨R₀, hR₀, hd₀⟩ := hGS.2.2.2.1 R₂ hR₂
  obtain ⟨g, hg⟩ := (hGS.2.2.2.2 R₂ hR₂).2.2
  have e1 := pullback_eq_spanIn_of_dominates p F.var F.π hlocR' hR₀ (dominates_trans p hd hd₀)
  have e2 := pullback_eq_spanIn_of_dominates p F.var F.π hlocR₂ hR₀ hd₀
  have hP : pullback F.X F.π R' = spanIn R' {g} := by
    rw [e1, ← LogBlowupSequence.spanIn_spanIn_of_le hd.1 (F.π R₀), ← e2, hg, LogBlowupSequence.spanIn_spanIn_of_le hd.1]
  exact exists_pow_mem_spanIn_of_singleton_subset_radicalIn p hP hrad

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RadicalPullbackPowers
