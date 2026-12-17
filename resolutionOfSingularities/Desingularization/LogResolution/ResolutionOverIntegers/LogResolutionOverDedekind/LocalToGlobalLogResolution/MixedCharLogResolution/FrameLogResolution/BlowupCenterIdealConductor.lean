import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PullbackBoundaryGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ spanIn R Y) : spanIn R X ⊆ spanIn R Y :=
  fun _ hx => (Submodule.span_le.2 h) hx

theorem spanIn_mul_mul_eq_span_mul_mul (R : Subalgebra k K) (X Y Z : Set K) :
    spanIn R (X * Y * Z) =
      ((Submodule.span R X * Submodule.span R Y * Submodule.span R Z : Submodule R K) : Set K) := by
  unfold spanIn
  rw [Submodule.span_mul_span, Submodule.span_mul_span]

theorem mul_mul_mem_spanIn_mul_mul {R : Subalgebra k K} {X Y Z : Set K} {a b c : K} (ha : a ∈ spanIn R X) (hb : b ∈ spanIn R Y)
    (hc : c ∈ spanIn R Z) : a * b * c ∈ spanIn R (X * Y * Z) := by
  rw [spanIn_mul_mul_eq_span_mul_mul]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul ha hb) hc

theorem span_eq_span_of_spanIn_eq {R : Subalgebra k K} {X Y : Set K} (h : spanIn R X = spanIn R Y) :
    Submodule.span R X = Submodule.span R Y := SetLike.coe_injective h

theorem spanIn_mul_mul_eq_singleton {R : Subalgebra k K} {X Y Z : Set K} {a b c : K} (hX : spanIn R X = spanIn R {a})
    (hY : spanIn R Y = spanIn R {b}) (hZ : spanIn R Z = spanIn R {c}) :
    spanIn R (X * Y * Z) = spanIn R {a * b * c} := by
  rw [spanIn_mul_mul_eq_span_mul_mul, span_eq_span_of_spanIn_eq hX, span_eq_span_of_spanIn_eq hY, span_eq_span_of_spanIn_eq hZ, Submodule.span_mul_span,
    Submodule.span_mul_span, Set.singleton_mul_singleton, Set.singleton_mul_singleton]
  rfl

theorem exists_spanIn_eq_singleton_of_spanIn_mul_mul_eq (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {X Y Z : Set K} {j : K}
    (hj : j ≠ 0) (h : spanIn R (X * Y * Z) = spanIn R {j}) :
    ∃ g ∈ Z, g ≠ 0 ∧ spanIn R Z = spanIn R {g} := by
  have h1 : Submodule.span R Z * (Submodule.span R X * Submodule.span R Y) = Submodule.span R {j} := by
    rw [mul_comm, ← span_eq_span_of_spanIn_eq (R := R) h, ← Submodule.span_mul_span, ← Submodule.span_mul_span]
  obtain ⟨a, ha, hZ⟩ := hb.princ_factor hR hj h1
  exact hb.gen_of_princ hR ha (congrArg (fun M : Submodule R K => (M : Set K)) hZ)

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem spanIn_blowupCenterIdeal_eq_spanIn_mul {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O)
    {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hSA : S ∈ spec (residueSubalgebra h.O h.ρ A)) {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    {G : Set h.KH} (hG : G ⊆ normalization (residueSubalgebra h.O h.ρ A))
    (hMG : ∀ T ∈ spec (normalization (residueSubalgebra h.O h.ρ A)), MM T = spanIn T G)
    {R' T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hNR : normalization S ≤ R') (hT : T ∈ h.FH.X) (hTS : Dominates T S)
    (hTR : T ≤ R') : spanIn R' (h.blowupCenterIdeal MM S) = spanIn R' (pullbackBoundaryGenerators h S * conductor S * G) := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  have hAS : residueSubalgebra h.O h.ρ A ≤ S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hSA
  have hB0N : normalization (residueSubalgebra h.O h.ρ A) ≤ normalization S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_mono hb hAS
  have hGo : G ⊆ normalizationPushforward h.FH.X MM S := fun g hg => ⟨hB0N (hG hg), fun T'' hT'' hd => by
    rw [hMG T'' (mem_spec_normalization_residueSubalgebra h hA hAW hAO hT'' (hAS.trans hd.1))]
    exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hg⟩
  have hP3J : pullbackBoundaryGenerators h S * conductor S * G ⊆ h.blowupCenterIdeal MM S := by
    rintro _ ⟨_, ⟨a, ha, c, hc, rfl⟩, g, hg, rfl⟩
    exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ⟨a, NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ha, c, hc, g, hGo hg, rfl⟩
  apply subset_antisymm
  · apply spanIn_subset_spanIn_of_subset
    intro z hz
    have hX : ∀ x ∈ {x | ∃ a ∈ h.boundaryIdealOnClosure S, ∃ c ∈ conductor S, ∃ y ∈ normalizationPushforward h.FH.X MM S, x = a * c * y},
        x ∈ spanIn R' (pullbackBoundaryGenerators h S * conductor S * G) := by
      rintro x ⟨a, ha, c, hc, y, hy, rfl⟩
      apply mul_mul_mem_spanIn_mul_mul
      · exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono (hTS.1.trans hTR) ha
      · exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hc
      · have hyT := hy.2 T hT hTS
        rw [hMG T (mem_spec_normalization_residueSubalgebra h hA hAW hAO hT (hAS.trans hTS.1))] at hyT
        exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hTR hyT
    exact spanIn_subset_spanIn_of_subset hX (NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hNR hz)
  · exact spanIn_subset_spanIn_of_subset (fun x hx => NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ (hP3J hx))

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem mul_conductor_mul_subset_blowupCenterIdeal {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa) (hAO : A ≤ h.O)
    {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hSA : S ∈ spec (residueSubalgebra h.O h.ρ A)) {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    {G : Set h.KH} (hG : G ⊆ normalization (residueSubalgebra h.O h.ρ A))
    (hMG : ∀ T ∈ spec (normalization (residueSubalgebra h.O h.ρ A)), MM T = spanIn T G) :
    pullbackBoundaryGenerators h S * conductor S * G ⊆ h.blowupCenterIdeal MM S := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  have hAS : residueSubalgebra h.O h.ρ A ≤ S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.le_of_mem_spec hSA
  have hB0N : normalization (residueSubalgebra h.O h.ρ A) ≤ normalization S := NormalizedBlowupHypotheses.NormalizedBlowupProperties.normalization_mono hb hAS
  have hGo : G ⊆ normalizationPushforward h.FH.X MM S := fun g hg => ⟨hB0N (hG hg), fun T'' hT'' hd => by
    rw [hMG T'' (mem_spec_normalization_residueSubalgebra h hA hAW hAO hT'' (hAS.trans hd.1))]
    exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ hg⟩
  rintro _ ⟨_, ⟨a, ha, c, hc, rfl⟩, g, hg, rfl⟩
  exact NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ⟨a, NormalizedBlowupHypotheses.NormalizedBlowupProperties.subset_spanIn _ _ ha, c, hc, g, hGo hg, rfl⟩

theorem mul_mem_blowupCenterIdeal_of_mem_normalization {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {y x : h.KH}
    (hy : y ∈ normalization S) (hx : x ∈ h.blowupCenterIdeal MM S) : y * x ∈ h.blowupCenterIdeal MM S :=
  Submodule.smul_mem _ (⟨y, hy⟩ : normalization S) hx

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing
