import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FiniteDivisorIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Submodule

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

def ComponentIdealPrincipal (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ →
    ∀ R ∈ h.Wa, (1 : K) ∉ pullback h.F.X h.F.π R → ∀ i, ∀ O' ∈ h.D i, R ≤ O' →
      ∃ t : K, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O'} R = spanIn R {t}

def ExistsUnitInIdealAt (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ →
    ∀ R ∈ h.Wa, R ≤ h.O → (1 : K) ∉ pullback h.F.X h.F.π R → h.OffOtherComponents R → ∃ x ∈ JJ R, IsUnitIn h.O x

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem isLocalSubalgebra_of_mem_divisors {h : ComponentSetting p K} {i : Fin (h.m + 1)} {O' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hO' : O' ∈ h.D i) :
    IsLocalSubalgebra O' :=
  ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).val ((h.dd.1 i).2 O' hO').2.1.1).1

section
variable {h : ComponentSetting p K} {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (H : BlowupHypotheses h j0 MM JJ)
  {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAW : spec A ⊆ h.Wa)
  {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ spec A) (hRO : R ≤ h.O) (hRZ : (1 : K) ∉ pullback h.F.X h.F.π R)
include H hA hAW hR hRO hRZ

theorem exists_isUnitIn_offOtherComponents : ∃ f ∈ A, IsUnitIn R f ∧ ∀ R'' ∈ spec A, IsUnitIn R'' f → h.OffOtherComponents R'' := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  obtain ⟨f, hfA, hfU, hf⟩ := exists_isUnitIn_forall_not_le_of_finite hb hR (Ds := h.D 0 \ {h.O}) ((h.dd.1 0).1.diff)
    (fun O' hO' hle => H.sep R (hAW hR) O' hO'.1 hO'.2 ⟨hRO, hle⟩)
  exact ⟨f, hfA, hfU, fun R'' hR'' hfR'' O' hO' hne => hf R'' hR'' hfR'' O' ⟨hO', hne⟩⟩

theorem exists_isUnitIn_divisorIdeal_component_principal [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (hP : ComponentIdealPrincipal.{u} p) :
    ∃ f ∈ A, IsUnitIn R f ∧ ∃ a ∈ A, ∀ R'' ∈ spec A, IsUnitIn R'' f → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {h.O} R'' = spanIn R'' {a} := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hAO : A ≤ h.O := (NormalizedBlowupProperties.le_of_mem_spec hR).trans hRO
  obtain ⟨T, hTA, hTf, hT⟩ := exists_finite_divisorIdeal_eq_spanIn hb hA hAO (isLocalSubalgebra_of_mem_divisors h.hO)
  obtain ⟨t, ht⟩ := hP K h j0 MM JJ H R (hAW hR) hRZ 0 h.O h.hO hRO
  obtain ⟨f, hfA, hfU, a, haA, hfa⟩ := exists_isUnitIn_spanIn_singleton_of_eq hb hR hTf hTA hT ht
  exact ⟨f, hfA, hfU, a, haA, hfa⟩

theorem exists_isUnitIn_pullback_boundaryIdeal_principal : ∃ f ∈ A, IsUnitIn R f ∧ ∃ a ∈ A, ∀ R'' ∈ spec A, IsUnitIn R'' f →
    pullback h.F.X h.F.π R'' = spanIn R'' {a} := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hI : IsCoherentIdeal h.Wa (pullback h.F.X h.F.π) := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).2.2.2.1.1
  obtain ⟨T, hTf, hTA, -, hT⟩ := hI A hA hAW
  obtain ⟨t, ht⟩ := H.pr R (hAW hR)
  obtain ⟨f, hfA, hfU, a, haA, hfa⟩ := exists_isUnitIn_spanIn_singleton_of_eq hb hR hTf hTA hT ht
  exact ⟨f, hfA, hfU, a, haA, hfa⟩

theorem exists_isUnitIn_divisorIdeal_divisors_principal [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (hP : ComponentIdealPrincipal.{u} p) (i : Fin h.m) :
    ∃ f ∈ A, IsUnitIn R f ∧ ∃ a ∈ A, ∀ R'' ∈ spec A, IsUnitIn R'' f →
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D i.succ \ {h.O}) R'' = spanIn R'' {a} := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hAR : A ≤ R := NormalizedBlowupProperties.le_of_mem_spec hR
  obtain ⟨f1, hf1A, hf1U, hf1⟩ := exists_isUnitIn_forall_not_le_of_finite hb hR
    (Ds := {O' | O' ∈ h.D i.succ \ {h.O} ∧ ¬ R ≤ O'})
    (((h.dd.1 i.succ).1.diff).subset fun O' hO' => hO'.1) (fun O' hO' => hO'.2)
  have hthrough : ∀ R'' ∈ spec A, IsUnitIn R'' f1 → ∀ O'' ∈ h.D i.succ \ {h.O}, R'' ≤ O'' → R ≤ O'' :=
    fun R'' hR'' hu O'' hO'' hle => by
      by_contra hn
      exact hf1 R'' hR'' hu O'' ⟨hO'', hn⟩ hle
  by_cases hex : ∃ O' ∈ h.D i.succ \ {h.O}, R ≤ O'
  · obtain ⟨O', hO', hRO'⟩ := hex
    obtain ⟨T, hTA, hTf, hT⟩ := exists_finite_divisorIdeal_eq_spanIn hb hA (hAR.trans hRO') (isLocalSubalgebra_of_mem_divisors hO'.1)
    obtain ⟨t, ht⟩ := hP K h j0 MM JJ H R (hAW hR) hRZ i.succ O' hO'.1 hRO'
    obtain ⟨f2, hf2A, hf2U, a, haA, hfa⟩ := exists_isUnitIn_spanIn_singleton_of_eq hb hR hTf hTA hT ht
    refine ⟨f1 * f2, mul_mem hf1A hf2A, isUnitIn_mul hf1U hf2U, a, haA, fun R'' hR'' hu => ?_⟩
    have hAR'' : A ≤ R'' := NormalizedBlowupProperties.le_of_mem_spec hR''
    have hu1 := isUnitIn_left_of_mul (hAR'' hf1A) (hAR'' hf2A) hu
    have hu2 := isUnitIn_right_of_mul (hAR'' hf1A) (hAR'' hf2A) hu
    rw [← hfa R'' hR'' hu2]
    ext x
    constructor
    · rintro ⟨hxR, hx⟩
      exact ⟨hxR, fun O'' hO'' hle => hx O'' (Set.mem_singleton_iff.1 hO'' ▸ hO') hle⟩
    · rintro ⟨hxR, hx⟩
      refine ⟨hxR, fun O'' hO'' hle => ?_⟩
      have hRO'' := hthrough R'' hR'' hu1 O'' hO'' hle
      have heq : O'' = O' := (H.snc R (hAW hR) hRZ).2 i ⟨hO''.1, hRO''⟩ ⟨hO'.1, hRO'⟩
      exact hx O'' (Set.mem_singleton_iff.2 heq) hle
  · push_neg at hex
    refine ⟨f1, hf1A, hf1U, 1, one_mem _, fun R'' hR'' hu => ?_⟩
    ext x
    constructor
    · rintro ⟨hxR, -⟩
      exact mem_span_singleton.2 ⟨⟨x, hxR⟩, by show x * 1 = x; rw [mul_one]⟩
    · intro hx
      obtain ⟨r, hr⟩ := mem_span_singleton.1 hx
      have hxR : x ∈ R'' := by
        rw [← hr]
        show (r : K) * 1 ∈ R''
        rw [mul_one]
        exact r.2
      exact ⟨hxR, fun O'' hO'' hle => absurd (hthrough R'' hR'' hu O'' hO'' hle) (hex O'' hO'')⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover
