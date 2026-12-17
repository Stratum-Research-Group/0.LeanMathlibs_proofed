import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ValuationBoundedSetsFromParts
import Desingularization.FunctorialResolution.BlowupChartFiniteness.DenominatorIdeal
import Desingularization.FunctorialResolution.BlowupChartFiniteness.Gluing
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentOnGeneratorCharts
import Desingularization.FunctorialResolution.ValuativeIdealBounds.Defs
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NonZeroDivisorsAndSpans
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NormsOfPowers
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.PointExtension
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartFractionRings.JacobianValueAttachment
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private lemma mem_nonZeroDivisors_of_isUnit (X : Subalgebra A K) {z : K} (hz : z ∈ X) (hu : IsUnit z) :
    (⟨z, hz⟩ : X) ∈ nonZeroDivisors X := by
  refine _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.mem_nonZeroDivisors_of_forall_mul fun y hy => ?_
  have h : (y : K) * z = 0 := congrArg Subtype.val hy
  exact Subtype.ext (by simpa using hu.mul_left_eq_zero.1 h)

private lemma isFractionRing_of_exists_unit_denominator (hK : ∀ z : K, z ∈ nonZeroDivisors K → IsUnit z) (R : Subalgebra A K)
    (hfr : ∀ y : K, ∃ a ∈ R, ∃ b ∈ R, IsUnit b ∧ y * b = a) : IsFractionRing R K := by
  refine (isLocalization_iff (nonZeroDivisors R) K).2 ⟨fun y => ?_, fun z => ?_, fun {a b} h => ?_⟩
  · show IsUnit ((y : R) : K)
    refine hK _ (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.mem_nonZeroDivisors_of_forall_mul fun z hz => ?_)
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := hfr z
    have h1 : (⟨a, ha⟩ : R) * (y : R) = 0 := Subtype.ext (by
      show a * ((y : R) : K) = 0
      rw [← hab, mul_right_comm, hz, zero_mul])
    have h2 : (⟨a, ha⟩ : R) = 0 := (mem_nonZeroDivisors_iff.1 y.2).2 _ h1
    have h3 : z * b = 0 := by rw [hab]; exact congrArg Subtype.val h2
    exact hbu.mul_left_eq_zero.1 h3
  · obtain ⟨a, ha, b, hb, hbu, hab⟩ := hfr z
    exact ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_isUnit R hb hbu⟩), hab⟩
  · exact ⟨1, by rw [Subtype.ext (h : (a : K) = b)]⟩

private lemma exists_unit_denominator_mono {R R' : Subalgebra A K} (hRR : R ≤ R')
    (hfr : ∀ y : K, ∃ a ∈ R, ∃ b ∈ R, IsUnit b ∧ y * b = a) :
    ∀ y : K, ∃ a ∈ R', ∃ b ∈ R', IsUnit b ∧ y * b = a := fun y =>
  (hfr y).elim fun a h => h.elim fun ha h => h.elim fun b h => h.elim fun hb h => ⟨a, hRR ha, b, hRR hb, h⟩

private lemma mem_adjoinInverse_of_isIntegral {Y : Subalgebra A K} (hY : ∀ z : K, IsIntegral Y z → z ∈ Y) {t : K} (ht : t ∈ Y)
    (htu : IsUnit t) (z : K) (hz : IsIntegral (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Y t) z) : z ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Y t := by
  letI : Algebra Y (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Y t) := (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.le_localization Y t)).toAlgebra
  haveI := _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_isLocalization ht htu
  haveI : IsScalarTower Y (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Y t) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (⟨t, ht⟩ : Y)) z hz
  have h1 : (⟨t, ht⟩ : Y) ^ N • z ∈ Y := hY _ hN
  have h2 : (⟨t, ht⟩ : Y) ^ N • z = t ^ N * z := by
    rw [Submonoid.smul_def, Algebra.smul_def]; rfl
  rw [h2] at h1
  have hinv : Ring.inverse t ^ N ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Y t := pow_mem (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization Y t) N
  have h3 : z = Ring.inverse t ^ N * (t ^ N * z) := by
    rw [← mul_assoc, ← mul_pow, mul_comm (Ring.inverse t), Ring.mul_inverse_cancel t htu, one_pow, one_mul]
  rw [h3]; exact mul_mem hinv (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.mem_localization_of_mem h1)

end

private theorem jacobianValueSet_localization_of_setup {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    (hK : ∀ z : K, z ∈ nonZeroDivisors K → IsUnit z) (hft : Algebra.FiniteType k A) {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ}
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] {S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m} {T6 : S.TubeCover} {hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ}
    {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)} {ι Λ : Type} [Fintype ι] [Fintype Λ] {Ach : ι → Subalgebra k S.AmbientFunctionField}
    {ci cj : Λ → ι} {hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {k₀ d : ℕ}
    (hP : _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d) (Xg : Subalgebra A K) (hcl : ∀ z : K, IsIntegral Xg z → z ∈ Xg)
    (hfg : Xg.FG) (hfr : ∀ y : K, ∃ a ∈ Xg, ∃ b ∈ Xg, IsUnit b ∧ y * b = a) {s₀ : A} (hs₀ : s₀ ∈ Q.baseIdeal ^ (k₀ * d)) (hs₀n : IsUnit (algebraMap A K s₀)) {t₀ : K} (ht₀ : t₀ ∈ Xg)
    (ht₀s : (⟨t₀, ht₀⟩ : Xg) ∈ Ideal.span {z : Xg | ∃ b ∈ Q.baseIdeal, (z : K) = algebraMap A K b})
    (hAtt : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
      (P₀ : Xg →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
      ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
        ∃ h : Xg, (h : K) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d Xg ∧
          _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ h))
    (hLift : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : Xg →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ,
      (∀ a : k, η ⟨algebraMap A K (algebraMap k A a), Subalgebra.algebraMap_mem _ _⟩ = algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) a) →
      η ⟨algebraMap A K s₀, Subalgebra.algebraMap_mem _ _⟩ ≠ 0 → _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨t₀, ht₀⟩) < 1 →
      ∃ P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P (η ⟨t₀, ht₀⟩) ∧ _root_.Desingularization.FunctorialResolution.PointLiesOver P η)
    {x : K} (hx : x ∈ Xg) (hxK : x ∈ nonZeroDivisors K) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) = (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d Xg) : Set K) := by
  have hxu := hK x hxK
  ext f
  constructor
  · rintro ⟨hfX, hV⟩
    letI : Algebra k (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) := ((algebraMap A (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x)).comp (algebraMap k A)).toAlgebra
    haveI : IsScalarTower k A (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hXfg : (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x).FG := by
      have h1 : (Algebra.adjoin A (Xg : Set K)).FG := by rw [Algebra.adjoin_eq]; exact hfg
      exact _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.adjoin_union_finite_fg h1 (Set.finite_singleton _)
    haveI hnoeth : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.isNoetherianRing_of_fg k hft _ hXfg
    haveI : IsFractionRing (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) K := isFractionRing_of_exists_unit_denominator hK (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) (exists_unit_denominator_mono (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.le_localization Xg x) hfr)
    haveI : IsIntegrallyClosed (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) :=
      (isIntegrallyClosed_iff K).2 fun {z} hz => ⟨⟨z, mem_adjoinInverse_of_isIntegral hcl hx hxu z hz⟩, rfl⟩
    haveI : Algebra.FiniteType A (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) := (Subalgebra.fg_iff_finiteType _).1 hXfg
    have hft' : Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) := Algebra.FiniteType.trans hft inferInstance
    let ιX : Xg →ₐ[A] _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x := Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.le_localization Xg x)
    let T : _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x := ⟨algebraMap A K s₀, Subalgebra.algebraMap_mem _ s₀⟩
    have hTn : T ∈ nonZeroDivisors (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) := mem_nonZeroDivisors_of_isUnit _ _ hs₀n
    have hs₀J : (⟨algebraMap A K s₀, Subalgebra.algebraMap_mem _ s₀⟩ : Xg) ∈ _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d Xg := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.algebraMap_mem_valuativeIdeal_of_mem_pow hP Xg hs₀
    let bb : Ideal (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) := Ideal.map ιX (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d Xg)
    have hTbb : T ∈ bb := Ideal.mem_map_of_mem ιX hs₀J
    let aa : Ideal (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) := Ideal.span {⟨f, hfX⟩, T}
    have hTaa : T ∈ aa := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hfaa : (⟨f, hfX⟩ : _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) ∈ aa := Ideal.subset_span (Set.mem_insert _ _)
    have hpts : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnArc k κ (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) T,
        _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (aa : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x)) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (bb : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x)) := by
      intro κ _ _ hκ y
      have hB : BddAbove ((fun a => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y.toAlgHom a)) '' (bb : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x))) :=
        ⟨1, by rintro _ ⟨_, _, rfl⟩; exact _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _⟩
      have hM0 : 0 ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (bb : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x)) := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _)
      have hmem : ∀ b ∈ bb, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y.toAlgHom b) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (bb : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x)) := fun b hb => le_csSup hB ⟨b, hb, rfl⟩
      let η : Xg →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := y.toAlgHom.toRingHom.comp ιX.toRingHom
      have hfM : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y.toAlgHom ⟨f, hfX⟩) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (bb : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x)) := by
        have hηk : ∀ a : k, η ⟨algebraMap A K (algebraMap k A a), Subalgebra.algebraMap_mem _ _⟩ =
            algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) a := fun a => y.toAlgHom.commutes a
        have hηs : η ⟨algebraMap A K s₀, Subalgebra.algebraMap_mem _ _⟩ ≠ 0 := y.parameter_ne_zero
        by_cases ht1 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨t₀, ht₀⟩) < 1
        · obtain ⟨P, hG, hO⟩ := hLift κ hκ η hηk hηs ht1
          have hxunit : IsUnit (η ⟨x, hx⟩) := by
            have : IsUnit (ιX ⟨x, hx⟩) := ⟨⟨ιX ⟨x, hx⟩, ⟨_, _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization Xg x⟩,
              Subtype.ext (Ring.mul_inverse_cancel x hxu), Subtype.ext (Ring.inverse_mul_cancel x hxu)⟩, rfl⟩
            exact this.map y.toAlgHom.toRingHom
          obtain ⟨P₁, hP₁, hO₁⟩ := _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.exists_point_extension_to_localization P η hO hx hxu hxunit
          have hP₁y : P₁ = y.toAlgHom.toRingHom := by
            letI : Algebra Xg (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) := (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.le_localization Xg x)).toAlgebra
            haveI := _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.localization_isLocalization hx hxu
            exact IsLocalization.ringHom_ext (Submonoid.powers (⟨x, hx⟩ : Xg)) (RingHom.ext fun z => hP₁ z)
          obtain ⟨i₀, y', hy', h, hhJ, hle⟩ := hAtt κ hκ P _ η hG hO
          have hf1 := hV κ hκ P _ P₁ hG hO₁ i₀ y' hy'
          rw [hP₁y] at hf1
          obtain ⟨hh, hhV⟩ := hhJ
          have hhbb : ιX h ∈ bb := Ideal.mem_map_of_mem ιX (show h ∈ _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d Xg from hhV)
          calc _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y.toAlgHom ⟨f, hfX⟩) ≤ _ := hf1
            _ ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η h) := hle
            _ ≤ _ := hmem _ hhbb
        · by_contra hlt
          push Not at hlt
          have hM1 : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (bb : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x)) < 1 := hlt.trans_le (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one _)
          have hbound : ∀ b ∈ Q.baseIdeal, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨algebraMap A K b, Subalgebra.algebraMap_mem _ b⟩) ^ (k₀ * d) ≤
              _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (bb : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x)) := by
            intro b hb
            have hbJ := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.algebraMap_mem_valuativeIdeal_of_mem_pow hP Xg (Ideal.pow_mem_pow hb (k₀ * d))
            have h1 := hmem _ (Ideal.mem_map_of_mem ιX hbJ)
            have hpow : (⟨algebraMap A K (b ^ (k₀ * d)), Subalgebra.algebraMap_mem _ _⟩ : Xg) =
                (⟨algebraMap A K b, Subalgebra.algebraMap_mem _ b⟩ : Xg) ^ (k₀ * d) := Subtype.ext (by simp)
            rw [hpow, map_pow, map_pow, _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.norm_pow_eq] at h1
            exact h1
          have hn0 : k₀ * d ≠ 0 := fun h0 => by
            have := hbound 0 Q.baseIdeal.zero_mem
            rw [h0, pow_zero] at this; linarith
          have hr0 : 0 ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (bb : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x)) ^ (((k₀ * d : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hM0 _
          have hr1 : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (bb : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x)) ^ (((k₀ * d : ℕ) : ℝ)⁻¹) < 1 :=
            Real.rpow_lt_one hM0 hM1 (by positivity)
          have hS : Ideal.span {z : Xg | ∃ b ∈ Q.baseIdeal, (z : K) = algebraMap A K b} ≤ _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.normBallIdeal η _ hr0 := by
            rw [Ideal.span_le]
            rintro z ⟨b, hb, hzb⟩
            obtain rfl : z = ⟨algebraMap A K b, Subalgebra.algebraMap_mem _ b⟩ := Subtype.ext hzb
            show _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η _) ≤ _
            calc _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η _) = (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η _) ^ (k₀ * d)) ^ (((k₀ * d : ℕ) : ℝ)⁻¹) :=
                  (Real.pow_rpow_inv_natCast (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) hn0).symm
              _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) _) (hbound b hb) (by positivity)
          have h3 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨t₀, ht₀⟩) ≤ _ := hS ht₀s
          linarith [_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one (η ⟨t₀, ht₀⟩), not_lt.1 ht1]
      refine Real.sSup_le ?_ hM0
      rintro _ ⟨a, ha, rfl⟩
      have hle : aa ≤ _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.normBallIdeal y.toAlgHom.toRingHom _ hM0 := by
        rw [Ideal.span_le]
        rintro z (rfl | rfl)
        · exact hfM
        · exact hmem T hTbb
      exact hle ha
    have key := (_root_.Desingularization.FunctorialResolution.FormalTubes.valuative_criterion_integralClosure k (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) T aa bb hnoeth inferInstance hft' hTn ⟨1, by rwa [pow_one]⟩
      ⟨1, by rwa [pow_one]⟩).1 hpts hfaa
    obtain ⟨N, hN, hicl⟩ := _root_.Desingularization.FunctorialResolution.BlowupChartFiniteness.exists_pow_mul_mem_integralClosureIdeal hx hxu (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d Xg) ⟨f, hfX⟩ key
    rw [_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.integralClosure_valuativeIdeal_eq] at hicl
    have hfeq : f = Ring.inverse x ^ N * (x ^ N * f) := by
      rw [← mul_assoc, ← mul_pow, Ring.inverse_mul_cancel x hxu, one_pow, one_mul]
    have h2 := Submodule.smul_mem (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d Xg))
      (⟨Ring.inverse x ^ N, pow_mem (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.inverse_mem_localization Xg x) N⟩ : _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) (Submodule.subset_span ⟨hN, hicl⟩)
    rw [Algebra.smul_def] at h2
    rw [hfeq]; exact h2
  · intro hf
    have hfX : f ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x := by
      refine Submodule.span_induction (p := fun f _ => f ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) (by intro z hz; exact _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.le_localization Xg x hz.1)
        (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun a z _ hz => ?_) hf
      rw [Algebra.smul_def]; exact mul_mem a.2 hz
    have hsp : f ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) (Subtype.val '' (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x) : Set (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg x))) := by
      refine Submodule.span_mono (fun z hz => ?_) hf
      obtain ⟨hz', hV'⟩ := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationSet_mono S Ach J d (_root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.le_localization Xg x) hz
      exact ⟨⟨z, hz'⟩, hV', rfl⟩
    have h2 := (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.mem_span_image_val_iff _ _ hfX).1 hsp
    rw [Ideal.span_eq] at h2
    exact ⟨hfX, h2⟩

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private lemma mul_inverse_mem_chart {mc : ℕ} (cc : Fin mc → K) (u : K) {b : K} (hb : b ∈ Submodule.span A (Set.range cc)) :
    b * Ring.inverse u ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc u := by
  refine Submodule.span_induction (p := fun b _ => b * Ring.inverse u ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc u) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨j, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_relIntegralClosure _ (Algebra.subset_adjoin (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩))
  · rw [zero_mul]; exact zero_mem _
  · intro x y _ _ hx hy; rw [add_mul]; exact add_mem hx hy
  · intro a x _ hx
    rw [Algebra.smul_def, mul_assoc]
    exact mul_mem (Subalgebra.algebraMap_mem _ a) hx

private lemma mul_ofIdeal_le_self (𝔈 : Submodule A K) (IS : Ideal A) : 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ≤ 𝔈 :=
  Submodule.mul_le.2 fun a ha w hw => by
    obtain ⟨b, _, rfl⟩ := Submodule.mem_map.1 hw
    rw [Algebra.linearMap_apply, mul_comm, ← Algebra.smul_def]; exact 𝔈.smul_mem b ha

private lemma pow_mul_pow_mem {X : Subalgebra A K} {𝔈 : Submodule A K} {ic : K} (h1 : ∀ z ∈ 𝔈, z * ic ∈ X) (n : ℕ) :
    ∀ z ∈ 𝔈 ^ n, z * ic ^ n ∈ X := by
  induction n with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hz
    rw [pow_zero, mul_one]; exact X.algebraMap_mem a
  | succ n ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · have h := mul_mem (ih a ha) (h1 b hb)
      have heq : a * b * ic ^ (n + 1) = a * ic ^ n * (b * ic) := by ring
      rw [heq]; exact h
    · rw [add_mul]; exact add_mem hx hy

private lemma exists_unit_denominator_of_ratios_mem {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) {X : Subalgebra A K}
    {c : K} (hcu : IsUnit c) (h1 : ∀ z ∈ 𝔈, z * Ring.inverse c ∈ X) :
    ∀ y : K, ∃ a ∈ X, ∃ b ∈ X, IsUnit b ∧ y * b = a := by
  intro y
  obtain ⟨n, x₁, x₂, hx₁, hx₂, hu₂, hy⟩ := hR.2.2.2.2.2.2.2.2 y
  have hicu : IsUnit (Ring.inverse c) := IsUnit.of_mul_eq_one c (Ring.inverse_mul_cancel c hcu)
  exact ⟨_, pow_mul_pow_mem h1 n x₁ hx₁, _, pow_mul_pow_mem h1 n x₂ hx₂, hu₂.mul (hicu.pow n), by rw [← mul_assoc, hy]⟩

variable {k : Type u} [Field k] [Algebra k A] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} {s : Finset ℕ}
  {e : ℕ → K} {mc : ℕ} {cc : Fin mc → K} {c c' : K} {hc : c ∈ Q.piece (0 + 1, 0)} {hc' : c' ∈ Q.piece (0, 0 + 1)}
  {hu : IsUnit (c * c')} {ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'}
  {g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')}

private lemma chart_le_extendedChart : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') ≤ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g :=
  fun _ hz => _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_relIntegralClosure _ (Algebra.subset_adjoin (Or.inl hz))

private lemma mul_inverse_mem_extendedChart (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS))
    (hc'I : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) {z : K} (hz : z ∈ 𝔈) : z * Ring.inverse c ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := by
  have hcu : IsUnit c := isUnit_of_mul_isUnit_left hu
  have hc'u : IsUnit c' := isUnit_of_mul_isUnit_right hu
  have hinv : Ring.inverse (c * c') = Ring.inverse c * Ring.inverse c' := by
    refine hu.mul_left_cancel ?_
    rw [Ring.mul_inverse_cancel _ hu]
    calc (1 : K) = (c * Ring.inverse c) * (c' * Ring.inverse c') := by
          rw [Ring.mul_inverse_cancel _ hcu, Ring.mul_inverse_cancel _ hc'u, one_mul]
      _ = c * c' * (Ring.inverse c * Ring.inverse c') := by ring
  have heq : z * Ring.inverse c = z * c' * Ring.inverse (c * c') := by
    rw [hinv]
    calc z * Ring.inverse c = z * Ring.inverse c * (c' * Ring.inverse c') := by
          rw [Ring.mul_inverse_cancel _ hc'u, mul_one]
      _ = _ := by ring
  rw [heq]
  exact chart_le_extendedChart (mul_inverse_mem_chart cc _ (by rw [hspan]; exact Submodule.mul_mem_mul hz hc'I))

private lemma ratio_mem_extendedChart (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS))
    (hc'I : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) : c' * Ring.inverse c ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g :=
  mul_inverse_mem_extendedChart hspan hc'I (mul_ofIdeal_le_self 𝔈 IS hc'I)

private lemma ratio_mem_span_baseIdeal (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS))
    (hc'I : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) :
    (⟨_, ratio_mem_extendedChart hspan hc'I⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) ∈
      Ideal.span {z : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g | ∃ b ∈ IS, (z : K) = algebraMap A K b} := by
  have key : ∀ z ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS, ∃ hz : z * Ring.inverse c ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g,
      (⟨_, hz⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) ∈ Ideal.span {z : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g | ∃ b ∈ IS, (z : K) = algebraMap A K b} := by
    intro z hz
    refine Submodule.mul_induction_on hz (fun a ha w hw => ?_) (fun x y hx hy => ?_)
    · obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hw
      have h1 : a * Ring.inverse c ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := mul_inverse_mem_extendedChart hspan hc'I ha
      have heq : a * Algebra.linearMap A K b * Ring.inverse c = (a * Ring.inverse c) * algebraMap A K b := by
        rw [Algebra.linearMap_apply]; ring
      have hm : a * Algebra.linearMap A K b * Ring.inverse c ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := by
        rw [heq]; exact mul_mem h1 (Subalgebra.algebraMap_mem _ b)
      refine ⟨hm, ?_⟩
      have : (⟨_, hm⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) = ⟨_, h1⟩ * ⟨algebraMap A K b, Subalgebra.algebraMap_mem _ b⟩ := Subtype.ext heq
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, hb, rfl⟩)
    · refine hx.elim fun hx1 hx2 => hy.elim fun hy1 hy2 => ?_
      have heq : (x + y) * Ring.inverse c = x * Ring.inverse c + y * Ring.inverse c := add_mul _ _ _
      have hm : (x + y) * Ring.inverse c ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := by rw [heq]; exact add_mem hx1 hy1
      refine ⟨hm, ?_⟩
      have : (⟨_, hm⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) = ⟨_, hx1⟩ + ⟨_, hy1⟩ := Subtype.ext heq
      rw [this]; exact add_mem hx2 hy2
  exact (key c' hc'I).snd

end

end

end

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jacobianValueSet_localization_of_attachment : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ValuationBoundedSetLocalizesOfParts.{u} := by
  intro hAtt hLift hFG k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hE hE'
    hD hFF hP mc cc hspan hccu c c' hc hc' hc𝔈 hc'I hu ρ hρX g hg hgnz x hx hxK
  have hQIS : Q.baseIdeal = IS := hR.2.2.1.1
  subst hQIS
  refine hR.2.2.2.2.2.1.elim fun gS hgS' => ?_
  have hgS := hgS'.1
  have hgSu := hgS'.2
  haveI : IsArtinianRing K := hR.1
  have hK : ∀ z : K, z ∈ nonZeroDivisors K → IsUnit z := fun z hz => IsArtinianRing.isUnit_of_mem_nonZeroDivisors hz
  have hcu : IsUnit c := isUnit_of_mul_isUnit_left hu
  have hs₀ : gS ^ (k₀ * d + 1) ∈ Q.baseIdeal ^ (k₀ * d) :=
    Ideal.pow_le_pow_right (Nat.le_succ _) (Ideal.pow_mem_pow hgS _)
  have hs₀n : IsUnit (algebraMap A K (gS ^ (k₀ * d + 1))) := by rw [map_pow]; exact hgSu.pow _
  have hcl : ∀ z : K, IsIntegral (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 Q.baseIdeal s e cc c c' hc hc' hu ρ g) z → z ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 Q.baseIdeal s e cc c c' hc hc' hu ρ g :=
    fun z hz => _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.mem_relIntegralClosure_of_isIntegral (fun _ h => h) hz
  exact jacobianValueSet_localization_of_setup hK hft hP _ hcl (hFG k p A K hft hred 𝔈 Q.baseIdeal Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hE hE'
      hD hFF hP mc cc hspan hccu c c' hc hc' hc𝔈 hc'I hu ρ hρX g hg hgnz)
    (exists_unit_denominator_of_ratios_mem hR hcu (fun z hz => mul_inverse_mem_extendedChart hspan hc'I hz)) hs₀ hs₀n (ratio_mem_extendedChart hspan hc'I) (ratio_mem_span_baseIdeal hspan hc'I)
    (fun κ _ _ hκ P t P₀ hG hO => hAtt k p A K hft hred 𝔈 Q.baseIdeal Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hE hE'
      hD hFF hP mc cc hspan hccu c c' hc hc' hc𝔈 hc'I hu ρ hρX g hg hgnz κ hκ P t P₀ hG hO)
    (fun κ _ _ hκ η hk hη ht => hLift k p A K hft hred 𝔈 Q.baseIdeal Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hE hE'
      hD hFF hP mc cc hspan hccu c c' hc hc' hc𝔈 hc'I hu ρ hρX g hg hgnz κ hκ η hk gS hgS hgSu (fun h0 => hη (by
        have hpow : (⟨algebraMap A K (gS ^ (k₀ * d + 1)), Subalgebra.algebraMap_mem _ _⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 Q.baseIdeal s e cc c c' hc hc' hu ρ g) =
            (⟨algebraMap A K gS, Subalgebra.algebraMap_mem _ _⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 Q.baseIdeal s e cc c c' hc hc' hu ρ g) ^ (k₀ * d + 1) := Subtype.ext (by simp)
        rw [hpow, map_pow, h0, zero_pow (Nat.succ_ne_zero _)])) (ratio_mem_extendedChart hspan hc'I) ht)
    hx hxK

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartFractionRings.JacobianValueAttachment
