import Desingularization.FunctorialResolution.ValuativeIdealBounds.ChartLifting.ChartLifting
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

lemma generator_mul_inverse_mem_blowupChart {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (X : Set K) (G : Set K) (g : K) {n : K}
    (hn : n ∈ G) : n * Ring.inverse g ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) X G g := by
  rw [ChainConstruction.normalizedBlowupSubalgebra.eq_1, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (x := (⟨n * Ring.inverse g, Algebra.subset_adjoin (Or.inr ⟨n, hn, rfl⟩)⟩ :
    Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)))

private lemma exists_hom_normalizedBlowupChart_of_dvd {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
    {R : Type u} [CommRing R] [Algebra k R] (y : R →ₐ[k] HahnRing κ) (J : Ideal R) (j : R) (hs : y j ≠ 0)
    (hdiv : ∀ w ∈ J, y j ∣ y w) :
    ∃ η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j →+* HahnRing κ,
      ∀ r, η (algebraMap R _ r) = y r := by
  classical
  let f := algebraMap (HahnRing κ) (FractionRing (HahnRing κ))
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hgen : ∀ x ∈ blowupChart J j, ∃ c, ArcNorms.localizedArc y j hs x = f c := by
    intro x hx
    rw [blowupChart.eq_1] at hx
    refine ArcNorms.localizedArc_mem_range_of_mem_adjoin y hs _ ?_ x hx
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, hc⟩ := hdiv a ha
    have h := ArcNorms.localizedArc_mul_invSelf_pow y hs a 1 c (by rw [pow_one, hc])
    rw [pow_one] at h
    exact ⟨c, h⟩
  have hmem : ∀ z : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j,
      ∃ c, ArcNorms.localizedArc y j hs (z : Localization.Away j) = f c := by
    rintro ⟨x, hx⟩
    rw [_root_.Desingularization.FunctorialResolution.normalizedBlowupChart.eq_1, Subalgebra.mem_restrictScalars,
      mem_integralClosure_iff] at hx
    exact ArcNorms.localizedArc_mem_range_of_isIntegral y hs _ hgen _ hx
  have hspec : ∀ z, f (Classical.choose (hmem z)) = ArcNorms.localizedArc y j hs (z : Localization.Away j) :=
    fun z => (Classical.choose_spec (hmem z)).symm
  refine ⟨{ toFun := fun z => Classical.choose (hmem z),
             map_one' := hf (by rw [hspec, map_one, Subalgebra.coe_one, map_one]),
             map_mul' := fun a b => hf (by rw [hspec, map_mul, hspec, hspec, Subalgebra.coe_mul, map_mul]),
             map_zero' := hf (by rw [hspec, map_zero, Subalgebra.coe_zero, map_zero]),
             map_add' := fun a b => hf (by rw [hspec, map_add, hspec, hspec, Subalgebra.coe_add, map_add]) }, ?_⟩
  intro r
  apply hf
  show f (Classical.choose (hmem _)) = _
  rw [hspec]
  exact ArcNorms.localizedArc_algebraMap y hs r

theorem pointLiftsToChart : PointLiftsToChart.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hrep F ι Λ _ _ Ach ci cj hh Jsh k₀ d s e hR hD _ _
    mc cc hspan _ c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hX g hg hgK toR Tch κ _ _ _ P t P₀ hP hO
  haveI := hft
  have hXs : centerChart (K := K) cc (c * c') ≤ normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := by
    rw [normalizedChartSubalgebra.eq_1]
    exact le_normalizedBlowupSubalgebra _ _ _
  have hW := ChartLifting.exists_lift_on_chart Q hR cc hspan hc hc' hc𝔠 hc'𝔠 hnz P hXs P₀ hO
  let φ : Q.Chart hc hc' →+* HahnRing κ := IsLocalization.Away.lift (Q.generator hc * Q.generator hc') hW
  have hφ : ∀ x, P.eval x = φ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') x) := fun x =>
    (IsLocalization.lift_eq (M := Submonoid.powers (Q.generator hc * Q.generator hc')) (S := Q.Chart hc hc') _ x).symm
  have hgu : IsUnit (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))) :=
    SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hgK
  have hu : ∀ a ∈ Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e),
      awayToFraction (c * c') hnz (a : Localization.Away (algebraMap A K (c * c'))) *
        Ring.inverse (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))) ∈
        normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := by
    intro a ha
    rw [normalizedChartSubalgebra.eq_1]
    exact generator_mul_inverse_mem_blowupChart _ _ _ ⟨a, ha, rfl⟩
  have hrel := fun a ha => ChartLifting.chart_lift_relation Q hR hc𝔠 hc'𝔠 hnz hX P φ hφ hW P₀ hO a g hgu (hu a ha)
  have hmc := NormalizedChartCompatibility.map_comap_weightedFittingIdeal Q hc hc' k S.reesAlgebra_fg s e ρ hX.2.2
  obtain ⟨N, hN⟩ := NormalizedChartIdeals.exists_chartParameter_pow_mem_weightedFittingIdeal k hft hred 𝔠 IS Q hR s e hD hc hc'
  have hT : φ (Q.chartParameter hc hc') = t := by
    have h1 := ChartLifting.eval_inverse_mul Q hc hc' P φ hφ
    have h2 := hP.2.1 0 0 _ hc'
    rw [BigradedData.chartParameter.eq_1, map_mul, ← hφ, map_mul, h2]
    rw [map_mul] at h1
    linear_combination t * h1
  have ht : t ≠ 0 := by
    rintro rfl
    have h := hP.2.2.2.1
    rw [hahnNorm_zero] at h
    exact lt_irrefl _ h
  have hs : φ (ρ g) ≠ 0 := by
    intro h0
    have hle : weightedFittingIdeal k Q hc hc' s e ≤ RingHom.ker φ := by
      rw [← hmc, Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker]
      exact (hrel a ha).2 h0
    have hz := hle hN
    rw [RingHom.mem_ker, map_pow, hT] at hz
    exact ht (pow_eq_zero_iff'.mp hz).1
  have hdiv : ∀ w ∈ weightedFittingIdeal k Q hc hc' s e, φ (ρ g) ∣ φ w := by
    have hle : weightedFittingIdeal k Q hc hc' s e ≤ Ideal.comap φ (Ideal.span {φ (ρ g)}) := by
      rw [← hmc, Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_span_singleton]
      exact ⟨_, by rw [(hrel a ha).1 hs, mul_comm]⟩
    intro w hw
    have := hle hw
    rwa [Ideal.mem_comap, Ideal.mem_span_singleton] at this
  letI : Algebra k (Q.Chart hc hc') := JetSetup.chartAlgebra hc hc'
  let y : Q.Chart hc hc' →ₐ[k] HahnRing κ :=
    { φ with
      commutes' := fun r => by
        show φ (algebraMap A (Q.Chart hc hc') (algebraMap k A r)) = _
        rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart hc hc'), ← hφ]
        exact hP.1 r }
  obtain ⟨η, hη⟩ := exists_hom_normalizedBlowupChart_of_dvd y (weightedFittingIdeal k Q hc hc' s e) (ρ g) hs hdiv
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
      (algebraMap k (Q.Chart hc hc'))).toAlgebra
  refine ⟨⟨η, fun r => ?_⟩, fun x => ?_⟩
  · show η (algebraMap (Q.Chart hc hc') _ (algebraMap k (Q.Chart hc hc') r)) = _
    rw [hη]
    exact y.commutes r
  show P.eval x = η (algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') x))
  rw [hη]
  exact hφ x

end

end Desingularization.FunctorialResolution.ValuativeIdealBounds
