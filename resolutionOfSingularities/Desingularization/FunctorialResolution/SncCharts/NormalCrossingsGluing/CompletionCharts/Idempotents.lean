import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.AdicRegularityDescent.AwayPolynomialMap
import Desingularization.FunctorialResolution.AdicRegularityDescent.ModBijectivity
import Desingularization.FunctorialResolution.AdicRegularityDescent.PulledBackIdeal
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.AwayIdempotent
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.BaseChangeAlgebras
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.CompletionMaps
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.IdempotentLocalization
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.LevelIdeals
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.SncCharts.Ingredients.CompletionChartNormalCrossings
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.LocalizationAway
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.Idempotents
universe u

section

noncomputable section

section

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] (b : B) {σZ : Type} (s : MvPolynomial σZ k)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.hasNormalCrossingsOnBlowup_map_localization (JB : Ideal (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s)) (T : _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s) (h : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup JB T) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup (JB.map (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s)) (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s T) := by
  letI := (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s).toAlgebra
  letI : Algebra (MvPolynomial σZ B) (MvPolynomial σZ (Localization.Away b)) := MvPolynomial.algebraMvPolynomial
  have hmap_s : MvPolynomial.map (algebraMap B (Localization.Away b)) (MvPolynomial.map (algebraMap k B) s) =
      MvPolynomial.map (algebraMap k (Localization.Away b)) s := by
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hLs : _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s (algebraMap _ _ (MvPolynomial.map (algebraMap k B) s)) =
      algebraMap _ _ (MvPolynomial.map (algebraMap k (Localization.Away b)) s) := by
    rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap_algebraMap, hmap_s]
  have hi := IsLocalization.Away.mul_invSelf (S := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s) (MvPolynomial.map (algebraMap k B) s)
  set i := IsLocalization.Away.invSelf (S := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s) (MvPolynomial.map (algebraMap k B) s)
  have : IsLocalization.Away (algebraMap (MvPolynomial σZ B) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s) (MvPolynomial.C b))
      (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k (Localization.Away b) σZ s) := by
    apply IsLocalization.Away.mk
    · show IsUnit (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s (algebraMap _ _ (MvPolynomial.C b)))
      rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap_algebraMap, MvPolynomial.map_C]
      exact ((IsLocalization.Away.algebraMap_isUnit b).map MvPolynomial.C).map _
    · intro z
      obtain ⟨⟨p', ⟨_, m, rfl⟩⟩, hz⟩ :=
        IsLocalization.surj (Submonoid.powers (MvPolynomial.map (algebraMap k (Localization.Away b)) s)) z
      obtain ⟨⟨p, ⟨_, ⟨_, ⟨N, rfl⟩, rfl⟩⟩⟩, hp⟩ :=
        IsLocalization.surj ((Submonoid.powers b).map (MvPolynomial.C (σ := σZ))) p'
      simp only [MvPolynomial.algebraMap_def, MvPolynomial.map_C] at hp
      refine ⟨N, algebraMap _ _ p * i ^ m, ?_⟩
      show z * _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s (algebraMap _ _ (MvPolynomial.C b)) ^ N = _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s (algebraMap _ _ p * i ^ m)
      rw [map_mul, map_pow, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap_algebraMap, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap_algebraMap, MvPolynomial.map_C, ← hp]
      have hLi : (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s i * algebraMap (MvPolynomial σZ (Localization.Away b)) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k (Localization.Away b) σZ s)
          (MvPolynomial.map (algebraMap k (Localization.Away b)) s)) ^ m = 1 := by
        rw [← hLs, ← map_mul, mul_comm, hi, map_one, one_pow]
      simp only [map_mul, map_pow] at hz ⊢
      linear_combination (algebraMap (MvPolynomial σZ (Localization.Away b)) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k (Localization.Away b) σZ s)
          (MvPolynomial.C (algebraMap B (Localization.Away b) b))) ^ N * _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s i ^ m * hz
        - z * (algebraMap (MvPolynomial σZ (Localization.Away b)) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k (Localization.Away b) σZ s)
          (MvPolynomial.C (algebraMap B (Localization.Away b) b))) ^ N * hLi
    · intro a a' haa
      suffices H : ∀ x, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s x = 0 →
          ∃ n : ℕ, (algebraMap (MvPolynomial σZ B) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s) (MvPolynomial.C b)) ^ n * x = 0 by
        obtain ⟨n, hn⟩ := H (a - a') (by rw [map_sub]; exact sub_eq_zero.2 haa)
        exact ⟨n, by linear_combination hn⟩
      intro x hx
      obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (MvPolynomial.map (algebraMap k B) s)) x
      have h1 : algebraMap _ (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k (Localization.Away b) σZ s)
          (MvPolynomial.map (algebraMap B (Localization.Away b)) p) = 0 := by
        rw [← _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap_algebraMap, ← hp, map_mul, hx, zero_mul]
      obtain ⟨⟨_, kk, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
        (Submonoid.powers (MvPolynomial.map (algebraMap k (Localization.Away b)) s)) _ _).1 h1
      have h2 : algebraMap (MvPolynomial σZ B) (MvPolynomial σZ (Localization.Away b))
          (MvPolynomial.map (algebraMap k B) s ^ kk * p) = 0 := by
        rw [MvPolynomial.algebraMap_def, map_mul, map_pow, hmap_s]; exact hk
      obtain ⟨⟨_, ⟨_, ⟨N, rfl⟩, rfl⟩⟩, hN⟩ :=
        (IsLocalization.map_eq_zero_iff ((Submonoid.powers b).map (MvPolynomial.C (σ := σZ))) _ _).1 h2
      refine ⟨N, ?_⟩
      have h3 := congrArg (algebraMap (MvPolynomial σZ B) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s)) hN
      simp only [map_mul, map_pow, map_zero] at h3 hp
      have hpow : (algebraMap _ (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s) (MvPolynomial.map (algebraMap k B) s) * i) ^ (m + kk) = 1 := by
        rw [hi, one_pow]
      linear_combination (-((algebraMap (MvPolynomial σZ B) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s) (MvPolynomial.C b)) ^ N * x)) * hpow
        + (algebraMap (MvPolynomial σZ B) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s) (MvPolynomial.C b)) ^ N
          * (algebraMap _ (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s) (MvPolynomial.map (algebraMap k B) s)) ^ kk * i ^ (m + kk) * hp
        + i ^ (m + kk) * h3
  exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.hasNormalCrossingsOnBlowup_localizationAway (algebraMap (MvPolynomial σZ B) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k B σZ s) (MvPolynomial.C b)) _ JB T h

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.completionChart_normalCrossings_of_idempotents (k : Type u) [Field k] [PerfectField k] (B₁ A₁ : Type u) [CommRing B₁]
    [CommRing A₁] [Algebra k B₁] [Algebra k A₁] (TB : B₁) (TA : A₁) (c : ℕ)
    (θ : B₁ →ₐ[k] AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
      (MvPolynomial (Fin c) A₁))
    (hAN : IsNoetherianRing A₁) (hAft : Algebra.FiniteType k A₁) (hTA : TA ∈ nonZeroDivisors A₁)
    (hBN : IsNoetherianRing B₁) (hTB : TB ∈ nonZeroDivisors B₁)
    (hθT : θ TB = algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA))
    (hθ : ∀ n : ℕ, (∀ x : (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)), ∃ b : B₁, x - θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n}) ∧
      ∀ b : B₁, θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n} → b ∈ Ideal.span {TB ^ n})
    (σZ : Type) [Fintype σZ] (s : MvPolynomial σZ k) (k₀ : ℕ) (hs : ∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0)
    (JB : Ideal (Localization.Away (MvPolynomial.map (algebraMap k B₁) s))) (JFF : Ideal A₁)
    (hJB : algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB) ^ k₀ ∈ JB)
    (hJFF : TA ^ k₀ ∈ JFF)
    (hreg : _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter JB (algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB)))
    (hsncB : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup JB (algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB)))
    (hcomp : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
          (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
          (ξ : Localization.Away (MvPolynomial.map (algebraMap k B₁) s) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ),
          (∀ x : MvPolynomial (Fin c) A₁, ηC (algebraMap (MvPolynomial (Fin c) A₁) _ x) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C x))) →
          (∀ b : B₁, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C b)) = ηC (θ b)) →
          (∀ z : σZ, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.X z)) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.X z))) →
          0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) →
          _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) < 1 →
          _root_.Desingularization.FunctorialResolution.setNorm ξ (JB : Set _) = _root_.Desingularization.FunctorialResolution.setNorm η ((JFF.map ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
            (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
            (MvPolynomial.C.comp MvPolynomial.C)) : Set _)))
    (e : A₁) (he : IsIdempotentElem e) [IsDomain (Localization.Away e)] [IsIntegrallyClosed (Localization.Away e)] :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (JFF.map (algebraMap A₁ (Localization.Away e))) (algebraMap A₁ (Localization.Away e) TA) := by
  classical
  haveI := hAN
  haveI := hBN
  haveI := hAft
  let φ : MvPolynomial (Fin c) A₁ →ₐ[k] MvPolynomial (Fin c) (Localization.Away e) :=
    MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom k A₁ (Localization.Away e))
  have hφ : ∀ p, φ p = MvPolynomial.map (algebraMap A₁ (Localization.Away e)) p := fun p => rfl
  have ht : (φ : MvPolynomial (Fin c) A₁ →+* MvPolynomial (Fin c) (Localization.Away e)) (MvPolynomial.C TA) =
      MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA) := by
    rw [RingHom.coe_coe, hφ, MvPolynomial.map_C]
  have hε : φ (MvPolynomial.C e) = 1 := by rw [hφ, MvPolynomial.map_C, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.away_idempotent_algebraMap_self he, map_one]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨p, hp⟩ := MvPolynomial.map_surjective _ (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.away_idempotent_surjective he) y
    exact ⟨p, (hφ p).trans hp⟩
  have hker : ∀ r, φ r = 0 → MvPolynomial.C e * r = 0 := by
    intro r hr
    ext m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply]
    apply (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.away_idempotent_algebraMap_eq_zero_iff he _).1
    rw [← MvPolynomial.coeff_map, ← hφ, hr, MvPolynomial.coeff_zero_apply]
  obtain ⟨b, hb1⟩ := (hθ 1).1 (algebraMap (MvPolynomial (Fin c) A₁) _ (MvPolynomial.C e))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hb1
  have hb : algebraMap (MvPolynomial (Fin c) A₁) (_root_.Desingularization.FunctorialResolution.FormalTubes.ParameterCompletion (MvPolynomial (Fin c) A₁) (MvPolynomial.C TA)) (MvPolynomial.C e)
      - θ b = w * algebraMap (MvPolynomial (Fin c) A₁) (_root_.Desingularization.FunctorialResolution.FormalTubes.ParameterCompletion (MvPolynomial (Fin c) A₁) (MvPolynomial.C TA))
        (MvPolynomial.C TA) := by rw [← hw, pow_one]
  have hu := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.isUnit_completionMap_image φ _ _ ht _ hε θ b w hb
  have hmb := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.awayCompletionMap_bijective_mod_pow φ _ _ ht _ θ b w hb hsurj hker TB hθ hu
  have hTBb : _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C TB)) =
      algebraMap (MvPolynomial σZ (Localization.Away b)) _ (MvPolynomial.C (algebraMap B₁ (Localization.Away b) TB)) := by
    rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap_algebraMap, MvPolynomial.map_C]
  refine _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.completionChart_normalCrossings k (Localization.Away b) (Localization.Away e) (algebraMap B₁ _ TB) (algebraMap A₁ _ TA) c
    (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.awayCompletionMap φ _ _ ht θ b hu) inferInstance inferInstance inferInstance
    (Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k A₁ (Localization.Away e)) (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.away_idempotent_surjective he))
    (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.algebraMap_mem_nonZeroDivisors_of_isLocalization (Submonoid.powers e) hTA) inferInstance (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.algebraMap_mem_nonZeroDivisors_of_isLocalization (Submonoid.powers b) hTB) ?_ hmb σZ s k₀ hs
    (JB.map (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s)) (JFF.map (algebraMap A₁ (Localization.Away e))) ?_ ?_ ?_ ?_ ?_
  · rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.awayCompletionMap_algebraMap, hθT, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.completionMap_algebraMap, ht]
  · rw [← hTBb, ← map_pow]; exact Ideal.mem_map_of_mem _ hJB
  · rw [← map_pow]; exact Ideal.mem_map_of_mem _ hJFF
  · rw [← hTBb]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.regularOverBlowup_localization_map b s JB _ hreg
  · rw [← hTBb]; exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.hasNormalCrossingsOnBlowup_map_localization b s JB _ hsncB
  · intro κ _ _ hκ η' ηC' ξ' h1 h2 h3 h4 h5
    let lA : _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s →+* _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k (MvPolynomial (Fin c) (Localization.Away e)) σZ s :=
      _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.awayMvPolynomialMap φ s
    let η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ :=
      { (η' : _ →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ).comp lA with
        commutes' := fun r => by
          show η' (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.awayMvPolynomialMap φ s (algebraMap k _ r)) = algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) r
          rw [_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.awayMvPolynomialMap_algebraMap_field, AlgHom.commutes] }
    let ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)
        →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := ηC'.comp (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.completionAlgHom φ _ _ ht)
    let ξ : Localization.Away (MvPolynomial.map (algebraMap k B₁) s) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ :=
      { (ξ' : _ →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ).comp (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s) with
        commutes' := fun r => by
          show ξ' (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.awayMvPolynomialMap (IsScalarTower.toAlgHom k B₁ (Localization.Away b)) s (algebraMap k _ r)) =
            algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) r
          rw [_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.awayMvPolynomialMap_algebraMap_field, AlgHom.commutes] }
    have hlA : ∀ p, lA (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ p) =
        algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) (Localization.Away e))) _
          (MvPolynomial.map (φ : MvPolynomial (Fin c) A₁ →+* MvPolynomial (Fin c) (Localization.Away e)) p) :=
      fun p => _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.awayMvPolynomialMap_algebraMap φ s p
    have hT2 : lA (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA))) =
        algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) (Localization.Away e))) _
          (MvPolynomial.C (MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA))) := by
      rw [hlA, MvPolynomial.map_C, ht]
    have hG : lA.comp ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
          (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
          (MvPolynomial.C.comp MvPolynomial.C)) =
        ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) (Localization.Away e)))
          (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) (Localization.Away e))) s))).comp
          (MvPolynomial.C.comp MvPolynomial.C)).comp (algebraMap A₁ (Localization.Away e)) := by
      ext a
      simp only [RingHom.comp_apply, hlA, MvPolynomial.map_C, RingHom.coe_coe, hφ]
    have key := hcomp κ hκ η ηC ξ ?_ ?_ ?_ ?_ ?_
    · rw [_root_.Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.homSupNorm_map (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s) ξ' ξ (fun _ => rfl) JB, key, ← _root_.Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.homSupNorm_map lA η' η (fun _ => rfl),
        Ideal.map_map, Ideal.map_map, hG]
    · intro x
      show ηC' (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.completionAlgHom φ _ _ ht (algebraMap _ _ x)) =
        η' (lA (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C x)))
      rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.completionAlgHom_apply, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.completionMap_algebraMap, h1, hlA, MvPolynomial.map_C]
    · intro b₀
      show ξ' (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C b₀))) = ηC' (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.completionAlgHom φ _ _ ht (θ b₀))
      rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap_algebraMap, MvPolynomial.map_C, h2, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.awayCompletionMap_algebraMap, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.completionAlgHom_apply]
    · intro z
      show ξ' (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap b s (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.X z))) =
        η' (lA (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.X z)))
      rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.localizedCoefficientsMap_algebraMap, hlA, MvPolynomial.map_X, MvPolynomial.map_X, h3]
    · show 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η' (lA (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _
        (MvPolynomial.C (MvPolynomial.C TA)))))
      rw [hT2]; exact h4
    · show _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η' (lA (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _
        (MvPolynomial.C (MvPolynomial.C TA))))) < 1
      rw [hT2]; exact h5

end

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.Idempotents
