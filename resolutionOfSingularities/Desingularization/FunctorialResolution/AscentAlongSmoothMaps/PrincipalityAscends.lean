import Desingularization.FunctorialResolution.AscentAlongSmoothMaps.FlatRegularFibres
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartMembership
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.FunctorialResolution.SetupOverBase.ChartOverlaps.OverlapSets
import Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.ChartTransport
import Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.SmoothOffBaseChange
namespace Desingularization.FunctorialResolution.AscentAlongSmoothMaps.PrincipalityAscends
universe u

section

open IsLocalRing

section

variable (k : Type u) [Field k] (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [Algebra.FiniteType k A] [IsReduced A] [Algebra.Smooth A B]
  (𝔟 : Ideal A)

include k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem chart_mem_map {g : B} (hg : g ∈ 𝔟.map (algebraMap A B)) (a0 : A) (ha0 : a0 ∈ 𝔟)
    (w : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g)
    (hw : (w : Localization.Away (algebraMap B (FractionRing B) g)) =
      algebraMap (FractionRing B) _ (algebraMap B (FractionRing B) (algebraMap A B a0 * 1)) *
        IsLocalization.Away.invSelf (algebraMap B (FractionRing B) g))
    (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g)) [𝔓.IsPrime] (hw𝔓 : w ∉ 𝔓)
    (P : Prop)
    (H : ∀ (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0)) [𝔮.IsPrime]
      (φ : Localization.AtPrime 𝔮 →+* Localization.AtPrime 𝔓),
      φ.comp (algebraMap A (Localization.AtPrime 𝔮)) =
        (algebraMap B (Localization.AtPrime 𝔓)).comp (algebraMap A B) →
      (IsNoetherianRing (Localization.AtPrime 𝔮) → IsNoetherianRing (Localization.AtPrime 𝔓)) →
      IsLocalHom φ → φ.Flat →
      IsRegularLocalRing (Localization.AtPrime 𝔓 ⧸ (maximalIdeal (Localization.AtPrime 𝔮)).map φ) → P) : P := by
  have haJ : algebraMap A B a0 ∈ 𝔟.map (algebraMap A B) := Ideal.mem_map_of_mem _ ha0
  let v : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) (algebraMap A B a0) :=
    ⟨algebraMap (FractionRing B) _ (algebraMap B (FractionRing B) g) *
        IsLocalization.Away.invSelf (algebraMap B (FractionRing B) (algebraMap A B a0)),
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.mem_normalizedBlowupChart_iff' _ _ haJ _).2 ⟨1, algebraMap B (FractionRing B) g,
        by rw [pow_one]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.algebraMap_integralOverIdeal_of_mem hg, by rw [pow_one]⟩⟩
  have hv : (v : Localization.Away (algebraMap B (FractionRing B) (algebraMap A B a0))) =
      algebraMap (FractionRing B) _ (algebraMap B (FractionRing B) (g * 1)) *
        IsLocalization.Away.invSelf (algebraMap B (FractionRing B) (algebraMap A B a0)) := by
    rw [mul_one]
  obtain ⟨e, he⟩ := _root_.Desingularization.FunctorialResolution.SetupOverBase.ChartOverlaps.chart_swap (L := FractionRing B) (𝔟.map (algebraMap A B))
    (F := g * algebraMap A B a0 * 1) (h := 1) rfl hg haJ w hw v hv
    (Localization.Away w) (Localization.Away v)
  obtain ⟨ψ, hψ, hψA⟩ := _root_.Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.exists_chart_map k A B 𝔟 a0
  let ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0 →+* Localization.Away w :=
    (e.symm : Localization.Away v →+* Localization.Away w).comp
      ((algebraMap _ (Localization.Away v)).comp ψ)
  have hρ : ρ.Smooth := RingHom.Smooth.comp
    (RingHom.Smooth.comp hψ (RingHom.Smooth.holdsForLocalizationAway (Localization.Away v) v))
    (RingHom.Smooth.of_bijective e.symm.bijective)
  letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0) (Localization.Away w) := ρ.toAlgebra
  haveI : Algebra.Smooth (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0) (Localization.Away w) :=
    RingHom.smooth_algebraMap.1 hρ
  have hdisj : Disjoint (↑(Submonoid.powers w) : Set (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g))
      (↑𝔓 : Set (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hm
    exact hw𝔓 (‹𝔓.IsPrime›.mem_of_pow_mem m hm)
  have hle : Submonoid.powers w ≤ 𝔓.primeCompl := fun x hx hx𝔓 => Set.disjoint_left.1 hdisj hx hx𝔓
  let Q : Ideal (Localization.Away w) := 𝔓.map (algebraMap _ (Localization.Away w))
  haveI hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers w) _ 𝔓 ‹_› hdisj
  have hQc : Q.comap (algebraMap _ (Localization.Away w)) = 𝔓 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers w) _ ‹_› hdisj
  letI : Algebra (Localization.Away w) (Localization.AtPrime 𝔓) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (Submonoid.powers w) 𝔓.primeCompl hle
  haveI : IsScalarTower (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g) (Localization.Away w)
      (Localization.AtPrime 𝔓) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ hle
  haveI : IsLocalization (𝔓.primeCompl.map (algebraMap _ (Localization.Away w))) (Localization.AtPrime 𝔓) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ (Submonoid.powers w) 𝔓.primeCompl hle
  haveI : IsLocalization.AtPrime (Localization.AtPrime 𝔓) Q := by
    refine IsLocalization.isLocalization_of_is_exists_mul_mem (Localization.AtPrime 𝔓)
      (𝔓.primeCompl.map (algebraMap _ (Localization.Away w))) Q.primeCompl ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩ hsQ
      exact hs (hQc ▸ (show s ∈ Q.comap _ from hsQ))
    · rintro ⟨x, hx⟩
      obtain ⟨⟨s, ⟨_, m, rfl⟩⟩, hxs⟩ := IsLocalization.surj (Submonoid.powers w) x
      refine ⟨algebraMap _ (Localization.Away w) (w ^ m), s, ?_, ?_⟩
      · intro hs
        apply hx
        have h1 : x * algebraMap _ (Localization.Away w) (w ^ m) ∈ Q := by
          rw [hxs]; exact Ideal.mem_map_of_mem _ hs
        rcases hQ.mem_or_mem h1 with h | h
        · exact h
        · exact absurd (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.map_units (Localization.Away w) (⟨w ^ m, m, rfl⟩ : Submonoid.powers w)))
            hQ.ne_top
      · rw [mul_comm]; exact hxs.symm
  obtain ⟨φ, hφ, hN, hl, hfl, hF⟩ := _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.exists_flat_local_hom_regular_fiber (A₀ := Localization.AtPrime
    (Q.comap (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0) (Localization.Away w))))
    (B₀ := Localization.AtPrime 𝔓)
    (Q.comap (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0) (Localization.Away w))) Q rfl
  refine H _ φ ?_ hN hl hfl hF
  ext x
  have e1 := IsScalarTower.algebraMap_apply A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0) (Localization.AtPrime
    (Q.comap (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0) (Localization.Away w)))) x
  have e2 := RingHom.congr_fun hφ (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0) x)
  simp only [RingHom.comp_apply] at e2
  rw [RingHom.comp_apply, RingHom.comp_apply, e1, e2]
  show algebraMap (Localization.Away w) (Localization.AtPrime 𝔓)
    (e.symm (algebraMap _ (Localization.Away v) (ψ (algebraMap A _ x)))) = _
  rw [hψA x, ← he (algebraMap A B x), RingEquiv.symm_apply_apply,
    ← IsScalarTower.algebraMap_apply (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g)
      (Localization.Away w) (Localization.AtPrime 𝔓),
    ← IsScalarTower.algebraMap_apply B (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g)
      (Localization.AtPrime 𝔓)]

set_option maxHeartbeats 800000 in
private theorem exists_prime_of_chart_transfer {g : B} (hg : g ∈ 𝔟.map (algebraMap A B))
    (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g)) [𝔓.IsPrime] (P : Prop)
    (H : ∀ a0 ∈ 𝔟, ∀ (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0)) [𝔮.IsPrime]
      (φ : Localization.AtPrime 𝔮 →+* Localization.AtPrime 𝔓),
      φ.comp (algebraMap A (Localization.AtPrime 𝔮)) =
        (algebraMap B (Localization.AtPrime 𝔓)).comp (algebraMap A B) →
      (IsNoetherianRing (Localization.AtPrime 𝔮) → IsNoetherianRing (Localization.AtPrime 𝔓)) →
      IsLocalHom φ → φ.Flat →
      IsRegularLocalRing (Localization.AtPrime 𝔓 ⧸ (maximalIdeal (Localization.AtPrime 𝔮)).map φ) → P) : P := by
  obtain ⟨n, c, a', hca⟩ := Submodule.mem_span_set'.1 hg
  simp only [smul_eq_mul] at hca
  have haJ : ∀ i, (a' i : B) ∈ 𝔟.map (algebraMap A B) := fun i => Ideal.subset_span (a' i).2
  let u : Fin n → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g := fun i =>
    ⟨algebraMap (FractionRing B) _ (algebraMap B (FractionRing B) (a' i)) *
        IsLocalization.Away.invSelf (algebraMap B (FractionRing B) g),
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.mem_normalizedBlowupChart_iff' _ g hg _).2 ⟨1, algebraMap B (FractionRing B) (a' i),
        by rw [pow_one]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.algebraMap_integralOverIdeal_of_mem (haJ i), by rw [pow_one]⟩⟩
  have e1 : ∑ i, algebraMap B (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g) (c i) * u i = 1 := by
    apply Subtype.ext
    change (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g).val
      (∑ i, algebraMap B (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g) (c i) * u i) =
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g).val 1
    rw [map_sum, map_one]
    simp only [map_mul, AlgHom.commutes]
    change ∑ i, algebraMap B (Localization.Away (algebraMap B (FractionRing B) g)) (c i) *
      (algebraMap (FractionRing B) _ (algebraMap B (FractionRing B) (a' i)) *
        IsLocalization.Away.invSelf (algebraMap B (FractionRing B) g)) = 1
    simp only [IsScalarTower.algebraMap_apply B (FractionRing B) (Localization.Away (algebraMap B (FractionRing B) g)),
      ← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, hca]
    exact IsLocalization.Away.mul_invSelf _
  obtain ⟨i, hi⟩ : ∃ i, u i ∉ 𝔓 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply ‹𝔓.IsPrime›.ne_top
    rw [Ideal.eq_top_iff_one, ← e1]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hne i)
  obtain ⟨a0, ha0, hai⟩ := (a' i).2
  exact chart_mem_map k A B 𝔟 hg a0 ha0 (u i) (by rw [mul_one, hai]) 𝔓 hi P (H a0 ha0)

theorem _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.principalOnBlowup_map (J : Ideal A) (hJ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 J) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts (𝔟.map (algebraMap A B)) (J.map (algebraMap A B)) := by
  intro g hg 𝔓 _
  exact exists_prime_of_chart_transfer k A B 𝔟 hg 𝔓 _ fun a0 ha0 𝔮 _ φ hφ _ _ hfl _ =>
    _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.principal_map_of_flat (algebraMap A B) φ hφ hfl J (hJ a0 ha0 𝔮)

theorem _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.regularOffCenter_map {r : ℕ} (𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (hG : _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 𝔟 IS 𝔡 d) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts (𝔞.map (algebraMap A B)) (𝔟.map (algebraMap A B)) (IS.map (algebraMap A B))
      (fun D => (𝔡 D).map (algebraMap A B)) d := by
  intro g hg 𝔓 _ hIS
  refine exists_prime_of_chart_transfer k A B 𝔟 hg 𝔓 _ fun a0 ha0 𝔮 _ φ hφ hN hl hfl hF => ?_
  refine _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.isMonomialPosition_of_flat_regular_fiber (algebraMap A B) φ hφ hN hl hfl hF 𝔞 𝔡 d (hG a0 ha0 𝔮 ?_)
  intro hle
  apply hIS
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro x hx
  have h1 : algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0) x ∈ 𝔮 := hle (Ideal.mem_map_of_mem _ hx)
  have h2 : ¬ IsUnit (algebraMap A (Localization.AtPrime 𝔮) x) := by
    rw [IsScalarTower.algebraMap_apply A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 a0) (Localization.AtPrime 𝔮),
      IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔮) 𝔮]
    exact fun h => h h1
  have h3 : ¬ IsUnit (algebraMap B (Localization.AtPrime 𝔓) (algebraMap A B x)) := by
    intro hu
    apply h2
    have e : φ (algebraMap A (Localization.AtPrime 𝔮) x) =
        algebraMap B (Localization.AtPrime 𝔓) (algebraMap A B x) := RingHom.congr_fun hφ x
    rw [← e] at hu
    exact hl.map_nonunit _ hu
  rw [IsScalarTower.algebraMap_apply B (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing B) (𝔟.map (algebraMap A B)) g)
      (Localization.AtPrime 𝔓), IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔓) 𝔓] at h3
  rw [Ideal.mem_comap]
  by_contra h4
  exact h3 h4

theorem _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.baseData_map_algebraMap {r : ℕ} (𝔞 IS I : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (hP : _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodPolynomialBase 𝔞 𝔟 IS I 𝔡 d) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodPolynomialBase (𝔞.map (algebraMap A B)) (𝔟.map (algebraMap A B)) (IS.map (algebraMap A B))
      (I.map (algebraMap A B)) (fun D => (𝔡 D).map (algebraMap A B)) d := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hx : ∀ J : Ideal A, (∃ x ∈ J, x ∈ nonZeroDivisors A) →
      ∃ x ∈ J.map (algebraMap A B), x ∈ nonZeroDivisors B := fun J h =>
    h.elim fun x hx => ⟨_, Ideal.mem_map_of_mem _ hx.1, _root_.Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.algebraMap_mem_nonZeroDivisors_of_flat hx.2⟩
  have hj : ∃ 𝔧 : Ideal B, 𝔟.map (algebraMap A B) = 𝔞.map (algebraMap A B) * 𝔧 :=
    hP.1.elim fun 𝔧 h𝔧 => ⟨𝔧.map (algebraMap A B), by rw [h𝔧, Ideal.map_mul]⟩
  have hP := hP.2
  have h7 := hP.2.2.2.2.2.2
  refine ⟨hj, hP.1, _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.regularOffCenter_map k A B 𝔟 𝔞 IS 𝔡 d hP.2.1, _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.principalOnBlowup_map k A B 𝔟 _ hP.2.2.1,
    _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.principalOnBlowup_map k A B 𝔟 _ hP.2.2.2.1, _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.principalOnBlowup_map k A B 𝔟 _ hP.2.2.2.2.1,
    fun D => _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.principalOnBlowup_map k A B 𝔟 _ (hP.2.2.2.2.2.1 D), hx _ h7.1, hx _ h7.2.1, hx _ h7.2.2.1, ?_⟩
  exact h7.2.2.2.elim fun N h8 => h8.elim fun e hs => ⟨N, e,
    by rw [← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.map_mul]; exact _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.map_subset_integralClosure_of_smooth _ _ hs.1,
    by rw [← Ideal.map_pow, ← Ideal.map_mul]; exact _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.map_subset_integralClosure_of_smooth _ _ hs.2⟩

end

end

end Desingularization.FunctorialResolution.AscentAlongSmoothMaps.PrincipalityAscends
