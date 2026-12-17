import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.IdempotentLocalization
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity

section

variable {R : Type u} [CommRing R]

noncomputable abbrev idempotentAwayMap (e j : R) :
    Localization.Away j →+* Localization.Away (algebraMap R (Localization.Away e) j) :=
  IsLocalization.Away.map (Localization.Away j) (Localization.Away (algebraMap R (Localization.Away e) j))
    (algebraMap R (Localization.Away e)) j

variable {e j : R}

theorem idempotentAwayMap_algebraMap (r : R) :
    idempotentAwayMap e j (algebraMap R _ r) = algebraMap (Localization.Away e) _ (algebraMap R _ r) :=
  IsLocalization.map_eq _ _

theorem idempotentAwayMap_mk' (r : R) (n : ℕ) :
    idempotentAwayMap e j (IsLocalization.mk' (Localization.Away j) r (⟨j ^ n, n, rfl⟩ : Submonoid.powers j)) =
      IsLocalization.mk' _ (algebraMap R (Localization.Away e) r)
        (⟨(algebraMap R (Localization.Away e) j) ^ n, n, rfl⟩ :
          Submonoid.powers (algebraMap R (Localization.Away e) j)) := by
  simp only [idempotentAwayMap, IsLocalization.Away.map]
  rw [IsLocalization.map_mk']
  congr 1
  ext
  simp

theorem idempotentAwayMap_invSelf :
    idempotentAwayMap e j (IsLocalization.Away.invSelf j) =
      IsLocalization.Away.invSelf (algebraMap R (Localization.Away e) j) := by
  simp only [idempotentAwayMap, IsLocalization.Away.map]
  rw [IsLocalization.Away.invSelf, IsLocalization.Away.invSelf, IsLocalization.map_mk', map_one]

theorem idempotentAwayMap_surjective (he : IsIdempotentElem e) : Function.Surjective (idempotentAwayMap e j) := by
  intro z
  obtain ⟨⟨r', m, hm⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers (algebraMap R (Localization.Away e) j)) z
  obtain ⟨n, rfl⟩ := hm
  obtain ⟨r, rfl⟩ := away_idempotent_surjective he r'
  exact ⟨_, idempotentAwayMap_mk' r n⟩

theorem idempotentAwayMap_ker_mul (he : IsIdempotentElem e) (w : Localization.Away j) (hw : idempotentAwayMap e j w = 0) :
    w * algebraMap R _ e = 0 := by
  obtain ⟨⟨r, m, hm⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers j) w
  obtain ⟨n, rfl⟩ := hm
  rw [idempotentAwayMap_mk', IsLocalization.mk'_eq_zero_iff] at hw
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hw
  have hk' : (algebraMap R (Localization.Away e) j) ^ k * algebraMap R _ r = 0 := hk
  have h1 : e * (j ^ k * r) = 0 := by
    rw [← away_idempotent_algebraMap_eq_zero_iff he, map_mul, map_pow]; exact hk'
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨j ^ k, k, rfl⟩, by linear_combination h1⟩

theorem idempotentAwayMap_mem_blowupChart (J : Ideal R) {b : Localization.Away j} (hb : b ∈ blowupChart J j) :
    idempotentAwayMap e j b ∈ blowupChart (J.map (algebraMap R (Localization.Away e)))
      (algebraMap R (Localization.Away e) j) := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    apply Algebra.subset_adjoin
    exact ⟨algebraMap R _ a, Ideal.mem_map_of_mem _ ha, by rw [map_mul, idempotentAwayMap_algebraMap, idempotentAwayMap_invSelf]⟩
  | algebraMap r =>
    rw [idempotentAwayMap_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem exists_blowupChart_preimage (he : IsIdempotentElem e) (J : Ideal R)
    {b' : Localization.Away (algebraMap R (Localization.Away e) j)}
    (hb : b' ∈ blowupChart (J.map (algebraMap R (Localization.Away e)))
      (algebraMap R (Localization.Away e) j)) :
    ∃ b ∈ blowupChart J j, idempotentAwayMap e j b = b' := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a', ha', rfl⟩ := hx
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (away_idempotent_surjective he)).mp ha'
    exact ⟨_, Algebra.subset_adjoin ⟨a, ha, rfl⟩, by rw [map_mul, idempotentAwayMap_algebraMap, idempotentAwayMap_invSelf]⟩
  | algebraMap r =>
    obtain ⟨r, rfl⟩ := away_idempotent_surjective he r
    exact ⟨_, Subalgebra.algebraMap_mem _ r, idempotentAwayMap_algebraMap r⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, h1, rfl⟩ := hx
    obtain ⟨b2, h2, rfl⟩ := hy
    exact ⟨b1 + b2, add_mem h1 h2, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨b1, h1, rfl⟩ := hx
    obtain ⟨b2, h2, rfl⟩ := hy
    exact ⟨b1 * b2, mul_mem h1 h2, map_mul _ _ _⟩

noncomputable def blowupChartIdempotentMap (e j : R) (J : Ideal R) :
    blowupChart J j →+* blowupChart (J.map (algebraMap R (Localization.Away e)))
      (algebraMap R (Localization.Away e) j) :=
  (idempotentAwayMap e j).restrict _ _ fun _ hx => idempotentAwayMap_mem_blowupChart J hx

theorem blowupChartIdempotentMap_surjective (he : IsIdempotentElem e) (J : Ideal R) : Function.Surjective (blowupChartIdempotentMap e j J) := by
  intro y
  obtain ⟨x, hx, hxy⟩ := exists_blowupChart_preimage he J y.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem blowupChartIdempotentMap_comm (J : Ideal R) :
    (algebraMap _ (Localization.Away (algebraMap R (Localization.Away e) j))).comp (blowupChartIdempotentMap e j J) =
      (idempotentAwayMap e j).comp (algebraMap (blowupChart J j) (Localization.Away j)) := by
  ext x; rfl

theorem idempotentAwayMap_mem_normalizedChart (J : Ideal R) {x : Localization.Away j} (hx : x ∈ Desingularization.FunctorialResolution.normalizedBlowupChart J j) :
    idempotentAwayMap e j x ∈ Desingularization.FunctorialResolution.normalizedBlowupChart (J.map (algebraMap R (Localization.Away e)))
      (algebraMap R (Localization.Away e) j) :=
  IsIntegral.map_of_comp_eq (blowupChartIdempotentMap e j J) (idempotentAwayMap e j) (blowupChartIdempotentMap_comm J) (show IsIntegral _ x from hx)

theorem exists_normalizedChart_preimage (he : IsIdempotentElem e) (J : Ideal R)
    {y : Localization.Away (algebraMap R (Localization.Away e) j)}
    (hy : y ∈ Desingularization.FunctorialResolution.normalizedBlowupChart (J.map (algebraMap R (Localization.Away e)))
      (algebraMap R (Localization.Away e) j)) :
    ∃ x ∈ Desingularization.FunctorialResolution.normalizedBlowupChart J j, idempotentAwayMap e j x = y := by
  obtain ⟨z, rfl⟩ := idempotentAwayMap_surjective he y
  have hε : idempotentAwayMap e j (algebraMap R _ e) = 1 := by
    rw [idempotentAwayMap_algebraMap, away_idempotent_algebraMap_self he, map_one]
  refine ⟨algebraMap R _ e * z, ?_, by rw [map_mul, hε, one_mul]⟩
  have hint : IsIntegral (blowupChart (J.map (algebraMap R (Localization.Away e)))
      (algebraMap R (Localization.Away e) j)) (idempotentAwayMap e j (algebraMap R _ e * z)) := by
    rw [map_mul, hε, one_mul]; exact hy
  exact isIntegral_of_isIntegral_image (blowupChartIdempotentMap e j J) (blowupChartIdempotentMap_surjective he J) (idempotentAwayMap e j) (blowupChartIdempotentMap_comm J)
    (E := algebraMap R _ e) (fun w hw => idempotentAwayMap_ker_mul he w hw)
    (by rw [mul_comm, ← mul_assoc, ← map_mul, he.eq]) hint

end

theorem regularOverNormalizedCharts_of_idempotents {R : Type u} [CommRing R] (J : Ideal R) (t : R)
    (h : ∀ p : Ideal R, p.IsPrime → t ∈ p → ∃ e : R, IsIdempotentElem e ∧ e ∉ p ∧
      Desingularization.FunctorialResolution.NormalizedBlowupRegularOver (J.map (algebraMap R (Localization.Away e))) (algebraMap R (Localization.Away e) t)) :
    Desingularization.FunctorialResolution.NormalizedBlowupRegularOver J t := by
  intro j hj Qp ht
  obtain ⟨e, he, hep, hN'⟩ :=
    h (Qp.asIdeal.comap (algebraMap R (Desingularization.FunctorialResolution.normalizedBlowupChart J j))) (by infer_instance) ht
  let π := algebraMap R (Localization.Away e)
  let N := Desingularization.FunctorialResolution.normalizedBlowupChart J j
  let N' := Desingularization.FunctorialResolution.normalizedBlowupChart (J.map π) (π j)
  let φ : N →+* N' := (idempotentAwayMap e j).restrict N N' fun _ hx => idempotentAwayMap_mem_normalizedChart J hx
  let εN : N := algebraMap R N e
  have hφε : φ εN = 1 := Subtype.ext (by
    show idempotentAwayMap e j (algebraMap R _ e) = 1
    rw [idempotentAwayMap_algebraMap, away_idempotent_algebraMap_self he, map_one])
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨x, hx, hxy⟩ := exists_normalizedChart_preimage he J y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have H : ∀ x y : N, φ x = φ y ↔ εN * x = εN * y := fun x y => by
    constructor
    · intro hxy
      have h0 : idempotentAwayMap e j ((x : Localization.Away j) - y) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have h1 := idempotentAwayMap_ker_mul he _ h0
      apply Subtype.ext
      show algebraMap R _ e * (x : Localization.Away j) = algebraMap R _ e * y
      linear_combination h1
    · intro hxy
      calc φ x = φ εN * φ x := by rw [hφε, one_mul]
        _ = φ (εN * x) := (map_mul _ _ _).symm
        _ = φ (εN * y) := by rw [hxy]
        _ = φ y := by rw [map_mul, hφε, one_mul]
  let _ : Algebra N N' := φ.toAlgebra
  have hεid : IsIdempotentElem εN := show εN * εN = εN by
    simp only [εN]; rw [← map_mul, he.eq]
  have hloc : IsLocalization.Away εN N' := IsLocalization.away_of_isIdempotentElem_of_mul hεid H hsurj
  have hεQ : εN ∉ Qp.asIdeal := hep
  have hdisj : Disjoint (Submonoid.powers εN : Set N) Qp.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime εN).mpr hεQ
  let Q' : Ideal N' := Qp.asIdeal.map (algebraMap N N')
  have hQ' : Q'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers εN) N' Qp.asIdeal Qp.isPrime hdisj
  have hcomap : Q'.comap (algebraMap N N') = Qp.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers εN) N' Qp.isPrime hdisj
  have ht' : algebraMap (Localization.Away e) N' (π t) ∈ Q' := by
    have : algebraMap (Localization.Away e) N' (π t) = algebraMap N N' (algebraMap R N t) :=
      Subtype.ext (by
        show _ = idempotentAwayMap e j (algebraMap R _ t)
        rw [idempotentAwayMap_algebraMap]; rfl)
    rw [this]; exact Ideal.mem_map_of_mem _ ht
  have hreg := hN' (π j) (Ideal.mem_map_of_mem _ hj) ⟨Q', hQ'⟩ ht'
  have hl := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.powers εN) (Localization.AtPrime Q') Q'
  have hsub : (Q'.comap (algebraMap N N')).primeCompl = Qp.asIdeal.primeCompl := by
    ext x; simp only [Ideal.primeCompl, hcomap]
  have hl' : IsLocalization Qp.asIdeal.primeCompl (Localization.AtPrime Q') := by
    rw [← hsub]; exact hl
  let iso := IsLocalization.algEquiv Qp.asIdeal.primeCompl (Localization.AtPrime Qp.asIdeal)
    (Localization.AtPrime Q')
  exact IsRegularLocalRing.of_ringEquiv iso.symm.toRingEquiv

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity
