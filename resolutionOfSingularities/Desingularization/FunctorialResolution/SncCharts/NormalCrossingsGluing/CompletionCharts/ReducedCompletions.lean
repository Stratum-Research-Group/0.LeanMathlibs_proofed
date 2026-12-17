import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.IdempotentDomains
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.IdempotentLocalization
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.NormalizedChartPreimage
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.RingEquivalences
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.Idempotents
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.ReducedCompletions
universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.hasNormalCrossingsOnNormalizedBlowup_of_idempotents {R : Type u} [CommRing R] (J : Ideal R) (t : R)
    (h : ∀ p : Ideal R, p.IsPrime → t ∈ p → ∃ e : R, IsIdempotentElem e ∧ e ∉ p ∧
      _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (J.map (algebraMap R (Localization.Away e))) (algebraMap R (Localization.Away e) t)) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup J t := by
  intro j hj Qp ht
  obtain ⟨e, he, hep, hN'⟩ :=
    h (Qp.asIdeal.comap (algebraMap R (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j))) (by infer_instance) ht
  let π := algebraMap R (Localization.Away e)
  let N := _root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j
  let N' := _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (J.map π) (π j)
  let φ : N →+* N' := (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.idempotentAwayMap e j).restrict N N' fun _ hx => _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.idempotentAwayMap_mem_normalizedChart J hx
  let εN : N := algebraMap R N e
  have hφε : φ εN = 1 := Subtype.ext (by
    show _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.idempotentAwayMap e j (algebraMap R _ e) = 1
    rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.idempotentAwayMap_algebraMap, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.away_idempotent_algebraMap_self he, map_one])
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨x, hx, hxy⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.exists_normalizedChart_preimage he J y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have H : ∀ x y : N, φ x = φ y ↔ εN * x = εN * y := fun x y => by
    constructor
    · intro hxy
      have h0 : _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.idempotentAwayMap e j ((x : Localization.Away j) - y) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have h1 := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.idempotentAwayMap_ker_mul he _ h0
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
  have hte : algebraMap (Localization.Away e) N' (π t) = algebraMap N N' (algebraMap R N t) :=
    Subtype.ext (by
      show _ = _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.idempotentAwayMap e j (algebraMap R _ t)
      rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.idempotentAwayMap_algebraMap]; rfl)
  have ht' : algebraMap (Localization.Away e) N' (π t) ∈ Q' := by
    rw [hte]; exact Ideal.mem_map_of_mem _ ht
  have hsnc := hN' (π j) (Ideal.mem_map_of_mem _ hj) ⟨Q', hQ'⟩ ht'
  rw [hte] at hsnc
  have hl := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.powers εN) (Localization.AtPrime Q') Q'
  have hsub : (Q'.comap (algebraMap N N')).primeCompl = Qp.asIdeal.primeCompl := by
    ext x; simp only [Ideal.primeCompl, hcomap]
  have hl' : IsLocalization Qp.asIdeal.primeCompl (Localization.AtPrime Q') := by
    rw [← hsub]; exact hl
  let iso := IsLocalization.algEquiv Qp.asIdeal.primeCompl (Localization.AtPrime Qp.asIdeal)
    (Localization.AtPrime Q')
  refine _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv iso.symm.toRingEquiv _ _ ?_ hsnc
  show iso.symm (algebraMap N' _ (algebraMap N N' (algebraMap R N t))) = algebraMap N _ (algebraMap R N t)
  rw [← IsScalarTower.algebraMap_apply N N' (Localization.AtPrime Q'), iso.symm.commutes]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.completionChart_normalCrossings_reduced : ∀ (k : Type u) [Field k] [PerfectField k] (B₁ A₁ : Type u) [CommRing B₁] [CommRing A₁] [Algebra k B₁] [Algebra k A₁]
    (TB : B₁) (TA : A₁) (c : ℕ) (θ : B₁ →ₐ[k] AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
      (MvPolynomial (Fin c) A₁)),
    IsNoetherianRing A₁ → IsReduced A₁ → IsIntegrallyClosed A₁ → Algebra.FiniteType k A₁ → TA ∈ nonZeroDivisors A₁ →
    IsNoetherianRing B₁ → TB ∈ nonZeroDivisors B₁ →
    θ TB = algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) →
    (∀ n : ℕ, (∀ x : (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)), ∃ b : B₁, x - θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n}) ∧
      ∀ b : B₁, θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n} → b ∈ Ideal.span {TB ^ n}) →
    ∀ (σZ : Type) [Fintype σZ] (s : MvPolynomial σZ k) (k₀ : ℕ), (∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0) →
    ∀ (x : MvPolynomial σZ B₁), MvPolynomial.map (algebraMap k B₁) s = x →
    ∀       (JB : Ideal (Localization.Away x))
      (JFF : Ideal A₁),
      algebraMap (MvPolynomial σZ B₁) (Localization.Away x) (MvPolynomial.C TB) ^ k₀ ∈ JB → TA ^ k₀ ∈ JFF →
      _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter JB (algebraMap (MvPolynomial σZ B₁) (Localization.Away x) (MvPolynomial.C TB)) →
      _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup JB (algebraMap (MvPolynomial σZ B₁) (Localization.Away x) (MvPolynomial.C TB)) →
      (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
          (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
          (ξ : Localization.Away x →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ),
          (∀ x : MvPolynomial (Fin c) A₁, ηC (algebraMap (MvPolynomial (Fin c) A₁) _ x) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C x))) →
          (∀ b : B₁, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C b)) = ηC (θ b)) →
          (∀ z : σZ, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.X z)) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.X z))) →
          0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) →
          _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) < 1 →
          _root_.Desingularization.FunctorialResolution.setNorm ξ (JB : Set _) = _root_.Desingularization.FunctorialResolution.setNorm η ((JFF.map ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
            (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
            (MvPolynomial.C.comp MvPolynomial.C)) : Set _))) →
      _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup JFF TA := by
  intro k _ _ B₁ A₁ _ _ _ _ TB TA c θ hAN hAR hAIC hAft hTA hBN hTB hθT hθ σZ _ s k₀ hs x hx JB JFF hJB hJFF hreg
    hsncB hcomp
  subst hx
  haveI := hAN
  haveI := hAR
  haveI := hAIC
  refine _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.hasNormalCrossingsOnNormalizedBlowup_of_idempotents JFF TA fun p hp hTp => ?_
  haveI := hp
  obtain ⟨e, he, hep, hD, hI⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.exists_idempotent_localization_isDomain p
  haveI := hD
  haveI := hI
  exact ⟨e, he, hep, _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.completionChart_normalCrossings_of_idempotents k B₁ A₁ TB TA c θ hAN hAft hTA hBN hTB hθT hθ σZ s k₀ hs JB JFF hJB hJFF
    hreg hsncB hcomp e he⟩

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.ReducedCompletions
