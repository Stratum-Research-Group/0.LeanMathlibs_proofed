import Desingularization.FunctorialResolution.BlowupChartTransport.RingEquivalences
import Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.Localization
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.RingEquivalences
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.GluingProperties
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.LocalCharts.LocalCharts
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

universe u

section

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.LocalCharts.hasNormalCrossingsOnNormalizedBlowup_map_ringEquiv {S S' : Type u} [CommRing S] [CommRing S'] (Θ : S ≃+* S') {J : Ideal S} {t : S}
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup J t) : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (J.map Θ) (Θ t) := by
  intro j' hj' Qp hQ
  obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_of_equiv Θ j').1 hj'
  let e := _root_.Desingularization.FunctorialResolution.BlowupChartTransport.chartRingEquiv Θ J j
  have hP : algebraMap S (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) t ∈ Qp.asIdeal.comap e := by
    rw [Ideal.mem_comap]; show _root_.Desingularization.FunctorialResolution.BlowupChartTransport.chartRingEquiv Θ J j _ ∈ _; rw [_root_.Desingularization.FunctorialResolution.BlowupChartTransport.chartRingEquiv_algebraMap]; exact hQ
  have h1 := h j hj ⟨Qp.asIdeal.comap e, inferInstance⟩ hP
  have h2 := (_root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_comap_ringEquiv_iff e Qp.asIdeal (algebraMap S (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) t)).1 h1
  have h3 : e (algebraMap S (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) t) =
      algebraMap S' (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (J.map Θ) (Θ j)) (Θ t) := _root_.Desingularization.FunctorialResolution.BlowupChartTransport.chartRingEquiv_algebraMap Θ J j t
  rw [h3] at h2
  exact h2

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.LocalCharts.isSimpleNormalCrossing_atPrime_of_localizationAway {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (u : R) [IsLocalization.Away u A]
    (P : Ideal A) [P.IsPrime] (Q1 : Ideal R) [Q1.IsPrime] (h1 : P.comap (algebraMap R A) = Q1) (x : R)
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime P) (Ideal.span {algebraMap A (Localization.AtPrime P) (algebraMap R A x)})
      Fin.elim0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q1) (Ideal.span {algebraMap R (Localization.AtPrime Q1) x}) Fin.elim0 := by
  subst h1
  have e1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers u)
    (Localization.AtPrime P) P
  let E := IsLocalization.algEquiv (P.comap (algebraMap R A)).primeCompl
    (Localization.AtPrime (P.comap (algebraMap R A))) (Localization.AtPrime P)
  refine _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv E.symm.toRingEquiv _ _ ?_ h
  show E.symm _ = _
  rw [AlgEquiv.symm_apply_eq, ← IsScalarTower.algebraMap_apply]
  exact (E.commutes x).symm

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.LocalCharts.isSimpleNormalCrossing_of_localizationAway {R₀ R₀' : Type u} [CommRing R₀] [CommRing R₀'] [Algebra R₀ R₀'] (s : R₀)
    [IsLocalization.Away s R₀'] (I : Ideal R₀) (f : R₀) (t : R₀) (Qp : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I f))
    (hs : algebraMap R₀ _ s ∉ Qp.asIdeal) (ht : algebraMap R₀ _ t ∈ Qp.asIdeal)
    (hsnc : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' t)) (hf : algebraMap R₀ R₀' f ∈ I.map (algebraMap R₀ R₀')) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Qp.asIdeal)
      (Ideal.span {algebraMap (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I f) (Localization.AtPrime Qp.asIdeal) (algebraMap R₀ _ t)})
      Fin.elim0 := by
  obtain ⟨α, hloc, hαt⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.exists_normalizedBlowupChart_localization_map (R₀' := R₀') s I f
  letI := α.toAlgebra
  haveI := hloc
  have hd : Disjoint ((Submonoid.powers (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I f) s)) : Set (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I f))
      (Qp.asIdeal : Set _) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 hs
  have hp : (Qp.asIdeal.map α).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I f) s))
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f)) Qp.asIdeal Qp.isPrime hd
  have hc : (Qp.asIdeal.map α).comap α = Qp.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I f) s))
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f)) Qp.isPrime hd
  have h1 := hsnc _ hf ⟨_, hp⟩ (by
    show _ ∈ Qp.asIdeal.map α
    rw [← hαt]; exact Ideal.mem_map_of_mem _ ht)
  rw [← hαt] at h1
  exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.LocalCharts.isSimpleNormalCrossing_atPrime_of_localizationAway (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I f) s) (Qp.asIdeal.map α) Qp.asIdeal hc _ h1

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.normalCrossings_localGluing : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.NormalCrossingsLocalGluing.{u} := by
  intro R _ t J hcov j hj Qp htQ
  obtain ⟨A₁, _, t₁, u, u₁, Φ, J₁, hu, hΦt, hJ, hsnc⟩ :=
    hcov (Qp.asIdeal.comap (algebraMap R (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j))) inferInstance htQ
  have hR' : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (J.map (algebraMap R (Localization.Away u))) (algebraMap R (Localization.Away u) t) := by
    have h1 := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.LocalCharts.hasNormalCrossingsOnNormalizedBlowup_map_ringEquiv Φ.symm hsnc
    subst hJ
    have e1 : Ideal.map Φ.symm (Ideal.map (Φ : Localization.Away u →+* Localization.Away u₁)
        (J.map (algebraMap R (Localization.Away u)))) = J.map (algebraMap R (Localization.Away u)) :=
      Ideal.map_of_equiv Φ
    have e2 : Φ.symm (algebraMap A₁ (Localization.Away u₁) t₁) = algebraMap R (Localization.Away u) t := by
      rw [← hΦt, RingEquiv.symm_apply_apply]
    rw [e1, e2] at h1
    exact h1
  exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.LocalCharts.isSimpleNormalCrossing_of_localizationAway (R₀' := Localization.Away u) u J j t Qp hu htQ hR' (Ideal.mem_map_of_mem _ hj)

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.LocalCharts.LocalCharts
