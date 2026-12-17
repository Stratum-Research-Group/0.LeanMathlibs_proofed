import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.FromZerosOnLines
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.MultiplicationMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.WeierstrassFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.UnivariateCoordinates
section

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (R : Type*) [CommRing R] : MvPowerSeries (Fin 1) R ≃ₐ[R] PowerSeries R :=
  MvPowerSeries.renameEquiv R (Equiv.ofUnique (Fin 1) Unit)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.coeff_univariateEquiv {R : Type*} [CommRing R] (g : MvPowerSeries (Fin 1) R) (i : ℕ) :
    PowerSeries.coeff i (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv R g) = MvPowerSeries.coeff (Finsupp.single 0 i) g := by
  have h := MvPowerSeries.coeff_embDomain_rename (R := R)
    (Equiv.ofUnique (Fin 1) Unit).toEmbedding g (Finsupp.single 0 i)
  rw [Finsupp.embDomain_single] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv_symm_X {R : Type*} [CommRing R] : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv R).symm PowerSeries.X = MvPowerSeries.X 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv, PowerSeries.X, MvPowerSeries.rename_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.teichmuller_mem_span_of_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {c d : O} (h : V.v c ≤ V.v d) :
    WittVector.teichmuller p c ∈ Ideal.span {WittVector.teichmuller p d} := by
  obtain ⟨k, rfl⟩ := V.dvd_of_le c d h
  rw [map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.valuation_eq_one_of_isUnit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {c : O} (hc : IsUnit c) : V.v c = 1 := by
  obtain ⟨b, hb⟩ := hc.exists_right_inv
  have h1 : V.v c * V.v b = 1 := by rw [← map_mul, hb, map_one]
  refine le_antisymm (V.le_one c) ?_
  calc (1 : NNReal) = V.v c * V.v b := h1.symm
    _ ≤ V.v c * 1 := mul_le_mul_of_nonneg_left (V.le_one b) zero_le
    _ = V.v c := mul_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.valuation_coeff_zero_lt_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {x : WittVector p O} (hx : ¬ IsUnit x) :
    V.v (x.coeff 0) < 1 := by
  refine lt_of_le_of_ne (V.le_one _) fun h => hx ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm.isUnit_iff_isUnit_coeff_zero]
  obtain ⟨k, hk⟩ := V.dvd_of_le 1 (x.coeff 0) (by rw [h, map_one])
  exact isUnit_iff_exists_inv.2 ⟨k, hk.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.mem_span_p_teichmuller (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x : WittVector p O) (ϖ : O) (h : V.v (x.coeff 0) ≤ V.v ϖ) :
    x ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials.sub_teichmuller_coeff_zero_mem_span_p (p := p) (O := O) x
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.teichmuller_mem_span_of_le V h
  have h3 := Ideal.add_mem _
    (Ideal.span_mono (Set.singleton_subset_iff.2
      (Set.mem_insert (p : WittVector p O) {WittVector.teichmuller p ϖ})) h1)
    (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem (p : WittVector p O)
      (Set.mem_singleton (WittVector.teichmuller p ϖ)))) h2)
  rwa [sub_add_cancel] at h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.not_isUnit_of_mem_span_p_teichmuller (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ϖ : O) (hϖ : V.v ϖ < 1) {x : WittVector p O}
    (hx : x ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} :
      Set (WittVector p O))) : ¬ IsUnit x := by
  intro hu
  have hc : WittVector.constantCoeff x ∈ Ideal.span {ϖ} := by
    have hm := Ideal.mem_map_of_mem WittVector.constantCoeff hx
    rw [Ideal.map_span] at hm
    refine Ideal.span_le.2 ?_ hm
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | hy
    · simp
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
        SetLike.mem_coe]
      exact Ideal.mem_span_singleton_self _
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.1 hc
  have hu' := hu.map WittVector.constantCoeff
  rw [← hk] at hu'
  have hv := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.valuation_eq_one_of_isUnit V (isUnit_of_mul_isUnit_right hu')
  rw [hv] at hϖ
  exact lt_irrefl _ hϖ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.norm_le_of_mem_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    {x : WittVector p O} {c : O}
    (h : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≤ V.v c :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.1 x c).2 h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.UnivariateCoordinates
