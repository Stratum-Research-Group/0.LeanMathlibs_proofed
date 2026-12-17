import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.FromZerosOnLines
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.BallPointScaling
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.UnivariateCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.UnitCoefficients
section

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_ball_point_scale (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ρ : O) (hρ0 : ρ ≠ 0) (ε : Fin 1 → O)
    (ψ : MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) (hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < V.v ρ) :
    ∃ (τ : O) (ψ' : MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      V.v τ < 1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V (fun _ => τ) ψ' ∧
      ψ = ψ'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom ρ) := by
  have hle : V.v (ε 0) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε := Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ 0)
  have hlt : V.v (ε 0) < V.v ρ := lt_of_le_of_lt hle hrad
  obtain ⟨τ, hτ⟩ := V.dvd_of_le (ε 0) ρ hlt.le
  have hτ1 : V.v τ < 1 := by
    rw [hτ, map_mul] at hlt
    by_contra hc
    rw [not_lt] at hc
    have : V.v ρ * 1 ≤ V.v ρ * V.v τ := mul_le_mul_of_nonneg_left hc zero_le
    rw [mul_one] at this
    exact absurd hlt (not_lt.2 this)
  obtain ⟨ψ', hψ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint V 1 (fun _ => τ) (fun _ => hτ1)
  have hχ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.isBallPoint_comp_scale V ρ τ hτ1 ψ' hψ'
  have hε : ε = fun _ => ρ * τ := by
    funext i
    rw [Subsingleton.elim i 0, hτ]
  subst hε
  exact ⟨τ, ψ', hτ1, hψ', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointUnique V 1 _ ψ _ hψ hχ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.span_p_teichmuller_le (J : Ideal (WittVector p O)) (ϖ : O) (hp : (p : WittVector p O) ∈ J)
    (hϖ : WittVector.teichmuller p ϖ ∈ J) :
    Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ≤ J := by
  refine Ideal.span_le.2 ?_
  rintro y (rfl | hy)
  · exact hp
  · rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hϖ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_unit_coeff_of_decomposition (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (π₀ ρ a : O) (hπ : V.v π₀ < 1) (hρ0 : ρ ≠ 0)
    (ha : 0 < V.v a) (h g g' k : MvPowerSeries (Fin 1) (WittVector p O)) (hg' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsRestricted V g')
    (hdec : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ g = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * g'
      + _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) * k)
    (hlub : IsLUB ((fun εψ : (Fin 1 → O) ×
        (MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O) =>
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (εψ.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (εψ.2 g)) ''
        {εψ | _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V εψ.1 εψ.2 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V εψ.1 < V.v ρ}) (V.v a)) :
    ∃ m, IsUnit (PowerSeries.coeff m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) g')) := by
  by_contra hno
  simp only [not_exists] at hno
  have hc : ∀ m, V.v ((PowerSeries.coeff m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) g')).coeff 0) < 1 :=
    fun m => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.valuation_coeff_zero_lt_one V (hno m)
  obtain ⟨ϖ₀, hϖ₀⟩ := V.exists_val (1/2) (by norm_num) (by norm_num)
  have hϖ₀0 : ϖ₀ ≠ 0 := fun h0 => by rw [h0, map_zero] at hϖ₀; norm_num at hϖ₀
  have hϖ₀1 : V.v ϖ₀ < 1 := by rw [hϖ₀]; norm_num
  have hS := hg' ϖ₀ hϖ₀0 hϖ₀1 1
  set S := hS.toFinset
  set r : NNReal := max (1/2) (max (V.v π₀)
    (S.sup fun I => V.v ((MvPowerSeries.coeff I g').coeff 0))) with hrdef
  have hr1 : r < 1 := by
    refine max_lt (by norm_num) (max_lt hπ ?_)
    rw [Finset.sup_lt_iff (by norm_num)]
    intro I _
    have hI : Finsupp.single (0 : Fin 1) (I 0) = I := by
      refine Finsupp.ext fun j => ?_
      rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
    have := hc (I 0)
    rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.coeff_univariateEquiv, hI] at this
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨ϖ, hϖ⟩ := V.exists_val r hr0 hr1.le
  have hπϖ : V.v π₀ ≤ V.v ϖ := by
    rw [hϖ]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hall : ∀ m, PowerSeries.coeff m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) g') ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := by
    intro m
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.coeff_univariateEquiv]
    by_cases hm : Finsupp.single (0 : Fin 1) m ∈ S
    · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.mem_span_p_teichmuller
      rw [hϖ]
      exact le_trans (Finset.le_sup (f := fun I => V.v ((MvPowerSeries.coeff I g').coeff 0)) hm)
        (le_trans (le_max_right _ _) (le_max_right _ _))
    · have h1 : MvPowerSeries.coeff (Finsupp.single 0 m) g' ∈
          Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} :
            Set (WittVector p O)) ^ 1 := by
        by_contra hh
        exact hm (hS.mem_toFinset.2 hh)
      rw [pow_one] at h1
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.span_p_teichmuller_le _ ϖ₀ (Ideal.subset_span (Set.mem_insert _ _)) ?_ h1
      have : WittVector.teichmuller p ϖ₀ ∈ Ideal.span {WittVector.teichmuller p ϖ} :=
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.teichmuller_mem_span_of_le V (by rw [hϖ, hϖ₀]; exact le_max_left _ _)
      exact (Ideal.span_mono (Set.singleton_subset_iff.2
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) this
  have hub : V.v a * V.v ϖ ∈ upperBounds ((fun εψ : (Fin 1 → O) ×
        (MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O) =>
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (εψ.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (εψ.2 g)) ''
        {εψ | _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V εψ.1 εψ.2 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V εψ.1 < V.v ρ}) := by
    rintro _ ⟨⟨ε, ψ⟩, ⟨hψ, hrad⟩, rfl⟩
    obtain ⟨τ, ψ', hτ1, hψ', rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_ball_point_scale V ρ hρ0 ε ψ hψ hrad
    dsimp only
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.norm_eq_of_decomposition V π₀ ρ a hπ h g g' k hdec ψ']
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    set χ := ψ'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeriesRescaling.scaleAlgHom ρ) with hχ
    have hξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isDistinguished_apply_perturbation V π₀ h hπ χ
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.norm_le_of_mem_span V hξ
    set J := Ideal.span ({WittVector.teichmuller p ϖ, χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} : Set (WittVector p O))
      with hJ
    have hpJ : (p : WittVector p O) ∈ J := by
      have e : (p : WittVector p O) = χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) + WittVector.teichmuller p π₀ * χ h := by
        simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]
      rw [e]
      refine J.add_mem (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (J.mul_mem_right _ ?_)
      exact (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.teichmuller_mem_span_of_le V hπϖ)
    have hϖJ : WittVector.teichmuller p ϖ ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    have hcoef : ∀ m, PowerSeries.coeff m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) g') ∈ J :=
      fun m => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.span_p_teichmuller_le J ϖ hpJ hϖJ (hall m)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < V.v ϖ by rw [hϖ]; exact hr0) hτ1
    have hMJ : (ψ'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O)).symm.toAlgHom) PowerSeries.X ^ M ∈ J := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.comp_univariateEquiv_symm_X V τ ψ' hψ', ← map_pow]
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.teichmuller_mem_span_of_le V (c := τ ^ M) (d := ϖ) (by rw [map_pow]; exact hM.le)
      exact (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))) this
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.algHom_mem_of_coeff_mem J _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) g') hcoef M hMJ
    rw [AlgHom.comp_apply] at this
    change ψ' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O)).symm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv (WittVector p O) g')) ∈ J at this
    rwa [AlgEquiv.symm_apply_apply] at this
  have h1 := hlub.2 hub
  have h2 : V.v a * V.v ϖ < V.v a := by
    rw [hϖ]; exact mul_lt_of_lt_one_right ha hr1
  exact absurd h1 (not_le.2 h2)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.UnitCoefficients
