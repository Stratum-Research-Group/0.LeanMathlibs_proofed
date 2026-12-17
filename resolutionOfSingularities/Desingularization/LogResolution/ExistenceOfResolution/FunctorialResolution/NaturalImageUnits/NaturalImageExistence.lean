import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.LocalizingUnits
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.NaturalImageExistence
open NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.untiltRingNorm_mk (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (Ideal.Quotient.mk _ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x := by
  obtain ⟨-, -, -, -, -, -, hcong, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm
  apply hcong
  rw [← Ideal.Quotient.eq]
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.untiltNorm_of_isUnit (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {w : WittVector p O} (hw : IsUnit w) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w = 1 := by
  obtain ⟨hT, hM, -, -, -, hle, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  obtain ⟨w', hw'⟩ := hw.exists_right_inv
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w' = 1 := by
    rw [← hM, hw', ← map_one (WittVector.teichmuller p), hT, map_one]
  have a := hle w
  have b := hle w'
  by_contra hne
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w < 1 := lt_of_le_of_ne a hne
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w' < 1 := by
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hlt
  rw [h1] at this
  exact lt_irrefl _ this

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.exists_isNaturalImage {p : ℕ} [Fact p.Prime] {sB : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s}
    {ρ : X.V ⟶ Bs.X.V} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (j : D.chart.S →+* WittVector p O) (β : Fin D.baseChart.n → O)
    (J : D.deformationRing →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.chart j) (hβ : ∀ i, Vp.v (β i) < 1) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.IsNaturalPoint D j β J)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (J D.deformation.FFn)) : ∃ j' : D.chart.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.chart j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.IsNaturalImage D J j' := by
  obtain ⟨⟨τ₀, hL⟩, -⟩ := hj
  obtain ⟨hJι, hJb⟩ := hJ
  obtain ⟨hTN, hMN, -, -, hZN, hleN, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD
  set π₀ := ∏ i, τ₀ i ^ D.chart.C.α i with hπ₀def
  let r : ℝ≥0 := max (max (Vp.v π₀) (Finset.univ.sup fun b => Vp.v (β b))) (1 / 2)
  have hsup : (Finset.univ.sup fun b => Vp.v (β b)) < 1 := by
    rw [Finset.sup_lt_iff (by norm_num)]
    intro b _; exact hβ b
  have hr1 : r < 1 := max_lt (max_lt hL.2.2 hsup) (by norm_num)
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  obtain ⟨ϖ, hϖ⟩ := Vp.exists_val r hr0 hr1.le
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hϖ
    exact (ne_of_lt hr0) hϖ
  have hϖ1 : Vp.v ϖ < 1 := hϖ ▸ hr1
  let I : Ideal (WittVector p O) := Ideal.span {((p : ℕ) : WittVector p O), WittVector.teichmuller p ϖ}
  have hC : IsAdicComplete I (WittVector p O) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete Vp) ϖ hϖ0 hϖ1
  have hIJ : I ≤ (⊥ : Ideal (WittVector p O)).jacobson := IsAdicComplete.le_jacobson_bot I
  have hTm : ∀ c, Vp.v c ≤ Vp.v ϖ → WittVector.teichmuller p c ∈ I := by
    intro c hc
    obtain ⟨d, rfl⟩ := Vp.dvd_of_le c ϖ hc
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hp : ((p : ℕ) : WittVector p O) ∈ I := Ideal.subset_span (by simp)
  have hdvd : WittVector.teichmuller p π₀ ∣ j (∏ k, D.chart.C.coord k ^ D.chart.C.α k) := by
    rw [hπ₀def, map_prod, map_prod]
    apply Finset.prod_dvd_prod_of_dvd
    intro k _
    rw [map_pow, map_pow]
    by_cases hk : k ∈ D.chart.C.xs
    · obtain ⟨w, _, hw⟩ := hL.1 k hk
      exact pow_dvd_pow_of_dvd (hw ▸ dvd_mul_right _ _) _
    · rw [D.chart.C.α_zero k hk, pow_zero, pow_zero]
  have hxα : J (D.deformation.ι₁ (∏ k, D.chart.C.coord k ^ D.chart.C.α k)) ∈ I := by
    rw [← RingHom.comp_apply, hJι]
    obtain ⟨c, hc⟩ := hdvd
    rw [hc]
    refine Ideal.mul_mem_right _ _ (hTm _ ?_)
    rw [hϖ]; exact le_max_of_le_left (le_max_left _ _)
  have hb : ∀ b, J (D.deformation.bv b) ∈ I := by
    intro b
    rw [hJb b]
    refine hTm _ ?_
    rw [hϖ]
    exact le_max_of_le_left (le_max_of_le_right (Finset.le_sup (f := fun b => Vp.v (β b)) (Finset.mem_univ b)))
  have hg : IsUnit (J D.deformation.g) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.isUnit_apply_localizingElement D.deformation I hIJ J hp hxα hb
  let ξ := J D.deformation.FFn
  let ψ₁ : D.deformationRing ⧸ Ideal.span {D.deformation.FFn} →+* WittVector p O ⧸ Ideal.span {ξ} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp J) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hψg : IsUnit (ψ₁ (Ideal.Quotient.mk _ D.deformation.g)) := hg.map (Ideal.Quotient.mk (Ideal.span {ξ}))
  let φ : Localization.Away (Ideal.Quotient.mk (Ideal.span {D.deformation.FFn}) D.deformation.g) →+* WittVector p O ⧸ Ideal.span {ξ} :=
    IsLocalization.Away.lift _ hψg
  have hφ : ∀ s₁ : D.deformationRing, φ (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {D.deformation.FFn}) s₁)) =
      Ideal.Quotient.mk _ (J s₁) := by
    intro s₁
    simp only [φ, IsLocalization.Away.lift_eq]
    rfl
  let η : D.chart.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ := φ.comp D.deformation.tS
  have hηt : ∀ i ∈ D.chart.C.xs, η (D.chart.C.coord i) = Ideal.Quotient.mk _ (j (D.chart.C.coord i)) * φ (D.deformation.u i) := by
    intro i hi
    obtain ⟨-, ht⟩ := D.deformation.hu i hi
    simp only [η, RingHom.comp_apply, ht, map_mul, hφ]
    rw [← RingHom.comp_apply J, hJι]
  have hFF : η (D.chart.C.equation p) = 0 := by
    simp only [η, RingHom.comp_apply, D.deformation.liftHom_equation, map_zero]
  have hti : ∀ i ∈ D.chart.C.xs, η (D.chart.C.coord i) ≠ 0 := by
    intro i hi
    rw [hηt i hi, Ne, ((D.deformation.hu i hi).1.map φ).mul_left_eq_zero]
    intro h0
    have hz := (hZN _).2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    obtain ⟨w, hw, hjw⟩ := hL.1 i hi
    rw [hjw, hMN, hTN, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.untiltNorm_of_isUnit Vp hD hw, mul_one] at hz
    have hτ : τ₀ i = 0 := Vp.eq_zero _ hz
    apply hL.2.1
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hτ]; exact zero_pow (by have := D.chart.C.α_pos i hi; omega))
  have hxlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η (∏ i, D.chart.C.coord i ^ D.chart.C.α i)) < 1 := by
    let U := ∏ k, (if k ∈ D.chart.C.xs then D.deformation.u k else 1) ^ D.chart.C.α k
    have hηx : η (∏ i, D.chart.C.coord i ^ D.chart.C.α i) =
        Ideal.Quotient.mk _ (j (∏ i, D.chart.C.coord i ^ D.chart.C.α i)) * φ U := by
      simp only [U, map_prod, map_pow, ← Finset.prod_mul_distrib, ← mul_pow]
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k ∈ D.chart.C.xs
      · rw [if_pos hk, ← hηt k hk]
      · rw [D.chart.C.α_zero k hk, pow_zero, pow_zero]
    obtain ⟨Ũ, hŨ⟩ := Ideal.Quotient.mk_surjective (φ U)
    obtain ⟨c, hc⟩ := hdvd
    rw [hηx, ← hŨ, ← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.untiltRingNorm_mk Vp hD, hc, hMN, hMN, hTN]
    calc Vp.v π₀ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ c * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ Ũ ≤ Vp.v π₀ * 1 * 1 := by
          gcongr
          · exact hleN _
          · exact hleN _
      _ < 1 := by rw [mul_one, mul_one]; exact hL.2.2
  obtain ⟨j', τ₀', hL', hmk, hsp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint Vp D.chart.n D.chart.S hAC D.chart.C ξ η hD hFF hti hxlt
  exact ⟨j', ⟨⟨τ₀', hL'⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp D.chart.n D.chart.S D.chart.C j' τ₀' hL'⟩, hsp.symm, φ, hφ,
    fun s => (hmk s).symm⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.NaturalImageExistence
