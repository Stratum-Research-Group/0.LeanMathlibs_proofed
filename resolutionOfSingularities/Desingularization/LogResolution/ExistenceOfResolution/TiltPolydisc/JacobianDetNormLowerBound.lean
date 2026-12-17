import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.BallRescaling
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness.SectionWitness
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.TeichmullerMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianDetNormOfPolydiscSection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianNormBoundConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.UntiltNormRescaling
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.DistinguishedPowerSeriesSpan
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftOfQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaConstNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianDetNormLowerBound
section
open MvPowerSeries NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.polydiscSectionOfLogLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsRescaledPowerSeriesSection V n S S' := by
  classical
  intro _hAC C C' L _Del T γ I δ f₀ hδ hK h1 h2 h3 _hDel h5 h6 j' τ' hL hD J π₀ h ρ hJ hJFF hπ hρ0 hρv
  have hdom := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  obtain ⟨⟨J', hJ'⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) n S' C' j'
  obtain ⟨⟨τ, hLj, -⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.logLiftFunctoriality V n n S S' C C' L j' τ' J' J hL hJ' hJ
  have hDj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((j'.comp L.Φ) (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C _ τ hLj
  have hspan : Ideal.span {(j'.comp L.Φ) (C.equation p)} = Ideal.span {j' (C'.equation p)} := by
    rw [RingHom.comp_apply, L.map_relation, map_mul]; exact Ideal.span_singleton_mul_left_unit (L.v_unit.map j') _
  have hcong : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (L.Φ (C.equation p))) x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) x := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.untiltNorm_congr_span V hspan
  have hcc : constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) = (j'.comp L.Φ) (C.equation p) := by rw [← hJFF, hJ.1]
  obtain ⟨hT, hmul, -, -, hzero, hle1, hcg, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hDj
  have hmemI : ∀ s', s' ∈ Ideal.span {C'.equation p} → j' s' ∈ Ideal.span {(j'.comp L.Φ) (C.equation p)} := by
    intro s' hs
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [hspan, map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hTle : ∀ f ∈ T, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) ((j'.comp L.Φ) f) ≤
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) ((j'.comp L.Φ) f₀) := by
    intro f hf
    obtain ⟨c, hc⟩ := h2 f hf
    have e := hcg ((j'.comp L.Φ) f) ((j'.comp L.Φ) f₀ * j' c) (by
      have := hmemI _ hc; rwa [map_sub, map_mul] at this)
    rw [e, hmul]; exact mul_le_of_le_one_right (by positivity) (hle1 _)
  have hsup : (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) ((j'.comp L.Φ) f) : ℝ)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) ((j'.comp L.Φ) f₀) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.iSup_mem_eq_of_forall_le T _ f₀ h1 hTle
  have hf0pos : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) ((j'.comp L.Φ) f₀) ≠ 0 := by
    have e6 := h6 j' τ' hL hD
    have e6' : (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ f)) : ℝ)) =
        ⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) ((j'.comp L.Φ) f) : ℝ) := by
      simp only [RingHom.comp_apply, hcong]
    rw [e6', hsup] at e6
    obtain ⟨w, hw, hwe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_isUnit_map_monomial_eq_teichmuller_mul V C' j' τ' hL δ hδ
    obtain ⟨hT', hmul', -, -, -, -, -, -, -, hunit', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
    rw [hwe, hmul', hT', hunit' w hw, mul_one] at e6
    intro h0
    rw [h0] at e6
    have : V.v (∏ l, τ' l ^ δ l) = 0 := by exact_mod_cast e6.symm
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.prod_pow_ne_zero_of_isLift V C' j' τ' hL δ hδ (V.eq_zero _ this)
  obtain ⟨c, hcv⟩ := V.exists_val _ (pos_iff_ne_zero.2 hf0pos) (hle1 _)
  have hc0 : c ≠ 0 := fun h0 => hf0pos (by rw [← hcv, h0, map_zero])
  let κ : S →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) :=
    (Ideal.Quotient.mk _).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ).comp J)
  let z := Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)})
    (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p c))
  have hz : ∀ x, z * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.mem_span_distinguishedPowerSeries_of_algebraMap_mul_mem V π₀ c _ y hπ hc0 hx
  have hker : ∀ s, L.Φ s ∈ Ideal.span {C'.equation p} → κ s = 0 := by
    intro s hs
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.1 (hK s hs)
    show Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J s)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hk, map_mul, map_mul, hJFF]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  let r : Fin n → ℝ := fun i =>
    if i ∈ I then (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) ((j'.comp L.Φ) (∏ l, C.coord l ^ γ l)) : ℝ) else 1
  have hr : ∀ i, (V.v (ρ i) : ℝ) = r i := by
    intro i
    simp only [r]
    rw [hρv i]
    split_ifs with hi
    · simp only [RingHom.comp_apply, hcong]
    · simp
  have hs0 : (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) ((j'.comp L.Φ) f) : ℝ)) = ((V.v c : ℝ≥0) : ℝ) := by
    rw [hsup, hcv]
  have hwin : ∀ (a : S) (m : ℕ), (∀ (j'' : S →+* WittVector p O) (τ'' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j'' τ'' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j'' (C.equation p)) →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j'' (C.equation p)) (j'' a) : ℝ) ≤ (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j'' (C.equation p)) (j'' f) : ℝ)) ^ m) →
      ∃ q, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J a) - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p c) ^ m * q ∈
        Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} := by
    intro a m ha
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_sub_teichmuller_pow_mul_mem_span_of_untiltNorm_le V π₀ c h (J a) ρ m hπ hc0
    intro ε ψ hψ
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_ball_bound V C T (j'.comp L.Φ) τ hLj J hJ r ρ hρ0 hr
      (fun j'' τ'' hl hd hin => h5 (j'.comp L.Φ) j'' τ τ'' hLj hl hDj hd hin) (V.v c) hs0 a m ha ε ψ hψ
    rwa [hJFF] at this
  have hpowN : ∀ (x : WittVector p O) (m : ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) (x ^ m) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) x ^ m := by
    intro x m
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact hunit 1 isUnit_one
    | succ m ih => rw [pow_succ, hmul, ih, pow_succ]
  have hdata : ∀ s', ∃ (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness L.Φ κ (Ideal.span {C'.equation p}) z s')
      (q q₁ : MvPowerSeries (Fin n) (WittVector p O)),
      D.numeratorValue = Ideal.Quotient.mk _ q ∧ D.denominatorValue = Ideal.Quotient.mk _ q₁ ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J D.numerator) - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p c) ^ D.exponent * q ∈
        Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J D.denominator) - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        (WittVector.teichmuller p c) ^ D.exponent * q₁ ∈
        Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) ((j'.comp L.Φ) D.denominator) = V.v c ^ D.exponent := by
    intro s'
    obtain ⟨m, u, a, a₁, hu, hua₁, hua, hnorm⟩ := h3 s'
    obtain ⟨q, hq⟩ := hwin a m (fun j'' τ'' hl hd => (hnorm j'' τ'' hl hd).1)
    obtain ⟨q₁, hq₁⟩ := hwin a₁ m (fun j'' τ'' hl hd => (hnorm j'' τ'' hl hd).2)
    have hn₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) ((j'.comp L.Φ) a₁) = V.v c ^ m := by
      obtain ⟨U, hU⟩ := hu
      obtain ⟨v', hv'⟩ := Ideal.Quotient.mk_surjective (↑U⁻¹ : S' ⧸ Ideal.span {C'.equation p})
      have k1 : Ideal.Quotient.mk (Ideal.span {C'.equation p}) (u * v') = Ideal.Quotient.mk _ 1 := by
        rw [map_mul, hv', ← hU, Units.mul_inv, map_one]
      have k2 := hmemI _ (Ideal.Quotient.eq.1 k1)
      rw [map_sub, map_mul, map_one] at k2
      have e1 := hcg _ _ k2
      rw [hmul, hunit 1 isUnit_one] at e1
      have hu1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) (j' u) = 1 := by
        refine le_antisymm (hle1 _) ?_
        calc (1 : ℝ≥0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V _ (j' u) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V _ (j' v') := e1.symm
          _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V _ (j' u) * 1 := mul_le_mul_of_nonneg_left (hle1 _) (by positivity)
          _ = _ := mul_one _
      have k3 := hmemI _ hua₁
      rw [map_sub, map_mul, map_pow] at k3
      have e2 := hcg _ _ k3
      rw [hmul, hpowN, hu1, mul_one] at e2
      rw [hcv]; exact e2.symm
    refine ⟨⟨m, a, a₁, Ideal.Quotient.mk _ q, Ideal.Quotient.mk _ q₁,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.isUnit_quotient_mk_of_untiltNorm_eq_pow V π₀ c h (J a₁) q₁ ρ m hπ hc0 hq₁ (by rw [hcc, hJ.1]; exact hn₁), ?_, ?_, ?_⟩,
      q, q₁, rfl, rfl, hq, hq₁, hn₁⟩
    · have e : L.Φ a - L.Φ a₁ * s' = -(L.Φ f₀ ^ m * u * s' - L.Φ a) + (L.Φ f₀ ^ m * u - L.Φ a₁) * s' := by ring
      rw [e]; exact Ideal.add_mem _ (Submodule.neg_mem _ hua) (Ideal.mul_mem_right _ _ hua₁)
    · show Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)})
          (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p c)) ^ m *
        Ideal.Quotient.mk _ q = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J a))
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq, ← neg_sub]; exact Submodule.neg_mem _ hq
    · show Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)})
          (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p c)) ^ m *
        Ideal.Quotient.mk _ q₁ = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J a₁))
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq, ← neg_sub]; exact Submodule.neg_mem _ hq₁
  have hd : ∀ s', Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.SectionWitness L.Φ κ (Ideal.span {C'.equation p}) z s') :=
    fun s' => (hdata s').elim fun D _ => ⟨D⟩
  obtain ⟨σ, hσΦ, hσI, hσspec⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_section_of_witness L.Φ κ _ z hz hker hd
  have hccl : ∀ (s' : S') (g : MvPowerSeries (Fin n) (WittVector p O)), Ideal.Quotient.mk _ g = σ s' →
      constantCoeff g - j' s' ∈ Ideal.span {(j'.comp L.Φ) (C.equation p)} := by
    intro s' g hg
    obtain ⟨D, q, q₁, hDq, hDq₁, hq, hq₁, hn₁⟩ := hdata s'
    have hs := hσspec s' D
    rw [← hg, hDq, hDq₁, ← map_mul, Ideal.Quotient.eq] at hs
    have k1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.constantCoeff_mem_span_singleton hs
    have k2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.constantCoeff_mem_span_singleton hq
    have k3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.constantCoeff_mem_span_singleton hq₁
    simp only [map_sub, map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_rescaleTeichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_algebraMap, hcc, hJ.1] at k1 k2 k3
    have k4 := hmemI _ D.numerator_sub_mul_mem
    rw [map_sub, map_mul] at k4
    let π := Ideal.Quotient.mk (Ideal.span {(j'.comp L.Φ) (C.equation p)})
    have e1 : π (constantCoeff g) * π (constantCoeff q₁) = π (constantCoeff q) := by
      rw [← map_mul]; exact Ideal.Quotient.eq.2 k1
    have e2 : π (WittVector.teichmuller p c) ^ D.exponent * π (constantCoeff q) = π ((j'.comp L.Φ) D.numerator) := by
      rw [← map_pow, ← map_mul]; exact (Ideal.Quotient.eq.2 k2).symm
    have e3 : π (WittVector.teichmuller p c) ^ D.exponent * π (constantCoeff q₁) = π ((j'.comp L.Φ) D.denominator) := by
      rw [← map_pow, ← map_mul]; exact (Ideal.Quotient.eq.2 k3).symm
    have e4 : π ((j'.comp L.Φ) D.numerator) = π ((j'.comp L.Φ) D.denominator) * π (j' s') := by
      rw [← map_mul]; exact Ideal.Quotient.eq.2 k4
    have key : (constantCoeff g - j' s') * (j'.comp L.Φ) D.denominator ∈ Ideal.span {(j'.comp L.Φ) (C.equation p)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      show π ((constantCoeff g - j' s') * (j'.comp L.Φ) D.denominator) = 0
      rw [map_mul, map_sub]
      linear_combination (-(π (constantCoeff g))) * e3 + π (WittVector.teichmuller p c) ^ D.exponent * e1 + e2 + e4
    have hz0 := (hzero _).2 key
    rw [hmul, hn₁] at hz0
    have hne : V.v c ^ D.exponent ≠ 0 := pow_ne_zero _ (fun h0 => hc0 (V.eq_zero _ h0))
    exact (hzero _).1 ((mul_eq_zero.1 hz0).resolve_right hne)
  refine ⟨σ, hσΦ, hσI _ (Ideal.mem_span_singleton_self _), fun s' g hg => by rw [hcc]; exact hccl s' g hg, ?_⟩
  intro i hi ε ψ g hψ hg
  have hα : 1 ≤ C'.α i := C'.α_pos i hi
  obtain ⟨g', hg'⟩ := Ideal.Quotient.mk_surjective
    (σ (C'.coord i ^ (C'.α i - 1) * (∏ l ∈ Finset.univ.erase i, C'.coord l ^ C'.α l) * L.wπ))
  have hprod : C'.coord i * (C'.coord i ^ (C'.α i - 1) * (∏ l ∈ Finset.univ.erase i, C'.coord l ^ C'.α l) * L.wπ) =
      L.Φ (∏ l, C.coord l ^ C.α l) := by
    rw [L.hπ, ← Finset.mul_prod_erase Finset.univ (fun l => C'.coord l ^ C'.α l) (Finset.mem_univ i)]
    have e : C'.coord i ^ C'.α i = C'.coord i * C'.coord i ^ (C'.α i - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]; ring
  have hmk : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) (g * g') =
      Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J (∏ l, C.coord l ^ C.α l))) := by
    rw [map_mul, hg, hg', ← map_mul, hprod]; exact hσΦ _
  obtain ⟨W, hW, hWe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.exists_isUnit_powerSeriesExtension_monomial_eq V C (j'.comp L.Φ) τ hLj J hJ
  rw [hWe, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ).map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_algebraMap] at hmk
  have hmem := Ideal.Quotient.eq.1 hmk
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries] at hmem
  obtain ⟨hmc, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst V n π₀ (∏ l, τ l ^ C.α l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ h) g g' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ W) hπ hLj.2.1
    (hW.map _) hmem ε ψ hψ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries]
  have hξψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ h))) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpenUnitBallEvaluation.map_distinguishedPowerSeries]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V _ _ hπ
  obtain ⟨w, hw, he⟩ := hL.1 i hi
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzConstantTerm.untiltNorm_sub_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξψ _ _).trans (max_le ?_ ?_)
  · rw [hmc, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.constantCoeff_rescaleTeichmuller, hcc, hcg _ _ (hccl _ g hg), he, hmul, hT, hunit w hw, mul_one]
  · obtain ⟨hTψ, hmulψ, -, -, -, -, -, -, -, hunitψ, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξψ
    rw [he, hmulψ, hTψ, hunitψ w hw, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.jacobianDetNormLowerBound (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianNormBoundOnPolydisc V n S S' :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.jacobianDetNormLowerBound_of_polydiscSection V n S S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.polydiscSectionOfLogLift V n S S')

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianDetNormLowerBound
