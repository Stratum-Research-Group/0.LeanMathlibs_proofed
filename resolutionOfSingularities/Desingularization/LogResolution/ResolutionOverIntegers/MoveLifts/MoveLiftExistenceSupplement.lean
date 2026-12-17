import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdicLiftUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductionsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
section

open NNReal

universe u w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) (j : SB →+* WittVector p O) (τ : Fin nB → O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ) :
    ∃ W : (WittVector p O)ˣ, j (∏ l, CB.coord l ^ (N * CB.α l)) =
      WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N) * (W : WittVector p O) := by
  have key : ∀ l, ∃ W : (WittVector p O)ˣ, (j (CB.coord l)) ^ (N * CB.α l) =
      WittVector.teichmuller p (τ l ^ (N * CB.α l)) * (W : WittVector p O) := by
    intro l
    by_cases hl : l ∈ CB.xs
    · obtain ⟨w, hw, he⟩ := hj.1 l hl
      refine ⟨hw.unit ^ (N * CB.α l), ?_⟩
      rw [he, mul_pow, map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    · refine ⟨1, ?_⟩
      rw [CB.α_zero l hl]
      simp
  choose W hW using key
  refine ⟨∏ l, W l, ?_⟩
  rw [map_prod, Units.coe_prod]
  simp_rw [map_pow, hW]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← map_prod, ← map_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← pow_mul, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (j : SB →+* WittVector p O) (τ : Fin nB → O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ)
    (N : ℕ) : V.v ((∏ i, τ i ^ CB.α i) ^ N) ≠ 0 := by
  intro h
  rw [map_pow] at h
  exact hj.2.1 (V.eq_zero _ (pow_eq_zero_iff'.mp h).1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_lt_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (j : SB →+* WittVector p O) (τ : Fin nB → O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ)
    (N : ℕ) (hN : 1 ≤ N) : V.v ((∏ i, τ i ^ CB.α i) ^ N) < 1 := by
  rw [map_pow]
  exact pow_lt_one₀ zero_le hj.2.2 (by omega)

end

section

open NNReal

universe u w'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.existsMoveLift {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift V nB SB := by
  intro _ CB N j τ β hN hj _
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V CB N j τ hj
  have hne : (∏ i, τ i ^ CB.α i) ^ N ≠ 0 := fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_ne_zero V CB j τ hj N (by rw [h, map_zero])
  have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_lt_one V CB j τ hj N hN
  let I : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N)}
  have hI : IsAdicComplete I (WittVector p O) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V _ hne hlt
  let tgt : Fin nB → WittVector p O := fun i =>
    j (CB.coord i) + j (CB.logCoordOrOne i) * j (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i)
  let φ : MvPolynomial (Fin nB) ℤ →+* WittVector p O := MvPolynomial.eval₂Hom (Int.castRingHom _) tgt
  have hmem : ∀ i, tgt i - j (CB.coord i) ∈ I := by
    intro i
    rw [Ideal.mem_span_singleton]
    refine ⟨j (CB.logCoordOrOne i) * (W : WittVector p O) * WittVector.teichmuller p (β i), ?_⟩
    simp only [tgt, hW]
    ring
  have hcomp : ((Ideal.Quotient.mk I).comp j).comp CB.τ = (Ideal.Quotient.mk I).comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((((Ideal.Quotient.mk I).comp j).comp CB.τ).comp MvPolynomial.C)
        (((Ideal.Quotient.mk I).comp φ).comp MvPolynomial.C)) r
    · intro i
      simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_X']
      rw [Ideal.Quotient.eq, ← neg_sub]
      exact I.neg_mem (hmem i)
  obtain ⟨η, ⟨hη1, hη2⟩, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUnique_lift_of_isAdicComplete nB SB CB (WittVector p O) I hI φ ((Ideal.Quotient.mk I).comp j) hcomp
  have ht : ∀ i, η (CB.coord i) = tgt i := fun i => by
    show η (CB.τ (MvPolynomial.X i)) = tgt i
    rw [← RingHom.comp_apply, hη1]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hdiff : ∀ s, η s - j s ∈ I := fun s => by
    rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun hη2 s
  have hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j η := by
    intro s
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hdiff s)
    rw [← hc, map_mul]
    have e : WittVector.constantCoeff (WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N)) =
        (∏ i, τ i ^ CB.α i) ^ N := WittVector.teichmuller_coeff_zero (p := p) _
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) hlt
  have hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB η τ := by
    refine ⟨fun i hi => ?_, hj.2.1, hj.2.2⟩
    obtain ⟨w, hw, he⟩ := hj.1 i hi
    refine ⟨w * (1 + WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N) *
      ((W : WittVector p O) * WittVector.teichmuller p (β i))),
      hw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
    rw [ht i]
    simp only [tgt]
    rw [hW]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    rw [if_pos hi, he]
    ring
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V nB SB CB η τ hlift
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  have hν : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (η (CB.equation p)) (j (CB.logCoordOrOne i)) ≠ 0 := by
    intro i
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    split_ifs with hi
    · obtain ⟨w, hw, he⟩ := hj.1 i hi
      rw [he, hmul, hTm, hunit w hw, mul_one]
      intro h0
      apply hj.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [V.eq_zero _ h0]
      exact zero_pow (by have := CB.α_pos i hi; omega)
    · rw [map_one, hunit 1 isUnit_one]
      exact one_ne_zero
  refine ⟨η, ⟨hsc, ht⟩, hlift, hD, hsc, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  rw [NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [ht i]
  simp only [tgt, add_sub_cancel_left]
  rw [hW, hmul, hmul, hmul, hTm, hTm, hunit _ W.isUnit, mul_one, mul_assoc, mul_div_cancel_left₀ _ (hν i),
    map_pow]

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
