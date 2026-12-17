import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.RootApproximation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceTheorems
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.BoundaryMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormRootsPower
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormRootsPowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltRootsNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.UniformNormExponent
open NNReal Polynomial

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.corresponds_of_definesSamePoint {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (τ' : S →+* O)
    (jτ' : S →+* WittVector p O) (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ') (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ' jτ')
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (C.equation p)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j τ' := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondsIffInBall V n S hAC C j jτ' τ₀ τ' hL hD ht hT).2
  refine ⟨fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.valuation_constantCoeff_lt_one_of_mem_span V hD (hS.2 s), ?_⟩
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jτ' j = 0 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
    apply le_antisymm _ zero_le
    refine Finset.sup_le fun i _ => ?_
    rw [((hN _ hD).2.2.2.2.1 _).2 (hS.2 _), zero_div]
  rw [h0]
  exact zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.exists_uniform_norm_exponent {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Tb : Finset S) (M : ℕ) :
    ∃ (E : ℕ) (T : Finset S), 0 < E ∧ (∏ i, C.coord i ^ C.α i) ^ (M * E) ∈ T ∧
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
    ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O) (τ : S →+* O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) →
      (∀ τ' : S →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C j τ' → (Tb.sup fun x => V.v (τ' x)) = Tb.sup fun x => V.v (τ x)) →
      (∀ τ' : S →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ' → V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ') ^ M ≤ Tb.sup fun x => V.v (τ' x)) →
      (Tb.sup fun x => V.v (τ x)) ^ E = T.sup fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j t) := by
  classical
  choose Dx ax hDx hax using fun x : S => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.exists_uniform_root_approximation (p := p) C x M
  obtain ⟨D0, a0, hD0, h0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.exists_uniform_root_approximation (p := p) C (0 : S) M
  set E := (Tb.sup Dx).factorial with hE
  have hE0 : E ≠ 0 := Nat.factorial_ne_zero _
  refine ⟨E, (Tb.sigma fun x => (Finset.univ : Finset (Fin (Dx x)))).image
      (fun σ => ax σ.1 σ.2 ^ (E / ((σ.2 : ℕ) + 1))) ∪ {(∏ i, C.coord i ^ C.α i) ^ (M * E)},
    Nat.pos_of_ne_zero hE0, Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
  intro O _ _ _ V hAC j τ₀ τ hL hD hconst hM
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨hTm, hmul, -, -, -, -, hcong, -⟩ := hN _ hD
  choose lam hpoly hroot hcov using fun x => hax x O V hAC j τ₀ hL hD
  obtain ⟨lam0, -, hroot0, -⟩ := h0 O V hAC j τ₀ hL hD
  obtain ⟨τ'0, jτ'0, ht0, hT0, hS0, -⟩ := hroot0 ⟨0, hD0⟩
  have hK : ∀ (τ' : S →+* O) (jτ' : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ' jτ' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (C.equation p) → (Tb.sup fun x => V.v (τ' x)) = Tb.sup fun x => V.v (τ x) :=
    fun τ' jτ' ht hT hS => hconst τ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.corresponds_of_definesSamePoint V hAC C j τ₀ hL hD τ' jτ' ht hT hS)
  set r := V.v (∏ i, τ₀ i ^ C.α i) with hr
  have hr0 : r = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ'0) := by
    rw [hr, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_boundaryMonomial_eq V hN C j τ₀ hL hD, hcong _ _ (hS0.2 _)]
    have hx : jτ'0 (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ'0) := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow, hT0.2]
    rw [hx, hTm]
  have hGd : (Tb.sup fun x => V.v (τ x)) =
      max (Tb.sup fun x => Finset.univ.sup fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (lam x k)) (r ^ M) := by
    rw [← hK τ'0 jτ'0 ht0 hT0 hS0]
    set g := Tb.sup fun x => V.v (τ'0 x) with hgdef
    have hrm : r ^ M ≤ g := by rw [hr0]; exact hM τ'0 ht0
    apply le_antisymm
    · refine Finset.sup_le fun x hx => ?_
      obtain ⟨k, hk⟩ := hcov x τ'0 jτ'0 ht0 hT0 hS0
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_untiltNorm_congr V hN hD hk
      rw [hTm] at h1
      calc V.v (τ'0 x) ≤ max (V.v (τ'0 x)) (r ^ M) := le_max_left _ _
        _ = max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (lam x k)) (r ^ M) := h1.symm
        _ ≤ _ := max_le_max (le_trans (Finset.le_sup (f := fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (lam x k))
            (Finset.mem_univ k)) (Finset.le_sup (f := fun x => Finset.univ.sup fun k =>
              _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (lam x k)) hx)) le_rfl
    · refine max_le (Finset.sup_le fun x hx => Finset.sup_le fun k _ => ?_) hrm
      obtain ⟨τ', jτ', ht, hT, hS, hk⟩ := hroot x k
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_untiltNorm_congr V hN hD hk
      rw [hTm] at h1
      have hg' : g = Tb.sup fun x => V.v (τ' x) := by
        rw [hgdef, hK τ'0 jτ'0 ht0 hT0 hS0, hK τ' jτ' ht hT hS]
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (lam x k) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (lam x k)) (r ^ M) :=
            le_max_left _ _
        _ = max (V.v (τ' x)) (r ^ M) := h1
        _ ≤ g := max_le (by rw [hg']; exact Finset.le_sup (f := fun x => V.v (τ' x)) hx) hrm
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j ((∏ i, C.coord i ^ C.α i) ^ (M * E))) = r ^ (M * E) := by
    rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_pow V hN hD, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_boundaryMonomial_eq V hN C j τ₀ hL hD]
  rw [hGd]
  calc (max (Tb.sup fun x => Finset.univ.sup fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (lam x k)) (r ^ M)) ^ E
      = max (Tb.sup fun x => (Finset.univ.sup fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (lam x k)) ^ E)
          (r ^ (M * E)) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_pow_eq_max_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.finset_sup_pow _ _ hE0, ← pow_mul]
    _ = max (Tb.sup fun x => Finset.univ.sup fun i : Fin (Dx x) =>
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (ax x i)) ^ (E / ((i : ℕ) + 1))) (r ^ (M * E)) := by
        congr 1
        refine Finset.sup_congr rfl fun x hx => ?_
        refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.sup_untiltNorm_roots_pow_eq_sup_coeff_pow V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldIsValued_of_untiltNormIsValuation V hN) hD (hDx x) (fun i => j (ax x i)) (lam x) (hpoly x) E
          fun i => Nat.dvd_factorial (Nat.succ_pos _) ?_
        exact le_trans (Nat.succ_le_of_lt i.2) (Finset.le_sup (f := Dx) hx)
    _ = _ := by
        rw [Finset.sup_union, Finset.sup_image, Finset.sup_singleton, Finset.sup_sigma, hπ]
        congr 1
        refine Finset.sup_congr rfl fun x _ => Finset.sup_congr rfl fun i _ => ?_
        simp only [Function.comp_apply, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_pow V hN hD]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.UniformNormExponent
