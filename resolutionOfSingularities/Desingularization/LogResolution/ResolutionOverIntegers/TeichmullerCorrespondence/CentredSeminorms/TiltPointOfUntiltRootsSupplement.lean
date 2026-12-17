import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.BoundaryMonomialNorm
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormTiltBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormTiltBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOfUntiltRoots
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormRootsPower
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormRootsPowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOfUntiltRootsSupplement
section
open NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.exists_tiltPoint_isChartTiltOf_of_isChartLiftOf (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hLR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique V Λ) (red : Λ →+* kb)
    (hred : Function.Surjective red) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D)
    (T : Finset K) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) (Mb : ℕ) (cb : Tb → Kb)
    (hcb : ((D.πRb : Kb)) ^ Mb = ∑ f : Tb, cb f * f) (hcbR : ∀ f, cb f ∈ D.Rb)
    (H1 : ∀ P τP, D.Corresponds V P τP → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb)
    (d : ℕ) (c : Kb) (hc : c ∈ D.Rb)
    (hci : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb))
    (cS : D.S) (hcS : Ideal.Quotient.mk _ cS = D.ιb ⟨c, hc⟩)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O) (hP : D.IsChartLiftOf V P j) (τ₀ : Fin D.n → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V D.C j τ₀)
    (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O) (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ') (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ' jτ')
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (D.C.equation p)) :
    ∃ τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb, D.IsChartTiltOf V τP τ' ∧ D.Corresponds V P τP ∧ τP.seminorm c = V.v (τ' cS) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ∧
      (V.v (τ' cS) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d ∧ (V.v (∏ i, τ₀ i ^ D.C.α i) : ℝ) ^ Mb ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C j τ' := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (D.C.equation p)) := hP.2.2.2.1
  obtain ⟨τP, hτP, hC⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.tilt_of_same_center V hN hAC red hred D hRC
    (fun f g ξ hξ h => hLR ξ hξ f g h) P j hP τ' jτ' ht hT hS
  have hv : τP.seminorm c = V.v (τ' cS) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τP τ' hτP ⟨c, hc⟩ cS hcS
  have hH := (H1 P τP hC).symm
  have hr : V.v (∏ i, τ₀ i ^ D.C.α i) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ') := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_boundaryMonomial_eq V hN D.C j τ₀ hL hD, (hN _ hD).2.2.2.2.2.2.1 _ _ (hS.2 _),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.map_prod_coord_pow_eq_teichmuller_tiltUniformizer D τ' jτ' hT, (hN _ hD).1]
  refine ⟨τP, hτP, hC, hv, hH, ?_, ?_, ?_⟩
  · rw [← hv, ← hH]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltSeminorm_le_pow_of_mem_idealIntegralClosure V D τP τ' hτP Tb hTb d c hc hci
  · rw [hr, ← hH]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltUniformizer_pow_le_maxSeminorm V D Tb hTb Mb cb hcb hcbR τP τ' hτP
  · have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V D.C jτ' j = 0 := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
      apply le_antisymm _ bot_le
      refine Finset.sup_le fun i _ => ?_
      rw [((hN _ hD).2.2.2.2.1 _).2 (hS.2 _), zero_div]
      exact le_rfl
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondsIffInBall_of_untiltNormIsValuation V D.n D.S hN hAC D.C j jτ' τ₀ τ' hL hD ht hT).2
      ⟨fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.valuation_constantCoeff_lt_one_of_mem_span V hD (hS.2 s), ?_⟩
    rw [h0]
    exact bot_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.untiltSeminorm_lt_iff_exists_root_lt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hLR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique V Λ) (red : Λ →+* kb)
    (hred : Function.Surjective red) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D)
    (T : Finset K) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) (Mb : ℕ) (cb : Tb → Kb)
    (hcb : ((D.πRb : Kb)) ^ Mb = ∑ f : Tb, cb f * f) (hcbR : ∀ f, cb f ∈ D.Rb)
    (H1 : ∀ P τP, D.Corresponds V P τP → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb)
    (d : ℕ) (c : Kb) (hc : c ∈ D.Rb)
    (hci : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb))
    (cS : D.S) (hcS : Ideal.Quotient.mk _ cS = D.ιb ⟨c, hc⟩) (m : ℕ) (hm : m = Mb * d + 1)
    (D0 : ℕ) (hD0 : 1 ≤ D0) (a : Fin D0 → D.S) (x : D.R) (y : D.S)
    (hxy : Ideal.Quotient.mk (Ideal.span {D.C.equation p}) (a ⟨D0 - 1, by omega⟩) - D.ι x =
      Ideal.Quotient.mk _ ((∏ i, D.C.coord i ^ D.C.α i) ^ (m * D0) * y))
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O) (hP : D.IsChartLiftOf V P j) (τ₀ : Fin D.n → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V D.C j τ₀)
    (lam : Fin D0 → WittVector p O)
    (hpoly : (Polynomial.X ^ D0 + ∑ i : Fin D0, Polynomial.C (Ideal.Quotient.mk (Ideal.span {j (D.C.equation p)}) (j (a i))) *
        Polynomial.X ^ (D0 - 1 - (i : ℕ)) : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j (D.C.equation p)))) =
      ∏ k : Fin D0, (Polynomial.X - Polynomial.C (Ideal.Quotient.mk (Ideal.span {j (D.C.equation p)}) (lam k))))
    (hroot : ∀ k, ∃ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ' jτ' ∧
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (D.C.equation p) ∧
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k - WittVector.teichmuller p (τ' cS)) ≤ V.v (∏ i, τ₀ i ^ D.C.α i) ^ m)
    (hcov : ∀ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ' jτ' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (D.C.equation p) → ∃ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k - WittVector.teichmuller p (τ' cS)) ≤
        V.v (∏ i, τ₀ i ^ D.C.α i) ^ m) :
    P.seminorm (x : K) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ (d * D0) ∧
    ((∃ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d) → P.seminorm (x : K) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ (d * D0)) ∧
    (P.seminorm (x : K) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ (d * D0) → ∃ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d) ∧
    (∀ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d → ∃ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ' jτ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (D.C.equation p) ∧ (V.v (τ' cS) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d) ∧
    (∀ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ' jτ' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (D.C.equation p) →
      (V.v (τ' cS) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d → ∃ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d) := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (D.C.equation p)) := hP.2.2.2.1
  set t := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T with htdef
  set r := V.v (∏ i, τ₀ i ^ D.C.α i) with hrdef
  have hr0 : (0 : ℝ) < r := by
    have : r ≠ 0 := fun h0 => hL.2.1 (V.eq_zero _ h0)
    exact_mod_cast pos_iff_ne_zero.2 this
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hL.2.2
  have PB := fun τ' jτ' ht hT hS => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.exists_tiltPoint_isChartTiltOf_of_isChartLiftOf V hAC hLR red hred D hRC T Tb hTb Mb cb hcb hcbR H1 d c hc hci cS hcS
    P j hP τ₀ hL τ' jτ' ht hT hS
  obtain ⟨τ0, jτ0, ht0, hT0, hS0, -⟩ := hroot ⟨0, by omega⟩
  obtain ⟨-, -, -, -, -, -, hMb, -⟩ := PB τ0 jτ0 ht0 hT0 hS0
  have ht0' : 0 ≤ t := le_trans (pow_nonneg hr0.le _) hMb
  have hrm : (r : ℝ) ^ m < t ^ d := by
    calc (r : ℝ) ^ m = ((r : ℝ) ^ Mb) ^ d * r := by rw [hm, pow_succ, pow_mul]
      _ < ((r : ℝ) ^ Mb) ^ d * 1 := mul_lt_mul_of_pos_left hr1 (pow_pos (pow_pos hr0 _) _)
      _ = ((r : ℝ) ^ Mb) ^ d := mul_one _
      _ ≤ t ^ d := pow_le_pow_left₀ (pow_nonneg hr0.le _) hMb d
  have hmax : ∀ k (τ' : D.S →+* O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k - WittVector.teichmuller p (τ' cS)) ≤ r ^ m →
      max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) ((r : ℝ) ^ m) = max (V.v (τ' cS) : ℝ) ((r : ℝ) ^ m) := by
    intro k τ' hk
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_untiltNorm_congr V hN hD hk
    rw [(hN _ hD).1] at h1
    have h2 := congrArg (fun z : ℝ≥0 => (z : ℝ)) h1
    push_cast at h2
    exact h2
  have hroot_le : ∀ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) ≤ t ^ d := by
    intro k
    obtain ⟨τ', jτ', ht, hT, hS, hk⟩ := hroot k
    obtain ⟨-, -, -, -, -, hcv, -, -⟩ := PB τ' jτ' ht hT hS
    have h1 := hmax k τ' hk
    calc (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) ((r : ℝ) ^ m) :=
          le_max_left _ _
      _ = max (V.v (τ' cS) : ℝ) ((r : ℝ) ^ m) := h1
      _ ≤ t ^ d := max_le hcv hrm.le
  have hprod := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.untiltNorm_constCoeff_eq_prod_roots V hN hD D0 hD0 (fun i => j (a i)) lam hpoly
  set u := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (a ⟨D0 - 1, by omega⟩)) with hudef
  have hu : (u : ℝ) = ∏ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) := by
    rw [← NNReal.coe_prod]
    exact congrArg _ hprod
  have hcard : (Finset.univ : Finset (Fin D0)).card = D0 := by simp
  set N := m * D0 with hNdef
  set sx := a ⟨D0 - 1, by omega⟩ - (∏ i, D.C.coord i ^ D.C.α i) ^ N * y with hsx
  have hsxm : Ideal.Quotient.mk (Ideal.span {D.C.equation p}) sx = D.ι x := by
    rw [hsx, map_sub, ← hxy]
    ring
  have hPx : P.seminorm (x : K) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j sx) : ℝ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift V D P j hP x sx hsxm
  have happ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_untiltNorm_eq_of_sub_mem_span_prod_pow V hN D j τ₀ hL hD N (s := a ⟨D0 - 1, by omega⟩) (s' := sx) (y := y)
    (by rw [hsxm]; exact hxy)
  have happ' := congrArg (fun z : ℝ≥0 => (z : ℝ)) happ
  push_cast at happ'
  rw [← hudef, ← hPx] at happ'
  have hrN : (r : ℝ) ^ N < t ^ (d * D0) := by
    rw [hNdef, pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hrm (pow_nonneg hr0.le _) (by omega)
  have hule : (u : ℝ) ≤ t ^ (d * D0) := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.prod_le_pow_card (Finset.univ : Finset (Fin D0)) (fun k => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ)) (t ^ d)
      (fun _ => NNReal.coe_nonneg _) fun k _ => hroot_le k
    rw [hcard] at h
    rw [hu, pow_mul]
    exact h
  have hiff := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.lt_iff_lt_of_max_eq happ' hrN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc P.seminorm (x : K) ≤ max (P.seminorm (x : K)) ((r : ℝ) ^ N) := le_max_left _ _
      _ = max (u : ℝ) ((r : ℝ) ^ N) := happ'.symm
      _ ≤ _ := max_le hule hrN.le
  · rintro ⟨k, hk⟩
    apply hiff.1
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.prod_lt_pow_card (Finset.univ : Finset (Fin D0)) (fun k => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ)) (t ^ d)
      (fun _ => NNReal.coe_nonneg _) (fun k _ => hroot_le k) k (Finset.mem_univ _) hk
    rw [hcard] at h
    rw [hu, pow_mul]
    exact h
  · intro hx
    have h1 := hiff.2 hx
    by_contra hall
    push Not at hall
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.pow_card_le_prod (Finset.univ : Finset (Fin D0)) (fun k => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ)) (t ^ d)
      (pow_nonneg ht0' _) fun k _ => hall k
    rw [hcard, ← hu, ← pow_mul] at h2
    exact absurd h1 (not_lt.2 h2)
  · intro k hk
    obtain ⟨τ', jτ', ht, hT, hS, hk'⟩ := hroot k
    exact ⟨τ', jτ', ht, hT, hS, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.lt_iff_lt_of_max_eq (hmax k τ' hk') hrm).1 hk⟩
  · intro τ' jτ' ht hT hS hlt
    obtain ⟨k, hk⟩ := hcov τ' jτ' ht hT hS
    exact ⟨k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.lt_iff_lt_of_max_eq (hmax k τ' hk) hrm).2 hlt⟩
end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOfUntiltRootsSupplement
