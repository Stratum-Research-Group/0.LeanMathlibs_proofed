import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceTheorems
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PairedPolydiscPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityOverIntLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormTiltBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOfUntiltRoots
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.TiltPointOfUntiltRootsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair
section
open NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ kb : Type u} [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesConditionOfUntilt.polydisc_step (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hB5T : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPolydiscPointsArePaired V Λ kb) {K Kb : Type u} [Field K]
    [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (hChb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb) (hTbR : ∀ f ∈ Tb, f ∈ D.Rb)
    (hTbne : ∃ f ∈ Tb, f ≠ 0) (r₀ : ℕ) (γ : Fin D.n → ℕ) (I : Finset (Fin D.n)) (hr₀ : 2 * I.card + 1 ≤ r₀)
    (hα : ∀ i, D.C.α i = r₀ * γ i)
    (hPolyT : ∀ (τP τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ τ' : D.S →+* O), D.IsChartTiltOf V τP τ → D.IsChartTiltOf V τQ τ' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc (V := V) D.C τ τ' (fun i => if i ∈ I then (V.v (τ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τQ Tb = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O) (hP : D.IsChartLiftOf V P j) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (σ : D.S →+* O)
    (hτP : D.IsChartTiltOf V τP σ) (hcσ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C j σ) (τ'P : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ' : D.S →+* O)
    (hτ'P : D.IsChartTiltOf V τ'P τ') (hcτ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C j τ') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesCondition D.Rb Tb τP τ'P ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesCondition D.Rb Tb τ'P τP := by
  obtain ⟨-, -, ⟨τ₀, hL⟩, hD, -, -⟩ := hP
  obtain ⟨hiff, hmx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePreservesDist V D.n D.S hAC D.C j j τ₀ τ₀ σ τ' hL hL hD hD hcσ hcτ'
  have hsc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.hasSameCenter_self V j
  have hdv := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.chartDist_self V D.C j
  obtain ⟨hSC, -⟩ := hiff.1 ⟨hsc, by rw [hdv]; exact one_pos⟩
  have hm := hmx hsc (by rw [hdv]; exact one_pos)
  rw [hdv, max_eq_right (show (0 : ℝ≥0) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C σ) from bot_le)] at hm
  have hdB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V D.C σ τ' ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C σ) := by rw [hm]; exact le_max_left _ _
  obtain ⟨hpoly, hρ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.memTiltPolydisc_of_tiltChartDist_le V D.C σ τ' hcσ.1 r₀ γ I hr₀ hα hSC hdB
  exact hB5T hAC K Kb D Tb _ τP σ hChb hTbR hTbne hτP hρ
    (fun τQ τ'' h1 h2 => hPolyT τP τQ σ τ'' hτP h1 h2) τ'P τ' hτ'P hpoly
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesConditionOfUntilt.of_rigid_coefficients (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hLR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique V Λ) (hVU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound V Λ kb) (hB5T : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPolydiscPointsArePaired V Λ kb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesConditionOfUntilt V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb hH P₁ P₂ τ₁ τ₂ hC₁ hC₂ hPP
  obtain ⟨hChR, -, hChb, -, hred, hRC, -, -, hMP⟩ := hH
  obtain ⟨hTR, hTbR, -, hTbne, ⟨Mu, cu, hcu, hcuR⟩, ⟨Mb, cb, hcb, hcbR⟩, H1, r₀, γ, I, hr₀, hα, -, -, hPolyT⟩ :=
    hMP
  intro d c hc hci hlt
  obtain ⟨cS, hcS⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨c, hc⟩)
  obtain ⟨D0, a, hD0, hdown⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsPolynomialApproximatingTiltValues V hAC D.n D.S hAC D.C cS (Mb * d + 1)
  obtain ⟨x, y, hxy⟩ := (D.modπ ((Mb * d + 1) * D0)).1 (a ⟨D0 - 1, by omega⟩)
  have AP : ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O), D.IsChartLiftOf V P j → ∃ lam : Fin D0 → WittVector p O,
      P.seminorm (x : K) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ (d * D0) ∧
      ((∃ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d) → P.seminorm (x : K) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ (d * D0)) ∧
      (P.seminorm (x : K) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ (d * D0) → ∃ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d) ∧
      (∀ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d → ∃ (τ' : D.S →+* O)
        (jτ' : D.S →+* WittVector p O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ' jτ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (D.C.equation p) ∧ (V.v (τ' cS) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d) ∧
      (∀ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ' jτ' →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j jτ' (D.C.equation p) →
        (V.v (τ' cS) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d → ∃ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (lam k) : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d) := by
    intro P j hP
    obtain ⟨τ₀, hL⟩ := hP.2.2.1
    obtain ⟨lam, hpoly, hroot, hcov⟩ := hdown j τ₀ hL hP.2.2.2.1
    exact ⟨lam, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.untiltSeminorm_lt_iff_exists_root_lt V hAC hLR red hred D hRC T Tb hTbR Mb cb hcb hcbR H1 d c hc hci cS hcS (Mb * d + 1) rfl
      D0 hD0 a x y hxy P j hP τ₀ hL lam hpoly hroot hcov⟩
  have PB := fun P j hP τ₀ hL τ' jτ' ht hT hS => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.exists_tiltPoint_isChartTiltOf_of_isChartLiftOf V hAC hLR red hred D hRC T Tb hTbR Mb cb hcb hcbR H1 d c
    hc hci cS hcS P j hP τ₀ hL τ' jτ' ht hT hS
  have hxi : (x : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ (d * D0) : Submodule D.R K) : Set K) :=
    hVU hAC hF1 K Kb red D T (d * D0) x hChR hred hRC hTR ⟨Mu, cu, hcu, hcuR⟩ x.2
      (fun P j hP => (AP P j hP).choose_spec.1)
  obtain ⟨j₁, σ₁, hP₁, hτ₁, hcσ₁⟩ := hC₁
  obtain ⟨τ₀₁, hL₁⟩ := hP₁.2.2.1
  have hD₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₁ (D.C.equation p)) := hP₁.2.2.2.1
  have hsh := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC (j₁ (D.C.equation p)) hD₁
  choose σ hσ using fun i => hsh (j₁ (D.C.coord i))
  obtain ⟨τ', -, hcτ', hteich⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondenceExists V D.n D.S hAC D.C j₁ τ₀₁ σ hL₁ hD₁ hσ
  obtain ⟨jτ', hjτ', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) D.n D.S D.C τ'
  have hS' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DefinesSamePoint j₁ jτ' (D.C.equation p) := hteich jτ' hjτ'
  obtain ⟨τ'P, hτ'P, -, hv', hH', -, -, -⟩ := PB P₁ j₁ hP₁ τ₀₁ hL₁ τ' jτ' hcτ'.1 hjτ' hS'
  have hpp₁ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesConditionOfUntilt.polydisc_step V hAC hB5T D Tb hChb hTbR hTbne r₀ γ I hr₀ hα hPolyT P₁ j₁ hP₁ τ₁ σ₁ hτ₁ hcσ₁ τ'P τ'
    hτ'P hcτ').1
  have hlt' := hpp₁ d c hc hci hlt
  rw [hv', hH'] at hlt'
  obtain ⟨lam₁, -, hB₁, -, -, hE₁⟩ := AP P₁ j₁ hP₁
  have hx₁ := hB₁ (hE₁ τ' jτ' hcτ'.1 hjτ' hS' hlt')
  have hx₂ := hPP (d * D0) (x : K) x.2 hxi hx₁
  obtain ⟨j₂, σ₂, hP₂, hτ₂, hcσ₂⟩ := hC₂
  obtain ⟨τ₀₂, hL₂⟩ := hP₂.2.2.1
  obtain ⟨lam₂, -, -, hC₂', hD₂', -⟩ := AP P₂ j₂ hP₂
  obtain ⟨k, hk⟩ := hC₂' hx₂
  obtain ⟨τ'', jτ'', ht'', hT'', hS'', hlt''⟩ := hD₂' k hk
  obtain ⟨τ''P, hτ''P, -, hv'', hH'', -, -, hcτ''⟩ := PB P₂ j₂ hP₂ τ₀₂ hL₂ τ'' jτ'' ht'' hT'' hS''
  have hpp₂ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesConditionOfUntilt.polydisc_step V hAC hB5T D Tb hChb hTbR hTbne r₀ γ I hr₀ hα hPolyT P₂ j₂ hP₂ τ₂ σ₂ hτ₂ hcσ₂ τ''P τ''
    hτ''P hcτ'').2
  apply hpp₂ d c hc hci
  rw [hv'', hH'']
  exact hlt''
end

end

section
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_pair_of_untilt_pair_of_rigid (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hLR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique V Λ) (hVU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound V Λ kb) (hB5T : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPolydiscPointsArePaired V Λ kb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesConditionOfUntilt V Λ kb :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesConditionOfUntilt.of_rigid_coefficients V Λ kb hLR hVU hB5T

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_pair_of_untilt_pair_of_base_charts (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ)
    (hB5T : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPolydiscPointsArePaired V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesConditionOfUntilt V Λ kb :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_pair_of_untilt_pair_of_rigid V Λ kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.liftsModDistinguishedUnique_of_isLocalization V Λ M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untilt_uniformizer_seminorm_of_localization V Λ kb M hB hI hV) hB5T
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair
