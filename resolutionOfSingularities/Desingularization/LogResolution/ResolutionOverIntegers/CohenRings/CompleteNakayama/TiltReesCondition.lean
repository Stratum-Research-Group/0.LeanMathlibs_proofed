import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.SplitPolynomialSeminormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
  {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.tiltReesCondition_and_symm_of_corresponds (V : PerfectCompleteValuation p O) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (hAC : MonicPolynomialsHaveRoots V)
    (hTiltReesPrimesEq : TiltReesPrimesEqOfMaxNormConstOnPolydisc V Λ kb hB) {K Kb : Type u} [Field K]
    [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (Tb : Finset Kb) (hChb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb)
    (hTbR : ∀ f ∈ Tb, f ∈ D.Rb)
    (hTbne : ∃ f ∈ Tb, f ≠ 0) (r₀ : ℕ) (γ : Fin D.n → ℕ) (I : Finset (Fin D.n)) (hr₀ : 2 * I.card + 1 ≤ r₀)
    (hα : ∀ i, D.C.α i = r₀ * γ i)
    (hPolyT : ∀ (τP τQ : TiltPoint V kb Kb) (τ τ' : D.S →+* O), D.IsChartForm V τP τ → D.IsChartForm V τQ τ' →
      InOpenPolydiscTilt (V := V) D.C τ τ' (fun i => if i ∈ I then (V.v (τ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
      tiltMaxNorm τQ Tb = tiltMaxNorm τP Tb)
    (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O) (hP : D.IsChartLift V P j) (τP : TiltPoint V kb Kb)
    (σ : D.S →+* O)
    (hτP : D.IsChartForm V τP σ) (hcσ : Corresponds V D.C j σ) (τ'P : TiltPoint V kb Kb) (τ' : D.S →+* O)
    (hτ'P : D.IsChartForm V τ'P τ') (hcτ' : Corresponds V D.C j τ') :
    TiltReesCondition D.Rb Tb τP τ'P ∧ TiltReesCondition D.Rb Tb τ'P τP := by
  obtain ⟨-, ⟨τ₀, hL⟩, hD, -, -⟩ := hP
  obtain ⟨hiff, hmx⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.correspondenceDistanceOfUniformNear V D.n D.S hAC D.C j j τ₀ τ₀ σ τ' hL hL hD hD hcσ hcτ'
  have hsc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.isNear_self V D.C j
  have hdv := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.chartDistance_self V D.C j
  obtain ⟨hTiltUniformlyNear, -⟩ := hiff.1 ⟨hsc, by rw [hdv]; exact one_pos⟩
  have hm := hmx hsc (by rw [hdv]; exact one_pos)
  rw [hdv, max_eq_right (show (0 : ℝ≥0) ≤ V.v (boundaryMonomialAt D.C σ) from bot_le)] at hm
  have hdB : tiltDist V D.C σ τ' ≤ V.v (boundaryMonomialAt D.C σ) := by rw [hm]; exact le_max_left _ _
  obtain ⟨hpoly, hρ⟩ := inOpenPolydiscTilt_of_tiltDist_le V D.C σ τ' hcσ.1 r₀ γ I hr₀ hα hTiltUniformlyNear hdB
  exact hTiltReesPrimesEq hAC K Kb D Tb _ τP σ hChb hTbR hTbne hτP hρ
    (fun τQ τ'' h1 h2 => hPolyT τP τQ σ τ'' hτP h1 h2) τ'P τ' hτ'P hpoly
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.tiltReesConditionOfUntilt_of_normBound (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (hVU : UntiltIntegralClosureOfNormBound V Λ kb hB) (hTiltReesPrimesEq : TiltReesPrimesEqOfMaxNormConstOnPolydisc V Λ kb hB) :
    TiltReesConditionOfUntilt V Λ kb hB := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb hH P₁ P₂ τ₁ τ₂ hC₁ hC₂ hReesCondition
  obtain ⟨hChR, -, hChb, -, hred, hRC, -, -, hMP⟩ := hH
  obtain ⟨hTR, hTbR, -, hTbne, ⟨Mu, cu, hcu, hcuR⟩, ⟨Mb, cb, hcb, hcbR⟩, H1, r₀, γ, I, hr₀, hα, -, -, hPolyT⟩ :=
    hMP
  intro d c hc hci hlt
  obtain ⟨cS, hcS⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨c, hc⟩)
  obtain ⟨D0, a, hD0, hdown⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.existsSplitPolynomialApproximatingTilts_of_monicPolynomialsHaveRoots V hAC D.n D.S hAC D.C cS (Mb * d + 1)
  obtain ⟨x, y, hxy⟩ := (D.modπ ((Mb * d + 1) * D0)).1 (a ⟨D0 - 1, by omega⟩)
  have AP : ∀ (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O), D.IsChartLift V P j →
      ∃ lam : Fin D0 → WittVector p O,
      P.seminorm (x : K) ≤ untiltMaxNorm P T ^ (d * D0) ∧
      ((∃ k, (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) < untiltMaxNorm P T ^ d) → P.seminorm (x : K) < untiltMaxNorm P T ^ (d * D0)) ∧
      (P.seminorm (x : K) < untiltMaxNorm P T ^ (d * D0) → ∃ k, (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) < untiltMaxNorm P T ^ d) ∧
      (∀ k, (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) < untiltMaxNorm P T ^ d →
        ∃ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O),
        IsTiltPoint V D.C τ' ∧ IsTeichmullerLift D.C τ' jτ' ∧ DefinesSamePoint j jτ' (D.C.definingEquation p) ∧ (V.v (τ' cS) : ℝ) < untiltMaxNorm P T ^ d) ∧
      (∀ (τ' : D.S →+* O) (jτ' : D.S →+* WittVector p O), IsTiltPoint V D.C τ' → IsTeichmullerLift D.C τ' jτ' →
        DefinesSamePoint j jτ' (D.C.definingEquation p) →
        (V.v (τ' cS) : ℝ) < untiltMaxNorm P T ^ d → ∃ k, (untiltNorm V (j (D.C.definingEquation p)) (lam k) : ℝ) < untiltMaxNorm P T ^ d) := by
    intro P j hP
    obtain ⟨τ₀, hL⟩ := hP.2.1
    obtain ⟨lam, hpoly, hroot, hcov⟩ := hdown j τ₀ hL hP.2.2.1
    exact ⟨lam, seminorm_bounds_of_isChartLift_of_split_polynomial V hAC D T Tb hTbR Mb cb hcb hcbR H1 d c hc hci cS hcS (Mb * d + 1) rfl
      D0 hD0 a x y hxy P j hP τ₀ hL lam hpoly hroot hcov⟩
  have PB := fun P j hP τ₀ hL τ' jτ' ht hT hS => exists_tiltPoint_of_definesSamePoint V hAC D T Tb hTbR Mb cb hcb hcbR H1 d c
    hc hci cS hcS P j hP τ₀ hL τ' jτ' ht hT hS
  have hxi : (x : K) ∈ idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ (d * D0) : Submodule D.R K) : Set K) :=
    hVU hAC hF1 K Kb red D T (d * D0) x hChR hred hRC hTR ⟨Mu, cu, hcu, hcuR⟩ x.2
      (fun P j hP => (AP P j hP).choose_spec.1)
  obtain ⟨j₁, σ₁, hP₁, hτ₁, hcσ₁⟩ := hC₁
  obtain ⟨τ₀₁, hL₁⟩ := hP₁.2.1
  have hD₁ : IsDistinguished V (j₁ (D.C.definingEquation p)) := hP₁.2.2.1
  have hsh := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC (j₁ (D.C.definingEquation p)) hD₁
  choose σ hσ using fun i => hsh (j₁ (D.C.coord i))
  obtain ⟨τ', -, hcτ', hteich⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.everyPointCorrespondsToTilt V D.n D.S hAC D.C j₁ τ₀₁ σ hL₁ hD₁ hσ
  obtain ⟨jτ', hjτ', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift (p := p) (O := O) D.n D.S D.C τ'
  have hS' : DefinesSamePoint j₁ jτ' (D.C.definingEquation p) := hteich jτ' hjτ'
  obtain ⟨τ'P, hτ'P, -, hv', hH', -, -, -⟩ := PB P₁ j₁ hP₁ τ₀₁ hL₁ τ' jτ' hcτ'.1 hjτ' hS'
  have hpp₁ := (tiltReesCondition_and_symm_of_corresponds V hB hAC hTiltReesPrimesEq D Tb hChb hTbR hTbne r₀ γ I hr₀ hα hPolyT P₁ j₁ hP₁ τ₁ σ₁ hτ₁ hcσ₁
    τ'P τ' hτ'P hcτ').1
  have hlt' := hpp₁ d c hc hci hlt
  rw [hv', hH'] at hlt'
  obtain ⟨lam₁, -, hB₁, -, -, hE₁⟩ := AP P₁ j₁ hP₁
  have hx₁ := hB₁ (hE₁ τ' jτ' hcτ'.1 hjτ' hS' hlt')
  have hx₂ := hReesCondition (d * D0) (x : K) x.2 hxi hx₁
  obtain ⟨j₂, σ₂, hP₂, hτ₂, hcσ₂⟩ := hC₂
  obtain ⟨τ₀₂, hL₂⟩ := hP₂.2.1
  obtain ⟨lam₂, -, -, hC₂', hD₂', -⟩ := AP P₂ j₂ hP₂
  obtain ⟨k, hk⟩ := hC₂' hx₂
  obtain ⟨τ'', jτ'', ht'', hT'', hS'', hlt''⟩ := hD₂' k hk
  obtain ⟨τ''P, hτ''P, -, hv'', hH'', -, -, hcτ''⟩ := PB P₂ j₂ hP₂ τ₀₂ hL₂ τ'' jτ'' ht'' hT'' hS''
  have hpp₂ := (tiltReesCondition_and_symm_of_corresponds V hB hAC hTiltReesPrimesEq D Tb hChb hTbR hTbne r₀ γ I hr₀ hα hPolyT P₂ j₂ hP₂ τ₂ σ₂ hτ₂ hcσ₂
    τ''P τ'' hτ''P hcτ'').2
  apply hpp₂ d c hc hci
  rw [hv'', hH'']
  exact hlt''
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltReesConditionOfUntilt_of_normBound (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (hVU : UntiltIntegralClosureOfNormBound V Λ kb hB) (hTiltReesPrimesEq : TiltReesPrimesEqOfMaxNormConstOnPolydisc V Λ kb hB) :
    TiltReesConditionOfUntilt V Λ kb hB :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.tiltReesConditionOfUntilt_of_normBound V Λ kb hB hVU hTiltReesPrimesEq
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
