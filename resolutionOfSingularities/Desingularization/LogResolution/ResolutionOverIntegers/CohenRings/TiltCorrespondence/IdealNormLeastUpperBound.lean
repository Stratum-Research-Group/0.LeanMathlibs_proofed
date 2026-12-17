import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LiftedPointCenteredExistence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DominatedChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GeneratorsOfEvalCoords
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (preimageSpace adjoinCoords mvPolynomialEvalCoords mvPolynomialEvalCoords_mem_adjoinCoords exists_chart_adjoinCoords_away_of_dominates exists_generators_mvPolynomialEvalCoords)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

theorem isLUB_idealNorm_valuation_coeff (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) {V : PerfectCompleteValuation p O}
    (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (hS : SharpSurjective V) (hTo : UntiltPointHasSeminorm Λ tt) {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj)
    (Fh : EquivariantBoundaryVariety Λ Kh jj') (O' : PointSpace Λ K) (hO : IsOpenSubspace O' F.X) (hLocallyProduct : IsZariskiLocallyProduct F.X Fh.X)
    (hGenericFibers : HasGenericFibers F.X Fh.X) (hπ : ∀ R' ∈ Fh.X, pullback Fh.X Fh.π R' = pullToExtension F.X (pullback F.X F.π) R')
    (J : IdealSheaf Λ Kh) (hJ : IsCoherentIdeal (preimageSpace Fh.X O') J)
    (P' : UntiltPoint V Λ K tt) [IsDomain (UntiltRing V P'.ξ)] (w : LocalSeminorm Λ K) (hPw : P'.LiesOver w) (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O')
    {R : Subalgebra Λ K} (hRc : w.IsCentredAt R) (hRO : R ∈ O')
    (hyp : ∀ (Ph Ph' : UntiltPoint V Λ Kh tt) (R' : Subalgebra Λ Kh) (w1 w' : LocalSeminorm Λ Kh), IsImageUntiltPoint P' Ph → IsImageUntiltPoint P' Ph' →
      R' ∈ Fh.X → HasSameGeometricCenter Ph Ph' R' → Ph.LiesOver w1 → Ph'.LiesOver w' → w1 ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O') →
      idealNorm Fh.X J w1 = idealNorm Fh.X J w')
    (A : Subalgebra Λ K) (hAX : spec A ⊆ F.X) (hRA : R ∈ spec A) {n : ℕ} (z : Fin n → Kh)
    (hz : AlgebraicIndependent K z) (mD : MvPolynomial (Fin n) A) (hD0 : mvPolynomialEvalCoords A z mD ≠ 0)
    (hch1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD))) (hsub1 : spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)) ⊆ preimageSpace Fh.X O')
    (S₁ : Set Kh) (g₁ : Kh → MvPolynomial (Fin n) A) (k₁ : Kh → ℕ) (hS₁fin : S₁.Finite) (hS₁ne : S₁.Nonempty)
    (hS₁B : S₁ ⊆ away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD))
    (hJS₁ : ∀ R' ∈ spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)), J R' = spanIn R' S₁)
    (hg₁ : ∀ s ∈ S₁, mvPolynomialEvalCoords A z (g₁ s) = mvPolynomialEvalCoords A z mD ^ k₁ s * s)
    (hRe : ∃ Re ∈ spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)), Dominates (comapBase Re) R)
    (d : IsDistinguished V P'.ξ) (RR : Subalgebra Λ Kh) (η' : RR →+* UntiltField V P'.ξ)
    (kk : ∀ x : RR, η' x = 0 ↔ ¬ IsUnitIn RR (x : Kh))
    (ka : ∀ i, untiltFieldNorm V P'.ξ (η' (algebraMap Λ RR (tt i))) < 1) (kb : ∀ c : Λ, untiltFieldNorm V P'.ξ (η' (algebraMap Λ RR c)) ≤ 1)
    (hq : IsImageUntiltPoint P' (⟨P'.ξ, d, RR, η', kk, ka, kb⟩ : UntiltPoint V Λ Kh tt)) (wh : LocalSeminorm Λ Kh)
    (hPhw : (⟨P'.ξ, d, RR, η', kk, ka, kb⟩ : UntiltPoint V Λ Kh tt).LiesOver wh) (hwh : wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O')) :
    (∀ s ∈ S₁, ∀ β, w.v (((g₁ s).coeff β : A) : K) ≤ idealNorm Fh.X J wh) ∧
      ∀ M : ℝ, (∀ s ∈ S₁, ∀ β, w.v (((g₁ s).coeff β : A) : K) ≤ M) → idealNorm Fh.X J wh ≤ M := by
  have hAR : A ≤ R := ((hB.spec_iff (A := A) (R := R)).mp hRA).2.1
  have hwX : w.R ∈ F.X := hw.1
  have hAwR : A ≤ w.R := hAR.trans hRc.1
  have hwA : w.R ∈ spec A := hVar.chart_mem F.var hAX hwX hAwR
  have hA : A ≤ P'.R := by rw [← hPw.1]; exact hAwR
  have hloc : ∀ x ∈ P'.R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn P'.R b ∧ x = a / b := by
    rw [← hPw.1]; exact ((hB.spec_iff (A := A) (R := w.R)).mp hwA).2.2
  have hwh' := hwh
  obtain ⟨-, -, R'', ⟨⟨hR''X, R₁, hR₁O, hd₁⟩, -⟩, hc''⟩ := hwh'
  have hR₁ : R₁ = R := eq_of_isCentredAt_of_dominates hPt F.var hq hPw hPhw (hO.1 hRO) (hO.1 hR₁O) hRc hc'' hd₁
  subst hR₁
  obtain ⟨A₂, n₂, z₂, hz₂, D₂₀, f₂, hA₂, hRA₂, hA₂X, hD₂₀L, hD₂₀0, -, hf₂A, hf₂u, -, hch2, hsub2, hR''2⟩ :=
    exists_chart_adjoinCoords_away_of_dominates hB hVar F Fh O' hO hLocallyProduct hR''X hR₁O hd₁
  have hf₂L : algebraMap K Kh f₂ ∈ adjoinCoords A₂ z₂ :=
    Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.mpr ⟨f₂, hf₂A, rfl⟩))
  have hD₂L : D₂₀ * algebraMap K Kh f₂ ∈ adjoinCoords A₂ z₂ := Subalgebra.mul_mem _ hD₂₀L hf₂L
  have hD₂0 : D₂₀ * algebraMap K Kh f₂ ≠ 0 :=
    mul_ne_zero hD₂₀0 (fun h => hf₂u.2.1 ((map_eq_zero_iff _ (algebraMap K Kh).injective).mp h))
  obtain ⟨S₂, g₂, k₂, hS₂fin, hS₂ne, hS₂B, hJS₂, hg₂⟩ := exists_generators_mvPolynomialEvalCoords hB hJ A₂ z₂ hD₂L hD₂0 hch2 hsub2
  have hAR₂ : A₂ ≤ R₁ := ((hB.spec_iff (A := A₂) (R := R₁)).mp hRA₂).2.1
  have hwA₂ : w.R ∈ spec A₂ := hVar.chart_mem F.var hA₂X hwX (hAR₂.trans hRc.1)
  have hA₂P : A₂ ≤ P'.R := by rw [← hPw.1]; exact hAR₂.trans hRc.1
  have hloc₂ : ∀ x ∈ P'.R, ∃ a ∈ A₂, ∃ b ∈ A₂, IsUnitIn P'.R b ∧ x = a / b := by
    rw [← hPw.1]; exact ((hB.spec_iff (A := A₂) (R := w.R)).mp hwA₂).2.2
  have hBX1 : spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)) ⊆ Fh.X := fun x hx => (hsub1 hx).1
  have hBX2 : spec (away (adjoinCoords A₂ z₂) (D₂₀ * algebraMap K Kh f₂)) ⊆ Fh.X := fun x hx => (hsub2 hx).1
  have hF2 := idealNorm_eq_sup_coeff_toFun hB hPt hC hN hTo Fh J (preimageSpace Fh.X O') P' w hPw A₂ hA₂P hloc₂
    (fun a ha => (hRc.2 a (hAR₂ ha)).1) z₂ hz₂ hD₂L hD₂0 hBX2 S₂ hS₂fin hS₂ne hS₂B hJS₂ g₂ k₂ hg₂ hyp
    d RR η' kk ka kb hq wh hPhw hwh hR''2 hc''
  obtain ⟨η, hηX, hdη, hmax⟩ := hGenericFibers R₁ (hO.1 hR₁O)
  have hη2 : η ∈ spec (away (adjoinCoords A₂ z₂) (D₂₀ * algebraMap K Kh f₂)) :=
    hVar.chart_mem Fh.var hBX2 hηX
      ((((hB.spec_iff (A := away (adjoinCoords A₂ z₂) (D₂₀ * algebraMap K Kh f₂)) (R := R'')).mp hR''2).2.1).trans
        (hmax R'' hR''X hd₁))
  obtain ⟨Re, hRe1, hdRe⟩ := hRe
  have hη1 : η ∈ spec (away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)) :=
    hVar.chart_mem Fh.var hBX1 hηX
      ((((hB.spec_iff (A := away (adjoinCoords A z) (mvPolynomialEvalCoords A z mD)) (R := Re)).mp hRe1).2.1).trans
        (hmax Re (hBX1 hRe1) hdRe))
  obtain ⟨t3, ht3⟩ := exists_liftedUntiltPoint_isCentredAt_mem_spec_inter hB hVar hId hPt hC hN hS F Fh O' hO.1 hπ P' w hPw hw hRc A hA hloc hAR
    z hz mD hD0 hch1 hsub1 hch2 hη1 hη2 hdη
  obtain ⟨wh3, hwh3⟩ := hTo Kh p O V hC (liftedUntiltPoint P' A hA z hz t3)
  obtain ⟨htube3, R3, hR31, hR32, hc3⟩ := ht3 wh3 hwh3
  have hq3 := isImageUntiltPoint_liftedUntiltPoint P' A hA z hz hloc t3
  have hF2' := idealNorm_eq_sup_coeff_toFun hB hPt hC hN hTo Fh J (preimageSpace Fh.X O') P' w hPw A₂ hA₂P hloc₂
    (fun a ha => (hRc.2 a (hAR₂ ha)).1) z₂ hz₂ hD₂L hD₂0 hBX2 S₂ hS₂fin hS₂ne hS₂B hJS₂ g₂ k₂ hg₂ hyp
    P'.dist (liftedPointSupport P' A hA z hz t3) (liftedPointHom P' A hA z hz t3) (localizationKerLift_eq_zero_iff V (adjoinCoords A z) P'.ξ (evalCoordsHom P' A hA z hz t3))
    (liftedUntiltPoint P' A hA z hz t3).adm (liftedUntiltPoint P' A hA z hz t3).bdd
    hq3 wh3 hwh3 htube3 hR32 hc3
  have hF1' := idealNorm_eq_sup_coeff_toFun hB hPt hC hN hTo Fh J (preimageSpace Fh.X O') P' w hPw A hA hloc
    (fun a ha => (hRc.2 a (hAR ha)).1) z hz (mvPolynomialEvalCoords_mem_adjoinCoords A z mD) hD0 hBX1 S₁ hS₁fin hS₁ne hS₁B hJS₁ g₁ k₁ hg₁ hyp
    P'.dist (liftedPointSupport P' A hA z hz t3) (liftedPointHom P' A hA z hz t3) (localizationKerLift_eq_zero_iff V (adjoinCoords A z) P'.ξ (evalCoordsHom P' A hA z hz t3))
    (liftedUntiltPoint P' A hA z hz t3).adm (liftedUntiltPoint P' A hA z hz t3).bdd
    hq3 wh3 hwh3 htube3 hR31 hc3
  have hE : idealNorm Fh.X J wh = idealNorm Fh.X J wh3 := le_antisymm (hF2.2 _ hF2'.1) (hF2'.2 _ hF2.1)
  rw [hE]
  exact hF1'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
