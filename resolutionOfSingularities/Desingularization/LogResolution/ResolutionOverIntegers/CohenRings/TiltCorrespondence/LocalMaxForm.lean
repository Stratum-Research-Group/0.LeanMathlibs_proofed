import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LiftedPointBoundaryTubeOfUnit
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayFiniteGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UnitCoefficientOfUnitEval
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CenteredCoordsOfUnitCoefficient
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryIdealNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LocalMaxForm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoordsUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DominatedChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GeneratorsOfEvalCoords
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (preimageSpace adjoinCoords isUnitIn_mul le_away eq_iSup_finset_of_le_of_forall_le algebraMap_mem_idealPow_of_mem_pow not_isUnitIn_of_mem_boundaryIdeal finite_pow_of_finite mvPolynomialEvalCoords mvPolynomialEvalCoords_mem_adjoinCoords exists_mvPolynomialEvalCoords_eq_of_mem mvPolynomialEvalCoords_C exists_chart_adjoinCoords_away_of_dominates exists_isUnitIn_coeff_of_isUnitIn_mvPolynomialEvalCoords exists_generators_mvPolynomialEvalCoords)
open Pointwise
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

set_option maxHeartbeats 1600000 in
theorem hasLocalMaxForm_of_idealNorm_eq (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) {V : PerfectCompleteValuation p O}
    (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (hS : SharpSurjective V) (hTo : UntiltPointHasSeminorm Λ tt) {κ : Type u} [Field κ] [CharP κ p]
    (hOf : SeminormPointLiftsToUntiltPoint Λ tt κ p) (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ) {jj jj' : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj')
    (O' : PointSpace Λ K) (J : IdealSheaf Λ Kh) (hFp : F.p = p) (hsc : BoundaryContainsParameters F tt) (hO : IsOpenSubspace O' F.X) (hLocallyProduct : IsZariskiLocallyProduct F.X Fh.X)
    (hGenericFibers : HasGenericFibers F.X Fh.X) (hπ : ∀ R' ∈ Fh.X, pullback Fh.X Fh.π R' = pullToExtension F.X (pullback F.X F.π) R')
    (hJ : IsCoherentIdeal (preimageSpace Fh.X O') J) (hJcos : IsCosupportedIn (preimageSpace Fh.X O') J (pullback Fh.X Fh.π))
    (hyp : ∀ (P : UntiltPoint V Λ K tt) (Ph Ph' : UntiltPoint V Λ Kh tt) (R' : Subalgebra Λ Kh) (w w' : LocalSeminorm Λ Kh), IsImageUntiltPoint P Ph →
      IsImageUntiltPoint P Ph' → R' ∈ Fh.X → HasSameGeometricCenter Ph Ph' R' → Ph.LiesOver w → Ph'.LiesOver w' →
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O') → idealNorm Fh.X J w = idealNorm Fh.X J w') :
    HasLocalMaxForm V tt F Fh O' J := by
  classical
  intro R₀ hR₀O hR₀z
  have hR₀X := hO.1 hR₀O
  obtain ⟨η₀, hη₀X, hdη₀, -⟩ := hGenericFibers R₀ hR₀X
  obtain ⟨Ach, n, z, hz, D₀, f, hAch, hR₀A, hAX, hD₀L, hD₀0, hD₀u, hfA, hfu, hfO, hch1, hsub1, hη₀1⟩ :=
    exists_chart_adjoinCoords_away_of_dominates hB hVar F Fh O' hO hLocallyProduct hη₀X hR₀O hdη₀
  obtain ⟨mD₀, hmD₀⟩ := exists_mvPolynomialEvalCoords_eq_of_mem Ach z hD₀L
  set mD := MvPolynomial.C (⟨f, hfA⟩ : Ach) * mD₀ with hmDdef
  have hpsiD : mvPolynomialEvalCoords Ach z mD = D₀ * algebraMap K Kh f := by rw [hmDdef, map_mul, hmD₀, mvPolynomialEvalCoords_C, mul_comm]
  rw [← hpsiD] at hch1 hsub1 hη₀1
  have hD0 : mvPolynomialEvalCoords Ach z mD ≠ 0 := by
    rw [hpsiD]
    exact mul_ne_zero hD₀0 (fun h => hfu.2.1 ((map_eq_zero_iff _ (algebraMap K Kh).injective).mp h))
  obtain ⟨hlocη₀, hBη₀, -⟩ := (hB.spec_iff (A := away (adjoinCoords Ach z) (mvPolynomialEvalCoords Ach z mD)) (R := η₀)).mp hη₀1
  have hAR₀ : Ach ≤ R₀ := ((hB.spec_iff (A := Ach) (R := R₀)).mp hR₀A).2.1
  obtain ⟨β, hβ⟩ := exists_isUnitIn_coeff_of_isUnitIn_mvPolynomialEvalCoords hB Ach z mD₀ hlocη₀ ((le_away _ _).trans hBη₀) (by rw [hmD₀]; exact hD₀u) hAR₀ hdη₀
  set c : K := ((mD₀.coeff β : Ach) : K) with hcdef
  have hcA : c ∈ Ach := (mD₀.coeff β).2
  have hfc : f * c ∈ Ach := Ach.mul_mem hfA hcA
  have hfc0 : f * c ≠ 0 := mul_ne_zero hfu.2.1 hβ.2.1
  obtain ⟨hchLF, hspecLF⟩ := hB.away_chart hAch hfc hfc0
  have hmDβ : ((mD.coeff β : Ach) : K) = c * f := by
    rw [hmDdef, MvPolynomial.coeff_C_mul, mul_comm]; rfl
  have hLF_sub : ∀ R ∈ spec (away Ach (f * c)), R ∈ spec Ach ∧ IsUnitIn R f ∧ IsUnitIn R c := by
    intro R hR
    rw [hspecLF] at hR
    obtain ⟨hRA, hu⟩ := hR
    have hAR : Ach ≤ R := ((hB.spec_iff (A := Ach) (R := R)).mp hRA).2.1
    refine ⟨hRA, ⟨hAR hfA, hfu.2.1, ?_⟩, ⟨hAR hcA, hβ.2.1, ?_⟩⟩
    · have : f⁻¹ = c * (f * c)⁻¹ := by field_simp [hβ.2.1]
      rw [this]; exact R.mul_mem (hAR hcA) hu.2.2
    · have : c⁻¹ = f * (f * c)⁻¹ := by field_simp [hfu.2.1]
      rw [this]; exact R.mul_mem (hAR hfA) hu.2.2
  have hR₀LF : R₀ ∈ spec (away Ach (f * c)) := by rw [hspecLF]; exact ⟨hR₀A, isUnitIn_mul hfu hβ⟩
  have hLFO : spec (away Ach (f * c)) ⊆ O' := fun R hR =>
    hfO (by rw [(hB.away_chart hAch hfA hfu.2.1).2]; exact ⟨(hLF_sub R hR).1, (hLF_sub R hR).2.1⟩)
  have hLFX : spec (away Ach (f * c)) ⊆ F.X := fun R hR => hO.1 (hLFO hR)
  obtain ⟨Sπ, hSπfin, hSπA, ⟨s0, hs0, -⟩, hSπ⟩ := F.idl _ hchLF hLFX
  have hopen : IsOpenSubspace (preimageSpace Fh.X O') Fh.X := by
    refine ⟨fun R' h => h.1, fun R' h => ?_⟩
    obtain ⟨hR'X, R₁, hR₁O, hd⟩ := h
    obtain ⟨A₂, n₂, z₂, hz₂, D₂₀, f₂, -, -, -, -, -, -, -, -, -, hch2, hsub2, hR'2⟩ :=
      exists_chart_adjoinCoords_away_of_dominates hB hVar F Fh O' hO hLocallyProduct hR'X hR₁O hd
    exact ⟨_, hch2, hR'2, hsub2⟩
  have hpreVar : IsNormalVariety (preimageSpace Fh.X O') := hVar.openVar Kh _ Fh.X Fh.var hopen ⟨η₀, hsub1 hη₀1⟩
  have hpreOO : IsOpenSubspace (preimageSpace Fh.X O') (preimageSpace Fh.X O') := ⟨subset_rfl, hopen.2⟩
  have hπIdl : IsCoherentIdeal (preimageSpace Fh.X O') (pullback Fh.X Fh.π) := by
    intro A' hA' hA'sub
    obtain ⟨S, hSfin, hSA, hne, hS⟩ := Fh.idl A' hA' (fun x hx => (hA'sub hx).1)
    exact ⟨S, hSfin, hSA, hne, fun R hR => by rw [hId.pull_self Fh.var Fh.idl (hA'sub hR).1]; exact hS R hR⟩
  obtain ⟨M, hM⟩ := hId.pow_le hpreVar hJ hπIdl hJcos
  have hMJ := hM M le_rfl
  obtain ⟨S₁, g₁, k₁, hS₁fin, hS₁ne, hS₁B, hJS₁, hg₁⟩ := exists_generators_mvPolynomialEvalCoords hB hJ Ach z (mvPolynomialEvalCoords_mem_adjoinCoords Ach z mD) hD0 hch1 hsub1
  set T₁ : Finset K := (Set.Finite.toFinset hS₁fin).biUnion
    (fun s => (g₁ s).support.image (fun γ => (((g₁ s).coeff γ : Ach) : K))) with hT₁
  have hSπM : (Sπ ^ M).Finite := finite_pow_of_finite hSπfin M
  set T' : Finset K := T₁ ∪ Set.Finite.toFinset hSπM with hT'
  have hSπMT : Sπ ^ M ⊆ (T' : Set K) := fun x hx =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hSπM).mpr hx))
  refine ⟨away Ach (f * c), hchLF, hR₀LF, hLFO, T', ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨s, -, hx'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hx'
      exact le_away _ _ ((g₁ s).coeff γ).2
    · exact pow_subset _ Sπ hSπA M ((Set.Finite.mem_toFinset hSπM).mp h)
  · intro R hR x hx
    have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hVar.pt F.var hR⟩
    rw [hId.pull_self F.var F.idl (hLFX hR)] at hx
    have hxR : x ∈ R := (hId.at_pt hXX F.idl (hLFX hR)).1 hx
    rw [hSπ R hR] at hx
    refine ⟨hxR, M, ?_⟩
    rw [spanIn_spanIn]
    have := Submodule.pow_mem_pow _ hx M
    rw [Submodule.span_pow] at this
    exact Submodule.span_mono hSπMT this
  · intro w hw
    have hw0 := hw
    obtain ⟨hwX, hwπ, R, ⟨hRLF, hRz⟩, hRc⟩ := hw0
    obtain ⟨hRA, hRf, hRcu⟩ := hLF_sub R hRLF
    have hRO := hLFO hRLF
    have hRX := hO.1 hRO
    have hw' : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O' := ⟨hwX, hwπ, R, ⟨hRO, hRz⟩, hRc⟩
    have hβR : IsUnitIn R ((mD.coeff β : Ach) : K) := by rw [hmDβ]; exact isUnitIn_mul hRcu hRf
    have hAR : Ach ≤ R := ((hB.spec_iff (A := Ach) (R := R)).mp hRA).2.1
    have hLFR : away Ach (f * c) ≤ R := ((hB.spec_iff (A := away Ach (f * c)) (R := R)).mp hRLF).2.1
    have hwA : w.R ∈ spec Ach := hVar.chart_mem F.var hAX hwX (hAR.trans hRc.1)
    have hSπpull : Sπ ⊆ pullback F.X F.π R := by
      rw [hId.pull_self F.var F.idl hRX, hSπ R hRLF]; exact Submodule.subset_span
    have hSπMne : (Sπ ^ M).Nonempty := ⟨s0 ^ M, Set.pow_mem_pow hs0⟩
    have hval : ∀ (P' : UntiltPoint V Λ K tt) (Ph : UntiltPoint V Λ Kh tt) (wh : LocalSeminorm Λ Kh), IsImageUntiltPoint P' Ph → P'.LiesOver w → Ph.LiesOver wh →
        wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh (preimageSpace Fh.X O') →
        (∀ x ∈ T', w.v x ≤ idealNorm Fh.X J wh) ∧ idealNorm Fh.X J wh = ⨆ x ∈ T', w.v x := by
      intro P' Ph wh hq hPw hPhw hwh
      haveI : IsDomain (UntiltRing V P'.ξ) := (hC P'.ξ P'.dist).2.1
      obtain ⟨ξ', d', RR, η', kk, ka, kb⟩ := Ph
      have hξ' : P'.ξ = ξ' := by obtain ⟨h, -⟩ := hq; exact h
      subst hξ'
      have hq' : IsImageUntiltPoint P' (⟨P'.ξ, d', RR, η', kk, ka, kb⟩ : UntiltPoint V Λ Kh tt) := hq
      have hloc : ∀ x ∈ P'.R, ∃ a ∈ Ach, ∃ b ∈ Ach, IsUnitIn P'.R b ∧ x = a / b := by
        rw [← hPw.1]; exact ((hB.spec_iff (A := Ach) (R := w.R)).mp hwA).2.2
      obtain ⟨hA'', te, hte⟩ := exists_liftedUntiltPoint_mem_boundaryTube_of_isUnitIn hB hVar hId hPt hC hN hS F Fh O' hO.1 hπ P' w hPw hw' hRc Ach hAX hRA
        z hz mD β hβR hsub1
      obtain ⟨whe, hwhe⟩ := hTo Kh p O V hC (liftedUntiltPoint P' Ach hA'' z hz te)
      obtain ⟨-, Re, hRe1, hce⟩ := hte whe hwhe
      have hRe : ∃ Re ∈ spec (away (adjoinCoords Ach z) (mvPolynomialEvalCoords Ach z mD)), Dominates (comapBase Re) R := by
        obtain ⟨-, R₁, hR₁O, hd₁⟩ := hsub1 hRe1
        have := eq_of_isCentredAt_of_dominates hPt F.var (isImageUntiltPoint_liftedUntiltPoint P' Ach hA'' z hz hloc te) hPw hwhe hRX (hO.1 hR₁O) hRc hce hd₁
        exact ⟨Re, hRe1, this ▸ hd₁⟩
      have hF := isLUB_idealNorm_valuation_coeff hB hVar hId hPt hC hN hS hTo F Fh O' hO hLocallyProduct hGenericFibers hπ J hJ P' w hPw hw' hRc hRO
        (hyp P') Ach hAX hRA z hz mD hD0 hch1 hsub1 S₁ g₁ k₁ hS₁fin hS₁ne hS₁B hJS₁ hg₁ hRe d' RR η' kk ka kb hq' wh
        hPhw hwh
      have hπb : ∀ x ∈ Sπ ^ M, w.v x ≤ idealNorm Fh.X J wh := by
        intro x hx
        obtain ⟨-, -, R'', ⟨⟨hR''X, R₁, hR₁O, hd₁⟩, -⟩, hc''⟩ := hwh
        have hR₁ := eq_of_isCentredAt_of_dominates hPt F.var hq' hPw hPhw hRX (hO.1 hR₁O) hRc hc'' hd₁
        rw [hR₁] at hd₁
        have hmem' := algebraMap_mem_idealPow_of_mem_pow F Fh hπ hRX hR''X hd₁ Sπ hSπpull M x hx
        have hR''pre : R'' ∈ preimageSpace Fh.X O' := ⟨hR''X, R, hRO, hd₁⟩
        have hJm := hMJ R'' hR''pre hmem'
        obtain ⟨hJR, -, T, hTfin, ⟨t0, ht0, -⟩, hJT⟩ := hId.at_pt hpreOO hJ hR''pre
        have hTR : T ⊆ R'' := fun y hy => hJR (by rw [hJT]; exact Submodule.subset_span hy)
        have hn := (hPt.norm Fh.var hR''X hc'' hTfin ⟨t0, ht0⟩ hTR hJT).2 _ hJm
        rw [hPhw.2, seminorm_algebraMap_of_isImageUntiltPoint hq', ← hPw.2] at hn
        exact hn
      have h1 : ∀ x ∈ T', w.v x ≤ idealNorm Fh.X J wh := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · obtain ⟨s, hs, hx'⟩ := Finset.mem_biUnion.mp h
          obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hx'
          exact hF.1 s ((Set.Finite.mem_toFinset hS₁fin).mp hs) γ
        · exact hπb x ((Set.Finite.mem_toFinset hSπM).mp h)
      refine ⟨h1, eq_iSup_finset_of_le_of_forall_le T' w.v w.nonneg h1 (fun M' hM' => hF.2 M' (fun s hs γ => ?_))⟩
      by_cases hγ : γ ∈ (g₁ s).support
      · exact hM' _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨s, (Set.Finite.mem_toFinset hS₁fin).mpr hs, Finset.mem_image.mpr ⟨γ, hγ, rfl⟩⟩))
      · rw [MvPolynomial.notMem_support_iff.mp hγ, show ((0 : Ach) : K) = 0 from rfl, toFun_zero]
        obtain ⟨x0, hx0⟩ := hSπMne
        exact (w.nonneg _).trans (hM' x0 (hSπMT hx0))
    have hwp : w.v (p : K) < 1 := by
      have hpπ : (p : K) ∈ F.π R := by rw [← hFp]; exact F.pπ R hRX
      exact (hRc.2 _ (natCast_mem R p)).2.mpr (not_isUnitIn_of_mem_boundaryIdeal hVar hId F hRX hRz hpπ)
    have hwt : ∀ i, w.v (algebraMap Λ K (tt i)) < 1 := fun i =>
      (hRc.2 _ (R.algebraMap_mem (tt i))).2.mpr (not_isUnitIn_of_mem_boundaryIdeal hVar hId F hRX hRz (hsc R hRX i))
    obtain ⟨P, hPw⟩ := hOf K O V hAC hF1 jj F hFp w ⟨hwX, hwπ, R, hRX, hRc⟩ hwp hwt
    haveI : IsDomain (UntiltRing V P.ξ) := (hC P.ξ P.dist).2.1
    obtain ⟨hA'', te, hte⟩ := exists_liftedUntiltPoint_mem_boundaryTube_of_isUnitIn hB hVar hId hPt hC hN hS F Fh O' hO.1 hπ P w hPw hw' hRc Ach hAX hRA
      z hz mD β hβR hsub1
    obtain ⟨whe, hwhe⟩ := hTo Kh p O V hC (liftedUntiltPoint P Ach hA'' z hz te)
    have htube_e := (hte whe hwhe).1
    have hloc : ∀ x ∈ P.R, ∃ a ∈ Ach, ∃ b ∈ Ach, IsUnitIn P.R b ∧ x = a / b := by
      rw [← hPw.1]; exact ((hB.spec_iff (A := Ach) (R := w.R)).mp hwA).2.2
    have hqe := isImageUntiltPoint_liftedUntiltPoint P Ach hA'' z hz hloc te
    obtain ⟨hb, he⟩ := hval P _ whe hqe hPw hwhe htube_e
    refine ⟨?_, ?_⟩
    · rw [← he]
      have hwLF : w.R ∈ spec (away Ach (f * c)) := hVar.chart_mem F.var hLFX hwX (hLFR.trans hRc.1)
      have h1π : (1 : K) ∈ spanIn w.R Sπ := by rw [← hSπ w.R hwLF]; exact hwπ
      obtain ⟨u, huS, huU⟩ : ∃ u ∈ Sπ, IsUnitIn w.R u := by
        by_contra hno
        push Not at hno
        have hsub : Sπ ⊆ nonUnitsIn w.R := fun u hu => ⟨hRc.1 (hLFR (hSπA hu)), hno u hu⟩
        have h1n : (1 : K) ∈ spanIn w.R (nonUnitsIn w.R) := Submodule.span_mono hsub h1π
        rw [hB.nonU_add (hPt.loc w)] at h1n
        exact h1n.2 ⟨w.R.one_mem, one_ne_zero, by rw [inv_one]; exact w.R.one_mem⟩
      have huR : u ∈ w.R := huU.1
      have hvu : 0 < w.v u := lt_of_le_of_ne (w.nonneg _) (fun h => ((w.supp u huR).mp h.symm) huU)
      have hmemT : u ^ M ∈ T' :=
        Finset.mem_union_right _ ((Set.Finite.mem_toFinset hSπM).mpr (Set.pow_mem_pow huS))
      calc 0 < w.v u ^ M := pow_pos hvu M
        _ = w.v (u ^ M) := (toFun_pow w huR M).symm
        _ ≤ idealNorm Fh.X J whe := hb _ hmemT
    · ext t
      constructor
      · rintro ⟨P', Ph, wh, hq, hPw', hPhw, hwh, rfl⟩
        exact (hval P' Ph wh hq hPw' hPhw hwh).2
      · intro ht
        rw [Set.mem_singleton_iff] at ht
        exact ⟨P, _, whe, hqe, hPw, hwhe, htube_e, by rw [ht, he]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
