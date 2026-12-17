import Foliation.AllRanks.Local.LieAlgebroid.NotTangentCase
import Foliation.AllRanks.Local.LieAlgebroid.UniformUnitChartOfTangentStatement
import Foliation.AllRanks.Local.LieAlgebroid.NonContinuousCaseHalves
import Foliation.CodimOne.CurvesInputs.EvaluationOfLogDerivation
import Foliation.Curves.Local.Derivations.DerivationKernelSubfield
import Foliation.AllRanks.Local.TowerCharts.TowerChartLamTransfer

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting RuleLists TowerCharts Foliation.Statement RationalCharts
open GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E} {D : UniformizationData k Ω E}

def restrictExponentsToBoundary (hC : SameTowerData S D) (hS : S.IsStandardRings) (b : Fin S.dim → ℤ) : Fin D.numBoundary → ℤ :=
  fun i => b ⟨i, lt_of_lt_of_le (by rw [← hC.r'_eq]; exact i.2) hS.numRoots_le⟩

def extendExponentsByZero (D : UniformizationData k Ω E) (S : StrictHenselianSetting k Ω E) (al : Fin D.numBoundary → ℤ) : Fin S.dim → ℤ :=
  fun i => if h : (i : ℕ) < D.numBoundary then al ⟨i, h⟩ else 0

theorem monom_eq_laurentMonomial_restrictExponentsToBoundary (hC : SameTowerData S D) (hS : S.IsStandardRings) (b : Fin S.dim → ℤ) :
    boundaryMonomial S b = Slicing.laurentMonomial D.n (restrictExponentsToBoundary hC hS b) := by
  classical
  have hre : S.numRoots ≤ S.dim := hS.numRoots_le
  let F : ℕ → E := fun i => if h : i < S.dim then (if i < S.numRoots then S.regularParams ⟨i, h⟩ ^ b ⟨i, h⟩ else 1) else 1
  have hL : boundaryMonomial S b = ∏ i ∈ Finset.range S.dim, F i := by
    unfold boundaryMonomial
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [F, dif_pos i.2]
  have hR : Slicing.laurentMonomial D.n (restrictExponentsToBoundary hC hS b) = ∏ i ∈ Finset.range S.numRoots, F i := by
    unfold Slicing.laurentMonomial
    rw [← hC.r'_eq, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < S.dim := lt_of_lt_of_le (by rw [← hC.r'_eq]; exact i.2) hre
    simp only [F, dif_pos hi, if_pos (show (i : ℕ) < S.numRoots by rw [← hC.r'_eq]; exact i.2)]
    rw [hC.n_eq i ⟨i, hi⟩ rfl]; rfl
  rw [hL, hR, ← Finset.prod_range_mul_prod_Ico F hre]
  have h1 : ∏ i ∈ Finset.Ico S.numRoots S.dim, F i = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have := (Finset.mem_Ico.1 hi).1
    simp only [F]; split_ifs with h h' <;> first | rfl | omega
  rw [h1, mul_one]

theorem isHomog_iff_isHomogeneousOfDegree_restrictExponentsToBoundary (hC : SameTowerData S D) (hS : S.IsStandardRings) (b : Fin S.dim → ℤ) (h : E) :
    IsHomogeneousOfDegree S b h ↔ Slicing.IsHomogeneousOfDegree D (restrictExponentsToBoundary hC hS b) h := by
  unfold IsHomogeneousOfDegree Slicing.IsHomogeneousOfDegree
  rw [monom_eq_laurentMonomial_restrictExponentsToBoundary hC hS, hC.K_eq]

theorem restrictExponentsToBoundary_extendExponentsByZero_add (hC : SameTowerData S D) (hS : S.IsStandardRings) (al : Fin D.numBoundary → ℤ) (b : Fin S.dim → ℤ) :
    restrictExponentsToBoundary hC hS (extendExponentsByZero D S al + b) = al + restrictExponentsToBoundary hC hS b := by
  funext i
  simp only [restrictExponentsToBoundary, extendExponentsByZero, Pi.add_apply, dif_pos i.2]

theorem isHomogeneousDerivation_setting_extendExponentsByZero (hC : SameTowerData S D) (hS : S.IsStandardRings) {al : Fin D.numBoundary → ℤ} {X : Derivation k E E}
    (hX : Slicing.IsHomogeneousDerivation D al X) : IsHomogeneousDerivation S (extendExponentsByZero D S al) X := by
  intro b h hh
  rw [isHomog_iff_isHomogeneousOfDegree_restrictExponentsToBoundary hC hS] at hh ⊢
  rw [restrictExponentsToBoundary_extendExponentsByZero_add]
  rw [add_comm]
  exact hX _ _ hh

theorem compat_of_sameBaseData (hS : S.IsStandardRings) (hC : SameTowerData S D) {S' : StrictHenselianSetting k Ω E} (hSD : SameBaseData S S') :
    SameTowerData S' D := by
  obtain ⟨-, hK, hA, hpT, -, hOs, -, hev, he, hr', hm, hn⟩ := hSD
  refine ⟨hC.K_eq.trans hK.symm, hC.A_eq.trans hA.symm, fun z => ?_, hC.r'_eq.trans hr'.symm,
    hC.m_eq.trans hm.symm, fun i l hil => ?_, fun a => ?_⟩
  · rw [hC.pT_iff z]
    constructor
    · rintro ⟨a, rfl, ha⟩
      have : (a : E) ∈ ((↑) '' (S'.centrePrime : Set S'.affineRing) : Set E) := by rw [hpT]; exact ⟨a, ha, rfl⟩
      obtain ⟨a', ha', he'⟩ := this
      exact ⟨a', he', ha'⟩
    · rintro ⟨a, rfl, ha⟩
      have : (a : E) ∈ ((↑) '' (S.centrePrime : Set S.affineRing) : Set E) := by rw [← hpT]; exact ⟨a, ha, rfl⟩
      obtain ⟨a', ha', he'⟩ := this
      exact ⟨a', he', ha'⟩
  · have hl : (l : ℕ) < S.dim := by rw [← he]; exact l.2
    rw [hn ⟨l, hl⟩ l rfl (by have h1 := i.2; have h2 := hC.r'_eq; simp only; omega)]
    exact hC.n_eq i ⟨l, hl⟩ hil
  · have haO : (a : E) ∈ S.kummerNormalization := by
      have hA' : (a : E) ∈ S.affineRing := by rw [← hC.A_eq]; exact a.2
      exact o_le_oSharp_of_isStdRg hS (A_le_O_of_isStandardRings hS hA')
    rw [hC.ρ_eq a, hev _ haO]

theorem exists_isResidueDerivation_of_frameVector_mem_boundedFrameVectors {n ρ : ℕ} (hV : D.IsValid n ρ) (hSG : IsGradedStandard S) (hC : SameTowerData S D) (X : Derivation k E E)
    (hX : IsLogDerivation S X) (hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0) (hL : frameVector S X ∈ boundedFrameVectors S) :
    ∃ δ, IsResidueDerivation D X δ := by
  have hS := hSG.toIsStandardRings
  haveI : CharZero k := hS.charZero
  have hVB := hV.1.toIsValidWithoutGoodOrDensity
  obtain ⟨-, θ, hθ, hθc⟩ := hL
  have hTan : ∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0 := fun h hh h0 =>
    ((isInMaximalIdeal_osharp_iff_residueEval_eq_zero hS).1
      (maps_isInMaximalIdeal_of_derivParam_tail_eq_zero hS X hX hT h ((isInMaximalIdeal_osharp_iff_residueEval_eq_zero hS).2 ⟨hh, h0⟩))).2
  have hev := (gradedFrameDerivationsExist S hSG).2.2.2 X hX hTan
  have hcK : ∀ q, S.residueCoord q ∈ algClosureInCompletion S.residueField := fun q => ExpansionFormula.residueCoord_mem_algebraicClosure hS q
  let D1 : Derivation k (algClosureInCompletion S.residueField) Ω := θ.compAlgebraMap (algClosureInCompletion S.residueField)
  let D2 : Derivation k (algClosureInCompletion S.residueField) Ω := (Algebra.linearMap (algClosureInCompletion S.residueField) Ω).compDer (Statement.residueDerivation S X)
  have hcoord : ∀ q, (D1 - D2) ⟨S.residueCoord q, hcK q⟩ = 0 := by
    intro q
    rw [Derivation.sub_apply, sub_eq_zero]
    show θ (S.residueCoord q) = ((Statement.residueDerivation S X ⟨S.residueCoord q, hcK q⟩ : algClosureInCompletion S.residueField) : Ω)
    have h2 := CodimOne.CurvesInputs.derivationToFun_residueDerivation_residueCoord hS hX.1 (fun p => CodimOne.CurvesInputs.coordDerivation_isCoordDerivation hS p) q
    unfold derivationToFun at h2
    rw [dif_pos (hcK q)] at h2
    rw [hθc q, h2]; rfl
  have hE : IntermediateField.adjoin k (Set.range S.residueCoord) ≤ Curves.Local.Derivations.derivationKernelField (D1 - D2) :=
    adjoin_le_derivationKernelField _ (by rintro _ ⟨q, rfl⟩; exact mem_derivationKernelField_of_apply_eq_zero (hcoord q))
  have hadj : IntermediateField.adjoin k (Set.range S.residueCoord) ≤ relAlgClosure S.residueField :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨q, rfl⟩; exact hcK q)
  have hK := relAlgClosure_le_derivationKernelField (D1 - D2) hE (relAlgClosure_le_relAlgClosure_of_le_relAlgClosure hadj)
  have key : ∀ w (hw : w ∈ algClosureInCompletion S.residueField), θ w = derivationToFun (Statement.residueDerivation S X) w := by
    intro w hw
    have h0 : (D1 - D2) ⟨w, hw⟩ = 0 := apply_eq_zero_of_mem_derivationKernelField (hK (ka_le_relAlgClosure_adjoin_residueCoord_of_isStdRg hS hw))
    rw [Derivation.sub_apply, sub_eq_zero] at h0
    unfold derivationToFun; rw [dif_pos hw]; exact h0
  refine ⟨θ, hθ, fun z hz w w' hw hw' => ?_⟩
  have hzS : z ∈ S.kummerNormalization := (TerminalCase.mem_boundaryNormalization_iff_of_compat hVB hS hC z).1 hz
  rw [← TerminalCase.ev_eq_of_isResidue hVB hS hC hw, ← TerminalCase.ev_eq_of_isResidue hVB hS hC hw', hev z hzS,
    key _ (hS.residueEval_mem _ (hS.kummerNormalization_le hzS))]

theorem mem_Ka_of_mem_conjugates (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (j : ℕ) {a b : Ω} (hb : b ∈ conjugates (S.lowerTowerField j) a) :
    b ∈ algClosureInCompletion S.residueField := by
  letI : Algebra (S.lowerTowerField j) Ω := (S.lowerTowerField j).toAlgebra
  letI : Module.IsTorsionFree (S.lowerTowerField j) Ω := DivisionSemiring.to_moduleIsTorsionFree
  have hint : IsIntegral (S.lowerTowerField j) b := by
    by_cases h0 : minpoly (S.lowerTowerField j) a = 0
    · simp [conjugates, h0] at hb
    · have hm : (minpoly (S.lowerTowerField j) a).Monic := by
        by_contra hn
        exact h0 (minpoly.eq_zero (fun hi => hn (minpoly.monic hi)))
      refine ⟨minpoly (S.lowerTowerField j) a, hm, ?_⟩
      have := (Polynomial.mem_rootSet.1 hb).2
      rwa [Polynomial.aeval_def] at this
  rw [mem_relAlgClosure_iff]
  exact isIntegral_of_intermediateField_le (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.lowerTowerField_le_residueField_of_isStandardRings hS h1 j) hint

theorem self_mem_conjugates {F : IntermediateField k Ω} {a : Ω} (ha : IsAlgebraic F a) : a ∈ conjugates F a := by
  letI : Algebra F Ω := F.toAlgebra
  letI : Module.IsTorsionFree F Ω := DivisionSemiring.to_moduleIsTorsionFree
  have hi : IsIntegral F a := ha.isIntegral
  exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero hi, minpoly.aeval F a⟩

theorem isSlicingWitness_of_towerCoordinate_unit {n ρ : ℕ} (hV : D.IsValid n ρ) (hSG : IsGradedStandard S) (hC : SameTowerData S D)
    (L : TowerChartList S) (hL : L.IsValid) (Cq : Ω → ℝ) (hCq : S.IsCentreBoundAdmissible Cq) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ)
    (hMΓ : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hR : MeetsTowerChartRules S L Cq c M)
    (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (mp : ℕ) (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ) (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ)
    (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
    (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
    (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p))))
    (heps : ∀ z, eps z = S.residueEval (z : E)) (hrat : (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsOfRationalType)
    (hroots : RootsAreUpConjugates S c je e P)
    (X : Derivation k E E) (al : Fin D.numBoundary → ℤ) (hXh : Slicing.IsHomogeneousDerivation D al X) (hXt : Slicing.IsFoliationLogDerivation D X)
    (γ : ℝ) (hγ : γ ∈ c.lattice) (hlam : MemMonomialMulLogDerivations (S.chartScaledHenselization c M) (S.chartBoundary c M) (S.liftedMonomial γ) X)
    (p : S.extendedTower.Index) (hslice : c.center p ≠ 0 → ∀ a' ∈ conjugates (S.lowerTowerField p.1.val) (c.center p), a' ≠ c.center p →
      addValReal (c.center p - a') ≤ c.radius p)
    (hu : IsUnitInSubalgebra (S.chartScaledHenselization c M) (S.liftedMonomial (-γ) * X (S.residueEvalInv (c.normalizedCoord p)))) :
    ∃ (C : RationalChart D) (cg : Fin C.r → ℤ) (p0 : Fin C.c), IsSlicingWitness D C X al cg p0 := by
  classical
  have hS := hSG.toIsStandardRings
  have h1 : CoefficientFieldLifts S := RuleLists.coefficientFieldLifts_of_toIsStandardRings hS
  obtain ⟨-, h7, -⟩ := monomialExpansionFacts_chartRingsRegularHenselisation_chartDerivationLatticeBasis_of_toIsStandardRings hS
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  have hc : c.IsTowerChart := hR.1
  have hγΓ : γ ∈ divisibleValueGroup S.residueField := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hγ
  have homR : ∀ i : Fin S.dim, S.scaledParam M i ∈ S.chartScaledHenselization c M := fun i => omega_mem_henselRing c M i
  let C := towerChartOfRationalType S D c M eps mp qx nexp rh je e P
  have hgam : ∀ i : Fin C.r, c.exponent i ∈ divisibleValueGroup S.residueField := fun i =>
    BaseChart.lat_le_divisibleValueGroup hc.isBaseChart (AddSubgroup.subset_closure ⟨i, rfl⟩)
  have hxp : ∀ j : Fin C.r, ((C.monomialParam j : C.R) : E) = S.liftedMonomial (c.exponent j) := fun j => by
    show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) = _
    unfold toSubalgebraOrZero; rw [dif_pos (CodimOne.CurvesInputs.chartMonomialCoord_mem_R h1 hS h7 hc M j)]; rfl

  have hxmon : ∀ b : Fin C.r → ℤ, C.laurentMonomial b = S.liftedMonomial (∑ i, b i • c.exponent i) := by
    intro b
    show ∏ j, ((C.monomialParam j : C.R) : E) ^ b j = _
    rw [setting_xpow_sum_eq_prod h1 hS _ _ (fun i => zsmul_mem (hgam i) _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hxp j, X_zsmul_of_coefficientFieldLifts_of_isStdRg h1 hS (hgam j)]

  have hlat : ∀ i : Fin C.r, C.valuationXPrime i = c.exponent i := by
    intro i
    show addValReal (eps (toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c i))) = _
    have hxp' : ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c i) : S.chartScaledHenselization c M) : E) = S.liftedMonomial (c.exponent i) := hxp i
    rw [heps, hxp', (X_mem_Osh_and_ev_X_eq_xpow hS h1 (hgam i)).2, hF.addValReal_valuePow _ (hgam i)]
  have hlatV : ∀ b : Fin C.r → ℤ, Slicing.monomialValue C b = ∑ i, b i • c.exponent i := by
    intro b
    unfold Slicing.monomialValue
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlat i, zsmul_eq_mul]
  obtain ⟨cg, hcg⟩ : ∃ cg : Fin C.r → ℤ, γ = ∑ i, cg i • c.exponent i :=
    (AddSubgroup.mem_closure_range_iff_of_fintype).1 hγ
  have hmon : C.laurentMonomial (-cg) = S.liftedMonomial (-γ) := by
    rw [hxmon, hcg, ← Finset.sum_neg_distrib]
    refine congrArg S.liftedMonomial (Finset.sum_congr rfl fun j _ => ?_)
    rw [Pi.neg_apply, neg_smul]
  have hXX : S.liftedMonomial (-γ) * S.liftedMonomial γ = 1 := by
    rw [X_neg_of_coefficientFieldLifts_of_isStdRg h1 hS hγΓ, inv_mul_cancel₀ (X_ne_zero_of_coefficientFieldLifts_of_isStdRg h1 hS hγΓ)]
  let p0 : Fin C.c := Fintype.equivFin (TowerCoordIdx S) (Sum.inl p)
  have hp0 : towerCoordIdxOfFin S p0 = Sum.inl p := by simp [towerCoordIdxOfFin, p0]
  have huR : S.residueEvalInv (c.normalizedCoord p) ∈ S.chartScaledHenselization c M :=
    CodimOne.CurvesInputs.up_mem_R h1 hS h7 hc M (CodimOne.CurvesInputs.chart_u_mem_topRing c p)
  have hu0 : ((C.u p0 : C.R) : E) = S.residueEvalInv (c.normalizedCoord p) := by
    show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (towerCoordU S c M (towerCoordIdxOfFin S p0)) : S.chartScaledHenselization c M) : E) = _
    rw [hp0]
    show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.residueEvalInv (c.normalizedCoord p)) : S.chartScaledHenselization c M) : E) = _
    unfold toSubalgebraOrZero; rw [dif_pos huR]
  have ha0 : C.center p0 = S.residueEvalInv (c.center p) := by
    show towerCoordCentre S c (towerCoordIdxOfFin S p0) = _
    rw [hp0]; rfl
  have hy0 : C.y p0 = S.towerCoordLift p := by
    show towerCoordY S (towerCoordIdxOfFin S p0) = _
    rw [hp0]; rfl
  refine ⟨C, cg, p0, hrat, ?_, hXh, hXt, ?_, ?_, ?_⟩
  ·
    obtain ⟨-, hle, hLI⟩ := towerChartLocalizationIndEtale S hSG L hL Cq hCq c M hMΓ hR
    have hO : D.boundaryNormalization = S.kummerNormalization := SetLike.ext (TerminalCase.mem_boundaryNormalization_iff_of_compat hV.1.toIsValidWithoutGoodOrDensity hS hC)
    have hRtt : Slicing.chartLocalizationAtCentre C = Curves.LocalToGlobal.localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel := by
      show RationalCharts.localizationAt (S.chartScaledHenselization c M) (RingHom.ker eps.toRingHom) = _
      unfold RationalCharts.localizationAt Curves.LocalToGlobal.localizationAt
      congr 1
      ext z
      constructor
      · rintro ⟨a, b, hb, rfl⟩
        refine ⟨a, a.2, b, b.2, fun hbP => hb ?_, rfl⟩
        rw [RingHom.mem_ker]
        show eps b = 0
        rw [heps]; exact hbP
      · rintro ⟨a, ha, b, hb, hbP, rfl⟩
        refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun hk => hbP ?_, rfl⟩
        rw [RingHom.mem_ker] at hk
        have e1 : eps ⟨b, hb⟩ = 0 := hk
        rw [heps] at e1; exact e1
    show Slicing.IsLocalIndEtaleOver D.boundaryNormalization (Slicing.chartLocalizationAtCentre C)
    rw [hO, hRtt]; exact ⟨hle, hLI⟩
  ·
    obtain ⟨V, hV, hXV⟩ := hlam
    rw [hmon, hXV, smul_smul, hXX, one_smul]
    refine ⟨hV.1, ?_⟩
    rintro (i | i)
    · obtain ⟨g, hg, hgeq⟩ := hV.2 _ (Or.inl ⟨i, rfl⟩)
      refine ⟨g, hg, ?_⟩
      show V ((C.monomialParam i : C.R) : E) = ((C.monomialParam i : C.R) : E) * g
      rw [hxp i]; exact hgeq
    · have hi : (i : ℕ) < S.dim := by have := hC.r'_eq; have := hS.numRoots_le; omega
      have hsg : ((C.boundaryParam i : C.R) : E) = S.scaledParam M ⟨i, hi⟩ := by
        show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (scaledBoundaryNat S M i) : S.chartScaledHenselization c M) : E) = _
        unfold scaledBoundaryNat toSubalgebraOrZero; rw [dif_pos hi, dif_pos (homR _)]
      obtain ⟨g, hg, hgeq⟩ := hV.2 _ (Or.inr ⟨⟨i, hi⟩, by have := hC.r'_eq; simp only; omega, rfl⟩)
      refine ⟨g, hg, ?_⟩
      show V ((C.boundaryParam i : C.R) : E) = ((C.boundaryParam i : C.R) : E) * g
      rw [hsg]; exact hgeq
  ·
    show Slicing.IsUnitIn C.R (C.laurentMonomial (-cg) * X ((C.u p0 : C.R) : E))
    rw [hmon, hu0]; exact hu
  ·
    intro hne a' ha' hne'
    have hup0 : S.residueEvalInv 0 = 0 := up_zero_of_coefficientFieldLifts_of_isStdRg h1 hS
    have hcap : c.center p ≠ 0 := fun h => hne (by rw [ha0, h, hup0])
    obtain ⟨b, hb, rfl⟩ := hroots p0 p hp0 hcap a' ha'
    have hbne : b ≠ c.center p := fun h => hne' (by rw [ha0, h])
    have hv := hslice hcap b hb hbne
    have halg := chart_centre_isAlgebraic hS hc p
    have hmu := (hR.2.2.2.2.2.1 p (c.center p) (self_mem_conjugates halg) b hb (Ne.symm hbne)).1
    obtain ⟨hne0, hvL, hR1, hR2, -⟩ := hmu
    set v := addValReal (c.center p - b) with hvdef
    have hvΓ : v ∈ divisibleValueGroup S.residueField := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hvL
    obtain ⟨bv, hbv⟩ : ∃ bv : Fin C.r → ℤ, v = ∑ i, bv i • c.exponent i :=
      (AddSubgroup.mem_closure_range_iff_of_fintype).1 hvL
    have haK : c.center p ∈ algClosureInCompletion S.residueField := mem_Ka_of_mem_conjugates hS h1 p.1.val (self_mem_conjugates halg)
    have hbK : b ∈ algClosureInCompletion S.residueField := mem_Ka_of_mem_conjugates hS h1 p.1.val hb
    have hdK : c.center p - b ∈ algClosureInCompletion S.residueField := (algClosureInCompletion S.residueField).sub_mem haK hbK
    have hxK : ∀ t ∈ divisibleValueGroup S.residueField, S.frame.valuePow t ∈ algClosureInCompletion S.residueField := fun t ht => hF.valuePow_mem t ht
    have hjJ : p.1.val ≤ S.extendedTower.numBlocks := le_of_lt p.1.2
    have hw1 : S.residueEvalInv (S.frame.valuePow (-v) * (c.center p - b)) ∈ S.chartScaledHenselization c M :=
      CodimOne.CurvesInputs.up_mem_R h1 hS h7 hc M (CodimOne.CurvesInputs.chart_R_mono c hjJ hR1)
    have hw2 : S.residueEvalInv (S.frame.valuePow v * (c.center p - b)⁻¹) ∈ S.chartScaledHenselization c M :=
      CodimOne.CurvesInputs.up_mem_R h1 hS h7 hc M (CodimOne.CurvesInputs.chart_R_mono c hjJ hR2)
    have hprod : S.residueEvalInv (S.frame.valuePow (-v) * (c.center p - b)) * S.residueEvalInv (S.frame.valuePow v * (c.center p - b)⁻¹) = 1 := by
      rw [← up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS ((algClosureInCompletion S.residueField).mul_mem (hxK _ (neg_mem hvΓ)) hdK)
        ((algClosureInCompletion S.residueField).mul_mem (hxK _ hvΓ) ((algClosureInCompletion S.residueField).inv_mem hdK))]
      have : S.frame.valuePow (-v) * (c.center p - b) * (S.frame.valuePow v * (c.center p - b)⁻¹) =
          (S.frame.valuePow (-v) * S.frame.valuePow v) * ((c.center p - b) * (c.center p - b)⁻¹) := by ring
      rw [this, ← hF.valuePow_add _ (neg_mem hvΓ) _ hvΓ, neg_add_cancel, Curves.Local.Derivations.xpow_zero hF,
        mul_inv_cancel₀ hne0, one_mul, up_one_of_coefficientFieldLifts_of_isStdRg h1 hS]
    refine ⟨⟨_, hw1⟩, ⟨⟨⟨_, hw1⟩, ⟨_, hw2⟩, Subtype.ext hprod, Subtype.ext (by rw [mul_comm]; exact hprod)⟩, rfl⟩, bv, ?_, ?_⟩
    ·
      rw [ha0, hxmon, ← hbv]
      show S.residueEvalInv (c.center p) - S.residueEvalInv b = S.residueEvalInv (S.frame.valuePow (-v) * (c.center p - b)) * S.residueEvalInv (S.frame.valuePow v)
      rw [← up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS ((algClosureInCompletion S.residueField).mul_mem (hxK _ (neg_mem hvΓ)) hdK) (hxK _ hvΓ)]
      have : S.frame.valuePow (-v) * (c.center p - b) * S.frame.valuePow v = c.center p - b := by
        rw [mul_comm, ← mul_assoc, ← hF.valuePow_add _ hvΓ _ (neg_mem hvΓ), add_neg_cancel, Curves.Local.Derivations.xpow_zero hF,
          one_mul]
      rw [this]
      have e2 := up_add_of_coefficientFieldLifts_of_isStdRg h1 hS hdK hbK
      rw [sub_add_cancel] at e2
      rw [e2]; ring
    ·
      rw [hlatV, hlatV, ← hbv]
      refine le_trans hv (le_of_eq ?_)

      have hB := (hrat.2.2.1 p0).1
      rw [hu0, hy0, ha0, hxmon] at hB
      have hρΓ : c.radius p ∈ divisibleValueGroup S.residueField := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart (hc.radius_mem_lattice p)
      have hall := allStatements_of_std S.residueField S.frame hS.frame_standard
      have hBas : TowerFieldsBasicFacts S.residueField S.frame :=
        hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have huK : c.normalizedCoord p ∈ algClosureInCompletion S.residueField := by
        have h := (hBas.2.2.2.2 S.extendedTower hS.extendedTower_spec.2.2.2.2.2.1 c hc p).2.2
        rwa [hS.extendedTower_spec.2.2.2.2.2.2] at h
      have hyK : S.extendedTower.elemAt p ∈ algClosureInCompletion S.residueField := ExpansionFormula.residueCoord_mem_algebraicClosure hS (.inr (.inr p))
      have hxρ : S.frame.valuePow (c.radius p) ∈ algClosureInCompletion S.residueField := hxK _ hρΓ
      have hB2 : S.residueEvalInv (c.normalizedCoord p) * S.liftedMonomial (c.radius p) = S.towerCoordLift p - S.residueEvalInv (c.center p) := by
        show S.residueEvalInv (c.normalizedCoord p) * S.residueEvalInv (S.frame.valuePow (c.radius p)) = _
        rw [← up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS huK hxρ]
        have e1 : c.normalizedCoord p * S.frame.valuePow (c.radius p) = S.extendedTower.elemAt p - c.center p := by
          show (S.extendedTower.elemAt p - c.center p) / S.frame.valuePow (c.radius p) * S.frame.valuePow (c.radius p) = _
          rw [div_mul_cancel₀ _ (hF.valuePow_ne_zero _ hρΓ)]
        rw [e1]
        have e2 := up_add_of_coefficientFieldLifts_of_isStdRg h1 hS ((algClosureInCompletion S.residueField).sub_mem hyK haK) haK
        rw [sub_add_cancel] at e2
        have e3 : S.residueEvalInv (S.extendedTower.elemAt p) = S.towerCoordLift p := Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS h1 (.inr (.inr p))
        rw [e3] at e2
        rw [e2]; ring
      have hu0' : S.residueEvalInv (c.normalizedCoord p) ≠ 0 := by
        intro h0; apply hu.2.1; rw [h0, map_zero, mul_zero]
      have hXeq : S.liftedMonomial (∑ i, C.radiusExponent p0 i • c.exponent i) = S.liftedMonomial (c.radius p) :=
        mul_left_cancel₀ hu0' (hB.trans hB2.symm)
      have hsΓ : ∑ i, C.radiusExponent p0 i • c.exponent i ∈ divisibleValueGroup S.residueField := sum_mem fun i _ => zsmul_mem (hgam i) _
      have h3 := congrArg S.residueEval hXeq
      rw [(X_mem_Osh_and_ev_X_eq_xpow hS h1 hsΓ).2, (X_mem_Osh_and_ev_X_eq_xpow hS h1 hρΓ).2] at h3
      have h4 := congrArg addValReal h3
      rw [hF.addValReal_valuePow _ hsΓ, hF.addValReal_valuePow _ hρΓ] at h4
      exact h4.symm

open TerminalCase in

theorem existsUnitChartOfTangentNotContinuous_of_uniform (hCh : Assembly.FrameAndHomogeneousBasesExist.{u})
    (hb : ∀ {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
      [Algebra k E], ExistsUniformUnitChartOfTangent (k := k) (Ω := Ω) (E := E)) : ExistsUnitChartOfTangentNotContinuous.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D hV hConv X al hXt hXh hT hnA
  classical
  obtain ⟨ch, hch⟩ := hCh k Ω E n ρ D hV hConv
  obtain ⟨-, T, nz, z, T', -, hTw, -⟩ := exists_tower_for_derivation
    (Curves.Local.Uniformization.forallScaledGoodChartExists_of_denseCases denseCasesExistForAllData_holds) existsNonzeroDerivation D.residueField ch.frameOfResidueField hch.isStandardFrame 0
  obtain ⟨S, hSG, hC, -⟩ := TerminalCase.settingExists n ρ D ‹CharZero k› hV hConv ch.frameOfResidueField hch.isStandardFrame T nz z T' hTw
    ch.complementLength ch.complement ch.complementDegree hch.isParameterCompletion
  have hS := hSG.toIsStandardRings
  have hVB := hV.1.toIsValidWithoutGoodOrDensity
  have hOs : ∀ w, w ∈ D.boundaryNormalization ↔ w ∈ S.kummerNormalization := TerminalCase.mem_boundaryNormalization_iff_of_compat hVB hS hC
  have hXS : IsLogDerivation S X := by
    refine ⟨fun h hh => (hOs _).1 (hXt.2.1 _ ((hOs _).2 hh)), fun i hi => ?_⟩
    have hi' : (i : ℕ) < D.numBoundary := by rw [hC.r'_eq]; exact hi
    obtain ⟨w, hw, hweq⟩ := hXt.2.2 ⟨i, hi'⟩
    have hn : D.n ⟨i, hi'⟩ = S.regularParams i := hC.n_eq ⟨i, hi'⟩ i rfl
    exact ⟨w, (hOs _).1 hw, by rw [← hn]; exact hweq⟩

  have hTS : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0 := by
    intro l _
    have hm : Slicing.IsInMaximalIdeal D.boundaryNormalization (S.regularParams l) :=
      (TerminalCase.isInMaximalIdeal_boundaryNormalization_iff_of_compat hVB hS hC _).2 (param_isInMaximalIdeal_osharp hS l)
    exact ((isInMaximalIdeal_osharp_iff_residueEval_eq_zero hS).1 ((TerminalCase.isInMaximalIdeal_boundaryNormalization_iff_of_compat hVB hS hC _).1 (hT _ hm))).2

  have hnc : frameVector S X ∉ boundedFrameVectors S := fun h => hnA (exists_isResidueDerivation_of_frameVector_mem_boundedFrameVectors hV hSG hC X hXS hTS h)
  have hXhS := isHomogeneousDerivation_setting_extendExponentsByZero hC hS hXh

  have hAmem : ∀ a : D.A, (a : E) ∈ S.affineRing := fun a => by rw [← hC.A_eq]; exact a.2
  let Mon : Finset E := D.monomials.image (fun a : D.A => (a : E))
  let Div : Finset E := D.divisorEquations.image (fun a : D.A => (a : E))
  have hMon : ∀ s ∈ Mon, MemRingOutsidePrime S s := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨⟨a, hAmem a⟩, rfl, fun hp => hV.1.monomials_not_mem_supportPrime a ha ?_⟩
    obtain ⟨b, hb, hbp⟩ := (hC.pT_iff a).mpr ⟨⟨a, hAmem a⟩, rfl, hp⟩
    have hba : b = a := Subtype.ext hb
    exact hba ▸ hbp
  have hDiv : ∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime := by
    intro dd hdd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hdd
    exact (hC.pT_iff a).mp ⟨a, rfl, hV.1.divisorEquations_mem_supportPrime a ha⟩
  have hKT : D.residueField = S.residueField := TerminalCase.kT_eq_of_compat hS hC
  have hPos : ∀ γ ∈ D.positiveValues, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ := fun γ hγ => by rw [← hKT]; exact hV.1.positiveValues_mem_divisibleValueGroup γ hγ
  have hsI : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ s ∈ Mon, IsIntegral S.affineRing (s * S.regularParams i) := by
    intro i hi
    have hi' : (i : ℕ) < D.numBoundary := by rw [hC.r'_eq]; exact hi
    obtain ⟨s, hs, hint⟩ := hConv.1 ⟨i, hi'⟩
    refine ⟨s, Finset.mem_image_of_mem _ hs, ?_⟩
    rw [← hC.n_eq ⟨i, hi'⟩ i rfl]
    have key : ∀ {A B : Subalgebra k E}, A = B → ∀ x : E, IsIntegral A x → IsIntegral B x := by
      rintro A B rfl x h; exact h
    exact key hC.A_eq _ hint
  have hg : ∃ g1 ∈ Mon, 0 < realValuation S g1 ∧ realValuation S g1 ∈ D.positiveValues := by
    obtain ⟨g0, hg0, hnorm, hwP⟩ := hConv.2
    have hg0M : (g0 : E) ∈ Mon := Finset.mem_image_of_mem _ hg0
    have hI := hMon _ hg0M
    have hev : S.residueEval (g0 : E) = D.ρ g0 := (hC.ρ_eq g0).symm
    have h0 : S.residueEval (g0 : E) ≠ 0 := ev_ne_zero_of_memRingOutsidePrime hS hI
    refine ⟨g0, hg0M, ?_, ?_⟩
    · show 0 < -Real.log ‖S.residueEval (g0 : E)‖
      rw [hev] at h0 ⊢
      exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr h0) hnorm)
    · show addValReal (S.residueEval (g0 : E)) ∈ D.positiveValues
      rw [hev]; exact hwP

  obtain ⟨S', hSG', hSD, L, hL, hLM, hLP, hLD, hall⟩ :=
    hb S hSG (extendExponentsByZero D S al) X hXS hXhS hnc hTS Mon D.positiveValues Div hMon hPos hDiv hsI hg
  have hC' : SameTowerData S' D := compat_of_sameBaseData hS hC hSD
  obtain ⟨Cq, hCq, c, M, hMΓ, hR, γ, hγ, hlam, u1, hsl, hu⟩ := hall (TerminalCase.chosenLeadingCoeff S') (TerminalCase.chosenLeadingCoeff_mem_adjoin S')
  let L' : TowerChartList S' := { L with towerDenominator := TerminalCase.chosenLeadingCoeff S' }
  have hL' : L'.IsValid := { hL with towerDenominator_spec := TerminalCase.chosenLeadingCoeff_mem_adjoin S' }
  have hLL' : ListsMatch S' D L' := ⟨hLM, hLP, hLD⟩

  obtain ⟨c', hgam, ha, hrho, -, hc', hR', -, hRR, ⟨mp, hmp, ζ, hζ, hprim⟩, hlamT⟩ :=
    towerChartKapEnlargementTransfersLam S' hSG' L' hL' Cq hCq c M hMΓ hR
  have hγ' : γ ∈ c'.lattice := by
    show γ ∈ AddSubgroup.closure (Set.range c'.exponent)
    rw [hgam]; exact hγ
  have hlam' := hlamT _ X hlam
  have hu' : IsUnitInSubalgebra (S'.chartScaledHenselization c' M) (S'.liftedMonomial (-γ) * X u1) := ⟨hRR hu.1, hu.2.1, hRR hu.2.2⟩
  have hDnL : DnIsLeadCoeff S' L' c' := dnIsLeadCoeff_of_isLeadingCoeffOfIrreducible S' L' c' (TerminalCase.isLeadingCoeffOfIrreducible_chosenLeadingCoeff S') (chart_centre_isAlgebraic hSG'.toIsStandardRings hc')
  obtain ⟨eps, qx, nexp, rh, je, e, P, heps, hrat, hroots⟩ :=
    towerChartIsRationalWithRoots S' hSG' D hC' L' hL' hLL' Cq hCq c' M hMΓ hR' hDnL mp hmp ⟨ζ, hζ, hprim⟩
  rcases hsl with ⟨l, hl, rfl⟩ | ⟨p, rfl, hcent⟩
  · exact isSlicingWitness_of_unit_on_tail_coord hV hSG' hC' L' hL' Cq hCq c' M hMΓ hR' eps mp qx nexp rh je e P heps hrat
      X al hXh hXt γ hγ' hlam' l hl hu'
  · have hcu : c'.normalizedCoord p = c.normalizedCoord p := by unfold TowerChart.normalizedCoord; rw [ha, hrho]
    refine isSlicingWitness_of_towerCoordinate_unit hV hSG' hC' L' hL' Cq hCq c' M hMΓ hR' eps mp qx nexp rh je e P heps hrat hroots X al
      hXh hXt γ hγ' hlam' p ?_ (by rw [hcu]; exact hu')
    rw [ha, hrho]; exact hcent

end Foliation.AllRanks.Local.LieAlgebroid
