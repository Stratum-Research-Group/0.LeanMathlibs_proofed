import Foliation.AllRanks.Local.Slicing.Statements
import Foliation.AllRanks.Local.Slicing.PowerSeriesSubstitution
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def AffineChartModelExists : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c),
    SlicingHypotheses n ρ D C X al cg p0 → ∃ A1 : Subalgebra k E, ChartPresentationFacts C A1

def CompletionMapExists : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D), C.IsChart →
    ∃ cmp : C.R →+* ChartCompletion C, IsCompletionMap C cmp

def ContinuousPointExtensionExists : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ →
    ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∃ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh

def LowerRankListsExist : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
  ∀ (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (ups n' : Fin D.numBoundary → EH), P.IsSliceDataObjects jH cmp Vh uth epsh qA ρH ups n' →
    (∀ i, IsUnitIn (localizationAt (P.sliceAffineRing jH) qA) (P.sliceScaledBoundary jH (.inl i) ^ P.gradingExponent)) →
    ∃ (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ) (e : ℝ), P.SliceListsAdmissible jH uth epsh qA ρH ups MonH PosH e ∧
      (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).StandingConventions

def SliceKummerCoordinatesUnitsAtCentre : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
  ∀ qA : Ideal (P.sliceAffineRing jH), qA.IsPrime → (∀ a : P.sliceAffineRing jH, a ∈ qA ↔ P.IsSlicePointValue jH cmp Vh uth epsh a 0) →
    ∀ i, IsUnitIn (localizationAt (P.sliceAffineRing jH) qA) (P.sliceScaledBoundary jH (.inl i) ^ P.gradingExponent)

def TowerChartGG : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c),
    SlicingHypotheses n ρ D C X al cg p0 → IsTowerChart C → IsFreeStronglyGoodAtCentreLocalization C

section Aux

variable {k Ω}
variable {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E}

theorem extends_trans {C₁ C₂ C₃ : RationalChart D} (h₁ : ExtendsChart C₁ C₂) (h₂ : ExtendsChart C₂ C₃) : ExtendsChart C₁ C₃ :=
  ⟨h₁.1.trans h₂.1, fun z h h' => (h₂.2 z (h₁.1 h) h').trans (h₁.2 z h (h₁.1 h))⟩

theorem extends_of_isFiniteResidueEnlargement {C C₂ : RationalChart D} (h : IsFiniteResidueEnlargement C C₂) : ExtendsChart C C₂ := by
  obtain ⟨κ₂, R₂, hR, eps₂, rfl, -, heps⟩ := h
  exact ⟨hR, fun z hz _ => heps ⟨z, hz⟩⟩

theorem chartBoundary_enlarge (C : RationalChart D) (κ₂ : IntermediateField k E) (R₂ : Subalgebra k E) (hR : C.R ≤ R₂)
    (eps₂ : R₂ →ₐ[k] Ω) : chartBoundary (enlargeResidueField C κ₂ R₂ hR eps₂) = chartBoundary C := by
  funext b; rcases b with b | b <;> rfl

theorem secondGradingData_enlarge (C : RationalChart D) (κ₂ : IntermediateField k E) (R₂ : Subalgebra k E) (hR : C.R ≤ R₂)
    (eps₂ : R₂ →ₐ[k] Ω) (hO : chartIntersectBase (enlargeResidueField C κ₂ R₂ hR eps₂) = chartIntersectBase C) (ep : Fin C.r ⊕ Fin D.numBoundary → E)
    (M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)) (N1 : ℕ) (h : SecondGradingData C ep M1 N1) :
    SecondGradingData (enlargeResidueField C κ₂ R₂ hR eps₂) ep M1 N1 := by
  have hz : scaledBoundary (enlargeResidueField C κ₂ R₂ hR eps₂) ep = scaledBoundary C ep := by
    funext b; simp only [scaledBoundary, chartBoundary_enlarge]
  have hK : scaledBoundaryField (enlargeResidueField C κ₂ R₂ hR eps₂) ep = scaledBoundaryField C ep := by unfold scaledBoundaryField; rw [hz]; exact rfl
  have hI : ∀ O O' : Subalgebra k E, O = O' →
      (integralClosure O E).restrictScalars k = (integralClosure O' E).restrictScalars k := by
    rintro _ _ rfl; rfl
  have hOs : scaledBoundaryNormalization (enlargeResidueField C κ₂ R₂ hR eps₂) ep = scaledBoundaryNormalization C ep := by
    unfold scaledBoundaryNormalization; rw [hK, hI _ _ hO]
  unfold SecondGradingData IsHomogeneousForSecondGrading at *
  simp only [hz, hOs, hO]
  exact h

end Aux

section Ex

variable {k Ω}

theorem completionMapExists : CompletionMapExists.{u} k Ω := by
  intro E _ _ D C hC
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hC.isHenselizationAtOrigin
  haveI : HenselianLocalRing (ChartCompletion C) := mvPowerSeries_henselian _ _
  obtain ⟨ψ, ⟨hψc, hψv⟩, -⟩ := hUP (ChartCompletion C) (fun v => (MvPowerSeries.X v : ChartCompletion C))
    (fun v => (mem_maximalIdeal _).2 fun h => by
      simpa [MvPowerSeries.constantCoeff_X] using MvPowerSeries.isUnit_iff_constantCoeff.mp h)
  refine ⟨ψ, fun c h => ?_, hψv⟩
  rw [hψc c h]
  rfl

theorem exists_isSliceCompletionInclusion {EH : Type u} [Field EH] [Algebra k EH] {DH : UniformizationData k Ω EH} (CH : RationalChart DH) :
    ∃ incl : ChartCompletion CH →+* SliceCompletionWithVariable CH, IsSliceCompletionInclusion CH incl := by
  have hb : ∀ v : ChartVars CH, (MvPowerSeries.X (some v) : SliceCompletionWithVariable CH) ∈ CodimOne.Local.varsIdeal (Option (ChartVars CH)) CH.κ :=
    fun v => Ideal.subset_span ⟨some v, rfl⟩
  refine ⟨powerSeriesSubstHom (MvPowerSeries.C) hb, fun v => powerSeriesSubstHom_X (σ := MvPowerSeries.C) hb v,
    fun a => powerSeriesSubstHom_C (σ := MvPowerSeries.C) hb a, fun N => ⟨N, fun g hg => ?_⟩⟩
  exact powerSeriesSubst_mem_pow (σ := MvPowerSeries.C) hb N hg

end Ex

theorem slicingLemmaOfFreeStronglyGoodAtCentre_of_steps (h31 : SecondGradingExists k Ω) (h32 : KummerUnitsLieInChart k Ω) (henl : SliceHypothesesTransferToEnlargement k Ω) (h33 : ChartLocalIndEtaleOverScaledNormalization k Ω)
    (h4 : SliceEquationExists k Ω) (h5 : SliceFieldTruncatedFlow k Ω) (h6 : SliceProperties k Ω) (h7 : ThirdGradingLowerRankData k Ω) (h8 : LowerRankChartMonomialForm k Ω)
    (h11 : LiftedParametersExist k Ω) (h12 : LiftedChartIsOfRationalType k Ω) (h13 : LiftedChartIsFreeStronglyGood k Ω)
    (hP1 : AffineChartModelExists k Ω) (hEps : ContinuousPointExtensionExists k Ω) (hU : SliceKummerCoordinatesUnitsAtCentre k Ω) (hMP : LowerRankListsExist k Ω) : SlicingLemmaOfFreeStronglyGoodAtCentre k Ω := by
  intro n ρ hRL E _ _ D C X al cg p0 hS hGG

  obtain ⟨A1, hA1⟩ := hP1 n ρ E D C X al cg p0 hS

  obtain ⟨M1, N1, ep, hR1⟩ := h31 n ρ E D C X al cg p0 A1 hS hA1

  obtain ⟨C₂, hEnl, hrat₂, hep⟩ := h32 n ρ E D C X al cg p0 A1 hS hA1 M1 N1 ep hR1
  have hExt₂ : ExtendsChart C C₂ := extends_of_isFiniteResidueEnlargement hEnl
  obtain ⟨κ₂, R₂, hR, eps₂, rfl, hfin, heps⟩ := id hEnl
  obtain ⟨hS₂, hA₂, hO, -, hGG₂'⟩ := henl n ρ E D C X al cg p0 A1 hS hA1 κ₂ R₂ hR eps₂ hEnl hrat₂
  have hGG₂ := hGG₂' hGG
  have hR1₂ := secondGradingData_enlarge C κ₂ R₂ hR eps₂ hO ep M1 N1 hR1

  obtain ⟨hR1R, hComp⟩ := h33 n ρ E D (enlargeResidueField C κ₂ R₂ hR eps₂) X al cg p0 A1 hS₂ hA₂ M1 N1 ep hR1₂ hep

  obtain ⟨k1, c1, hSl⟩ := h4 n ρ E D (enlargeResidueField C κ₂ R₂ hR eps₂) X al cg p0 A1 hS₂ hA₂ M1 N1 ep hR1₂ hR1R hComp
  let P : SliceChoices D := ⟨enlargeResidueField C κ₂ R₂ hR eps₂, X, al, cg, p0, A1, M1, N1, ep, k1, c1⟩
  have hP : P.IsAdmissible n ρ := ⟨hS₂, hA₂, hR1₂, hR1R, hComp, hSl⟩

  obtain ⟨cmp, hcmp⟩ := completionMapExists (k := k) (Ω := Ω) E D P.chart hrat₂.1
  have h5' := h5 n ρ E D (enlargeResidueField C κ₂ R₂ hR eps₂) X al cg p0 A1 hS₂ hA₂ M1 N1 ep hR1₂ hR1R hComp k1 c1 hSl
  dsimp only at h5'
  obtain ⟨-, -, -, h54⟩ := h5'
  obtain ⟨⟨Vh, hVh, -⟩, -⟩ := h54 cmp hcmp
  have hut : P.sliceElement ∈ P.chart.R := ((hR1R.2.2.2.1 _).2 hSl.2.2.2.1).1
  have hImg : IsCompletionImage P.chart cmp P.sliceElement (cmp ⟨P.sliceElement, hut⟩) := ⟨hut, rfl⟩
  obtain ⟨epsh, hepsh⟩ := hEps n ρ E D P hP cmp hcmp

  obtain ⟨⟨EH, fEH, aEH, jH, hj⟩, -⟩ := h6 n ρ E D P hP hGG₂

  obtain ⟨qA, ρH, hq, hqA, hρH, -, -, ups, n', hn', hups, hdata⟩ :=
    h7 n ρ E D P hP hGG₂ EH jH hj cmp hcmp Vh hVh _ hImg epsh hepsh
  have hHObj : P.IsSliceDataObjects jH cmp Vh (cmp ⟨P.sliceElement, hut⟩) epsh qA ρH ups n' := ⟨hq, hqA, hρH, hn', hups⟩

  have hUn := hU n ρ E D P hP hGG₂ EH jH hj cmp hcmp Vh hVh _ hImg epsh hepsh qA hq hqA
  obtain ⟨MonH, PosH, e, hMPok, hConv⟩ :=
    hMP n ρ E D P hP hGG₂ EH jH hj cmp hcmp Vh hVh _ hImg epsh hepsh qA ρH ups n' hHObj hUn
  have hVC := (hdata MonH PosH ∅ hMPok.1 hMPok.2.2.2.2.2.2.2.2.2.2 (by simp)).1

  obtain ⟨CH, hCHrat, hCHgg⟩ := hRL EH (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅) hVC hConv

  obtain ⟨CH₂, -, hrat3, hGG3, h81a, h81b, h81c, -, g, hg1, hg2, -, -, ⟨ψ, hψ, -⟩, hψall⟩ :=
    h8 n ρ E D P hP hGG₂ EH jH hj cmp hcmp Vh hVh _ hImg epsh hepsh qA ρH ups n' hHObj MonH PosH e hMPok hVC hConv
      CH hCHrat hCHgg
  obtain ⟨hψinj, hψeps, ⟨be, hbe1, hbe⟩, h83⟩ := hψall ψ hψ
  obtain ⟨cmpH, hcmpH⟩ := completionMapExists (k := k) (Ω := Ω) EH _ CH₂ hrat3.1
  obtain ⟨incl, hincl⟩ := exists_isSliceCompletionInclusion (k := k) (Ω := Ω) CH₂
  obtain ⟨⟨βb, ⟨hβc, hβΦ, hβu⟩, -⟩, ⟨epsb, ⟨hεc, hεH, hεX⟩, -⟩, hrest⟩ := h83 be hbe cmpH hcmpH incl hincl
  obtain ⟨hεall, hsmall⟩ := hrest βb hβc hβΦ hβu
  obtain ⟨hεm, hεβ⟩ := hεall epsb hεc hεH hεX
  let Q : SliceLiftChoices P := SliceLiftChoices.mk EH jH cmp Vh (cmp ⟨P.sliceElement, hut⟩) epsh qA ρH ups n' MonH PosH e CH₂ g ψ be cmpH incl βb epsb
  have hQ : Q.IsAdmissible n ρ := ⟨hP, hGG₂, hj, hcmp, hVh, hImg, hepsh, hHObj, hMPok, hVC, hConv, hrat3, hGG3, h81a, h81b,
    h81c, hg1, hg2, hψ, hψinj, hψeps, hbe1, hbe, hcmpH, hincl, hβc, hβΦ, hβu, hεc, hεH, hεX, hεm, hεβ, hsmall⟩

  obtain ⟨⟨xf, xg, tf, tg, al', yf, yg, fl, gl, hL⟩, h11'⟩ := h11 n ρ E D P Q hQ
  obtain ⟨D11, hex, hall⟩ := h11' xf xg tf tg al' yf yg fl gl hL
  obtain ⟨D12, h12'⟩ := h12 n ρ E D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨D13, h13'⟩ := h13 n ρ E D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨xt, xtt, ttF, yt, atF, newF, hNP⟩ := hex (2 * D11 + D12 + D13) (by omega)
  obtain ⟨-, -, κ', R'E, ι, yv, tE, hNC⟩ :=
    hall (2 * D11 + D12 + D13) (2 * D11 + D12 + D13 + 1 - D11) (by omega) (by omega) xt xtt ttF yt atF newF hNP

  obtain ⟨C', hC'rat, hExt, hR', hκ', hvars, hbdy, -, heps'⟩ :=
    h12' (2 * D11 + D12 + D13) (2 * D11 + D12 + D13 + 1 - D11) (by omega) (by omega) xt xtt ttF yt atF newF hNP κ' R'E ι yv tE
      hNC

  have hGG' := h13' (2 * D11 + D12 + D13) (2 * D11 + D12 + D13 + 1 - D11) (by omega) (by omega) xt xtt ttF yt atF newF hNP
    κ' R'E ι yv tE hNC C' hC'rat hExt hR' hκ' hvars hbdy heps'
  exact ⟨C', hC'rat, hGG', extends_trans hExt₂ hExt⟩

theorem slicingLemma_of_core_towerChartGG (h' : SlicingLemmaOfFreeStronglyGoodAtCentre k Ω) (hT : TowerChartGG k Ω) : SlicingLemma k Ω := by
  intro n ρ hRL E _ _ D C X al cg p0 hS hTw
  exact h' n ρ hRL E D C X al cg p0 hS (hT n ρ E D C X al cg p0 hS hTw)

end Foliation.AllRanks.Local.Slicing
