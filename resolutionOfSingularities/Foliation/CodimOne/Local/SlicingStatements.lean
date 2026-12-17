import Mathlib
import Foliation.CodimOne.PowerSeries.LogFormsAndFrames
import Foliation.CodimOne.Local.Statement.AdmissibleRingsAndCharts
import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions
import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.ThickTowers.AdaptedTowerStatements

universe u

namespace Foliation.CodimOne.Local

noncomputable section

open PowerSeries Statement Curves.Local.Derivations IsLocalRing

def LogDerivationLinearPartNilpotent : Prop :=
  ∀ (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (K : IntermediateField k Ω) (F : MonomialFrame K), IsStandardFramedSetup K F →
  ∀ T : BlockTower Ω, T.IsBlockTower F → T.IsThick F → ∀ c : TowerChart F T, c.IsTowerChart →
  ∀ V ∈ c.logDerivations,
    (∀ a : T.stageField F T.numBlocks, (a : Ω) ∈ frameFieldAlgClosure F → V a = 0) →
    0 ≤ derivationOrderOn (T.stageField F T.numBlocks) (fun h => ((V h : T.stageField F T.numBlocks) : Ω)) →
    (∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1) →
    ∃ N : ℕ, ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) → (((⇑V)^[N] s : T.stageField F T.numBlocks) : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks)

def AdaptedTowerConstantsVanish : Prop :=
  ∀ (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (K : IntermediateField k Ω) (F : MonomialFrame K), IsStandardFramedSetup K F →
  ∀ (D : Derivation k Ω Ω) (A : Curves.Local.ThickTowers.AdaptedTowerData F D), Curves.Local.ThickTowers.IsAdaptedTower A → 0 < A.tieLength →
    (∀ a ∈ frameFieldAlgClosure F, D a = 0) →
    (∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0) ∧
    ∀ Dsh : Derivation k A.topField A.topField,
      ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω)) →
    ∀ e₀ : ℝ, 0 < e₀ → ∀ Q : ℝ → Curves.Local.ThickTowers.RequirementRules A.tower, (∀ γ, (Q γ).IsAdmissible F) →
      (∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
        (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j) →
    ∃ R : TowerChart F A.tower, R.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ R.lattice ∧ A.φ < γ ∧ γ < A.φ + e₀ ∧ (Q γ).Meets R ∧
      (∃ V : Derivation k A.topField A.topField, (∀ h : A.topField, (V h : Ω) = F.valuePow (-γ) * (Dsh h : Ω)) ∧
        Curves.Local.ThickTowers.IsGoodLogDerivation R V) ∧
      ∃ (hw : A.tieLength - 1 < A.tower.numBlocks) (t : Fin (A.tower.blockLen ⟨A.tieLength - 1, hw⟩)),
        (γ : EReal) = (A.φ : EReal) + (A.tower.breadthAt F ⟨⟨A.tieLength - 1, hw⟩, t⟩ - ((R.radius ⟨⟨A.tieLength - 1, hw⟩, t⟩ : ℝ) : EReal)) ∧
        ∃ s : A.topField, (s : Ω) = R.normalizedCoord ⟨⟨A.tieLength - 1, hw⟩, t⟩ ∧ F.valuePow (-γ) * (Dsh s : Ω) ≠ 0 ∧
          F.valuePow (-γ) * (Dsh s : Ω) ∈ R.stageRing A.tower.numBlocks ∧ (F.valuePow (-γ) * (Dsh s : Ω))⁻¹ ∈ R.stageRing A.tower.numBlocks

abbrev KaehlerWithLogSymbols (k Lf : Type*) [Field k] [Field Lf] [Algebra k Lf] (r' : ℕ) : Type _ :=
  Module.Dual Lf (Derivation k Lf Lf) × (Fin r' → Lf)

abbrev ChartBasisIndex {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {K : IntermediateField k Ω} (F : MonomialFrame K)
    (T : BlockTower Ω) (r' : ℕ) : Type _ :=
  (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) ⊕ Fin r'

noncomputable def chartBasisCoeff {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {K : IntermediateField k Ω}
    {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T) {r' : ℕ} (ϖ : KaehlerWithLogSymbols k (T.stageField F T.numBlocks) r') : ChartBasisIndex F T r' → Ω
  | .inl e => ((ϖ.1 (c.basisDerivation e) : T.stageField F T.numBlocks) : Ω)
  | .inr i => ((ϖ.2 i : T.stageField F T.numBlocks) : Ω)

def IsSumOfPositiveMonomialMultiples {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {K : IntermediateField k Ω} {F : MonomialFrame K}
    {T : BlockTower Ω} (c : TowerChart F T) (h : Ω) : Prop :=
  ∃ (m : ℕ) (N : Fin m → ℝ) (f : Fin m → Ω), (∀ i, N i ∈ c.lattice ∧ F.valuePow (N i) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) ∧ f i ∈ c.stageRing T.numBlocks) ∧
    h = ∑ i, F.valuePow (N i) * f i

def ExistsChartNormalizingLogForm : Prop :=
  ∀ (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (K : IntermediateField k Ω) (F : MonomialFrame K), IsStandardFramedSetup K F →
  ∀ T : BlockTower Ω, T.IsBlockTower F → T.IsThick F → T.numElems ≤ 1 →
  ∀ (r' : ℕ) (ϖ : KaehlerWithLogSymbols k (T.stageField F T.numBlocks) r'), ϖ ≠ 0 →
  ∃ (alt : (T.Index → Ω × ℝ) → Bool) (nug gam : (T.Index → Ω × ℝ) → ℝ),
    (∀ d, nug d ∈ divisibleValueGroup K ∧ gam d ∈ divisibleValueGroup K ∧ (alt d = true → 0 < gam d) ∧ (alt d = false → gam d = 0)) ∧
    ∀ Q : Curves.Local.ThickTowers.RequirementRules T, Q.IsAdmissible F →
    ∃ c : TowerChart F T, c.IsTowerChart ∧ Q.Meets c ∧
      ∃ g : T.stageField F T.numBlocks, g ≠ 0 ∧ addValReal (g : Ω) = nug c.dataPairs ∧ c.IsMonomialTimesUnit T.numBlocks (nug c.dataPairs) (g : Ω) ∧
        (∀ q, chartBasisCoeff c ϖ q / (g : Ω) ∈ c.stageRing T.numBlocks) ∧
        (alt c.dataPairs = false → ∃ q, ‖chartBasisCoeff c ϖ q / (g : Ω)‖ = 1) ∧
        (alt c.dataPairs = true → T.numElems = 1 ∧ ∃ p₀ : T.Index,
          chartBasisCoeff c ϖ (.inl (.inr (.inr p₀))) / (g : Ω) = F.valuePow (gam c.dataPairs) ∧ gam c.dataPairs ∈ c.lattice ∧
          F.valuePow (gam c.dataPairs) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) ∧
          ∃ ζ : ChartBasisIndex F T r' → Ω, (∀ q, ζ q ∈ c.residueField) ∧ (∃ q, q ≠ .inl (.inr (.inr p₀)) ∧ ζ q ≠ 0) ∧
            ∀ q, q ≠ .inl (.inr (.inr p₀)) → IsSumOfPositiveMonomialMultiples c (chartBasisCoeff c ϖ q / (g : Ω) - ζ q * c.normalizedCoord p₀))

section LemmaS

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {k Ω}

def IsChartGenerator {D : UniformizationData k Ω} (C : ChartData D) (ω : LogForms k C.R C.boundary) : Prop :=
  ∃ hk : (∀ c : k, C.functionFieldEmbedding (algebraMap k D.K c) = algebraMap k (FractionRing C.R) c), IsSaturatedGenerator C.functionFieldEmbedding hk D.ω₀ ω

structure SlicingHypotheses (n : ℕ) {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary) : Prop where
  isValid : D.IsValid n
  isChart : C.IsChart
  hasValueLatticeBasis : C.HasValueLatticeBasis
  hasTriangularPresentation : C.HasTriangularPresentation
  isIndEtaleAtCenter : C.IsIndEtaleAtCenter
  derivation_firstFreeParam_eq_one : (V : Derivation k C.R C.R) (C.freeParam ⟨0, hc⟩) = 1
  ωV : ∃ ω : LogForms k C.R C.boundary, IsChartGenerator C ω ∧ ω V = 0

def SlicingHypothesesSomeFreeParam (n : ℕ) {D : UniformizationData k Ω} (C : ChartData D) (V : logDerivations k C.R C.boundary) : Prop :=
  D.IsValid n ∧ C.IsChart ∧ C.HasValueLatticeBasis ∧ C.HasTriangularPresentation ∧ C.IsIndEtaleAtCenter ∧
    (∃ ω : LogForms k C.R C.boundary, IsChartGenerator C ω ∧ ω V = 0) ∧ ∃ p : Fin C.c, (V : Derivation k C.R C.R) (C.freeParam p) = 1

end LemmaS

def ExtendsToGoodChartOfTangentDerivation : Prop :=
  ∀ n : ℕ, 2 ≤ n → ExistsGoodChartInAmbient.{u} (n - 1) →
  ∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (D : UniformizationData k Ω) (C : ChartData D) (V : logDerivations k C.R C.boundary), SlicingHypothesesSomeFreeParam n C V →
  ∃ C' : ChartData D, C'.IsGoodChart ∧ ∃ j : C.R →ₐ[k] C'.R, Function.Injective j ∧
    (∀ a, j (C.baseMap a) = C'.baseMap a) ∧ ∀ z, C'.toAmbient (j z) = C.toAmbient z

section LemmaSProof

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

variable {k Ω} in

abbrev ParamIndex {D : UniformizationData k Ω} (C : ChartData D) : Type := Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c

variable {k Ω} in

abbrev ChartCompletion {D : UniformizationData k Ω} (C : ChartData D) : Type u := MvPowerSeries (ParamIndex C) C.κ

variable {k Ω} in

def firstFreeParamIndex {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) : ParamIndex C := .inr (.inr ⟨0, hc⟩)

variable {k Ω} in

def chartCompletionMaximalIdeal {D : UniformizationData k Ω} (C : ChartData D) : Ideal (ChartCompletion C) :=
  Ideal.span (Set.range (MvPowerSeries.X : ParamIndex C → ChartCompletion C))

variable {k Ω} in

def IsChartCompletionMap {D : UniformizationData k Ω} (C : ChartData D) (cmp : C.R →ₐ[C.κ] ChartCompletion C) : Prop :=
  ∀ v, cmp (C.params v) = MvPowerSeries.X v

variable {k Ω} in

noncomputable def flowRetraction {D : UniformizationData k Ω} {C : ChartData D} (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) (v : ParamIndex C)
    (f : ChartCompletion C) : ChartCompletion C :=
  fun m => ∑ j ∈ Finset.range (m.sum (fun _ e => e) + 1),
    ((Nat.factorial j : C.κ))⁻¹ * MvPowerSeries.coeff m ((-MvPowerSeries.X v) ^ j * (⇑Vh)^[j] f)

variable {k Ω} in

def SlicingCompletionHypotheses (n : ℕ) {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) : Prop :=
  SlicingHypotheses n C hc V ∧ IsChartCompletionMap C cmp ∧ IsDerivationExtension cmp.toRingHom (V : Derivation k C.R C.R) Vh

def DerivationExtendsToChartCompletion : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary), SlicingHypotheses n C hc V →
  ∀ cmp : C.R →ₐ[C.κ] ChartCompletion C, IsChartCompletionMap C cmp →
    ∃ Vh : Derivation k (ChartCompletion C) (ChartCompletion C), IsDerivationExtension cmp.toRingHom (V : Derivation k C.R C.R) Vh ∧
      ∀ W : Derivation k (ChartCompletion C) (ChartCompletion C), IsDerivationExtension cmp.toRingHom (V : Derivation k C.R C.R) W → W = Vh

def FlowRetractionOntoDerivationKernel : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  let Φ := flowRetraction Vh (firstFreeParamIndex C hc)
  (∀ f g, Φ (f + g) = Φ f + Φ g) ∧ (∀ f g, Φ (f * g) = Φ f * Φ g) ∧ Φ 1 = 1 ∧
  (∀ (N : ℕ) f, f ∈ chartCompletionMaximalIdeal C ^ N → Φ f ∈ chartCompletionMaximalIdeal C ^ N) ∧
  (∀ f, Vh (Φ f) = 0) ∧ (∀ f, Φ f - f ∈ Ideal.span {MvPowerSeries.X (firstFreeParamIndex C hc)}) ∧
  (∀ f, Vh f = 0 → Φ f = f) ∧ (∀ f, Φ f = 0 ↔ f ∈ Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)}) ∧
  (∀ z : C.R, Φ (cmp z) = 0 ↔ z ∈ Ideal.span {C.freeParam ⟨0, hc⟩}) ∧
  ∀ f, Vh f = 0 → ∀ N : ℕ, ∃ z : C.R, Φ (cmp z) - f ∈ chartCompletionMaximalIdeal C ^ N

def TaylorExpansionAlongFlow : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  let Φ := flowRetraction Vh (firstFreeParamIndex C hc)
  let u1 : ChartCompletion C := MvPowerSeries.X (firstFreeParamIndex C hc)
  (∀ f (N : ℕ), f - ∑ j ∈ Finset.range N,
      algebraMap C.κ (ChartCompletion C) ((Nat.factorial j : C.κ))⁻¹ * Φ ((⇑Vh)^[j] f) * u1 ^ j ∈ Ideal.span {u1} ^ N) ∧
  (∀ a : ℕ → ChartCompletion C, (∀ j, Vh (a j) = 0) → (∀ N : ℕ, ∑ j ∈ Finset.range N, a j * u1 ^ j ∈ Ideal.span {u1} ^ N) →
    ∀ j, a j = 0) ∧
  Vh u1 = 1

def FlowRetractionBoundaryUnitMultiple : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  ∀ v : ParamIndex C, (v.isLeft ∨ ∃ i, v = .inr (.inl i)) →
    ∃ w : ChartCompletion C, IsUnit w ∧ w - 1 ∈ Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)} ∧
      flowRetraction Vh (firstFreeParamIndex C hc) (MvPowerSeries.X v) = w * MvPowerSeries.X v

def LieDerivativeOfTangentFormIsMultiple : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary), SlicingHypotheses n C hc V →
  ∀ ω : LogForms k C.R C.boundary, IsChartGenerator C ω → ω V = 0 →
    ∃ h : C.R, ∀ W W' : logDerivations k C.R C.boundary,
      (W' : Derivation k C.R C.R) = ⁅(V : Derivation k C.R C.R), (W : Derivation k C.R C.R)⁆ →
      (V : Derivation k C.R C.R) (ω W) - ω W' = h * ω W

variable {k Ω} in

abbrev SliceRing {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) : Type u := C.R ⧸ Ideal.span {C.freeParam ⟨0, hc⟩}

variable {k Ω} in

def sliceBoundary {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) : Fin C.r ⊕ Fin D.numBoundary → SliceRing C hc :=
  fun b => Ideal.Quotient.mk _ (C.boundary b)

variable {k Ω} in

def IsSliceRestriction {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) (ω : LogForms k C.R C.boundary)
    (ωH : LogForms k (SliceRing C hc) (sliceBoundary C hc)) : Prop :=
  ∀ (W : logDerivations k C.R C.boundary) (WH : logDerivations k (SliceRing C hc) (sliceBoundary C hc)),
    (W : Derivation k C.R C.R) (C.freeParam ⟨0, hc⟩) ∈ Ideal.span {C.freeParam ⟨0, hc⟩} →
    (∀ z, (WH : Derivation k (SliceRing C hc) (SliceRing C hc)) (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ ((W : Derivation k C.R C.R) z)) →
    ωH WH = Ideal.Quotient.mk _ (ω W)

variable {k Ω} in

def IsFlowRetractionOnSlice {D : UniformizationData k Ω} {C : ChartData D} (hc : 0 < C.c) (cmp : C.R →ₐ[C.κ] ChartCompletion C)
    (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) (ψ : SliceRing C hc →+* ChartCompletion C) : Prop :=
  ∀ z : C.R, ψ (Ideal.Quotient.mk _ z) = flowRetraction Vh (firstFreeParamIndex C hc) (cmp z)

def FormIsUnitTimesPullbackOfSliceForm : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  ∀ ω : LogForms k C.R C.boundary, IsChartGenerator C ω → ω V = 0 →
  ∃ ωH : LogForms k (SliceRing C hc) (sliceBoundary C hc), IsSliceRestriction C hc ω ωH ∧ ωH ≠ 0 ∧ IsIntegrableLogForm ωH ∧
  ∃ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ ∧
  ∃ lam : ChartCompletion C, IsUnit lam ∧ lam - 1 ∈ Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)} ∧
    ∀ (m : ℕ) (a : Fin m → ChartCompletion C) (W : Fin m → logDerivations k C.R C.boundary) (Wh : Fin m → Derivation k (ChartCompletion C) (ChartCompletion C)),
      (∀ i, IsDerivationExtension cmp.toRingHom (W i : Derivation k C.R C.R) (Wh i)) →
      ∀ WH : logDerivations k (SliceRing C hc) (sliceBoundary C hc),
        (∀ z, (∑ i, a i • Wh i) (ψ z) = ψ ((WH : Derivation k (SliceRing C hc) (SliceRing C hc)) z)) →
        ∑ i, a i * cmp (ω (W i)) = lam * ψ (ωH WH)

def SliceValueIdealsAgree : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  ∀ ω : LogForms k C.R C.boundary, IsChartGenerator C ω → ω V = 0 →
  ∀ ωH : LogForms k (SliceRing C hc) (sliceBoundary C hc), IsSliceRestriction C hc ω ωH →
  ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ →
    Ideal.map cmp (valueIdeal ω) = Ideal.map ψ (valueIdeal ωH) ∧
    Ideal.map cmp (valueIdeal ω ⊔ differentialValueIdeal ω) = Ideal.map ψ (valueIdeal ωH ⊔ differentialValueIdeal ωH) ∧
    valueIdeal ωH = Ideal.map (Ideal.Quotient.mk _) (valueIdeal ω) ∧
    valueIdeal ωH ⊔ differentialValueIdeal ωH = Ideal.map (Ideal.Quotient.mk _) (valueIdeal ω ⊔ differentialValueIdeal ω) ∧
    NoCommonFactor ωH

def BadLocusRestrictsToSlice : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  ∀ ω : LogForms k C.R C.boundary, IsChartGenerator C ω → ω V = 0 →
  ∀ ωH : LogForms k (SliceRing C hc) (sliceBoundary C hc), IsSliceRestriction C hc ω ωH →
  ∀ (QQ : PrimeSpectrum C.R), C.freeParam ⟨0, hc⟩ ∈ QQ.asIdeal →
  ∀ QH : PrimeSpectrum (SliceRing C hc), QH.asIdeal.comap (Ideal.Quotient.mk _) = QQ.asIdeal →
    (QQ ∈ badLocus (valueIdeal ω) (valueIdeal ω ⊔ differentialValueIdeal ω) (∏ b, C.boundary b) ↔
      QH ∈ badLocus (valueIdeal ωH) (valueIdeal ωH ⊔ differentialValueIdeal ωH) (∏ b, sliceBoundary C hc b))

end LemmaSProof

def powerSeriesMaximalIdeal (V κ : Type*) [Field κ] : Ideal (MvPowerSeries V κ) := Ideal.span (Set.range MvPowerSeries.X)

open Classical in

def IsPowerSeriesLogFrame (k : Type*) [Field k] {V κ : Type*} [Field κ] [Algebra k κ] (B : Set V) {d : ℕ} (tt : Fin d → κ)
    (δ : V ⊕ Fin d → Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) : Prop :=
  (∀ v v', δ (.inl v) (MvPowerSeries.X v') =
      if v = v' then (if v ∈ B then MvPowerSeries.X v else 1) else 0) ∧
  (∀ v j, δ (.inl v) (MvPowerSeries.C (tt j)) = 0) ∧
  (∀ j v, δ (.inr j) (MvPowerSeries.X v) = 0) ∧
  (∀ j j', δ (.inr j) (MvPowerSeries.C (tt j')) = if j = j' then 1 else 0)

def IsPullbackFrameComponents {k : Type*} [Field k] {V₁ V₂ κ₁ κ₂ : Type*} [Field κ₁] [Field κ₂] [Algebra k κ₁] [Algebra k κ₂]
    (B₁ : Set V₁) {d₁ : ℕ} (tt₁ : Fin d₁ → κ₁) (be : MvPowerSeries V₁ κ₁ →ₐ[k] MvPowerSeries V₂ κ₂)
    (W : Derivation k (MvPowerSeries V₂ κ₂) (MvPowerSeries V₂ κ₂)) (g : V₁ ⊕ Fin d₁ → MvPowerSeries V₂ κ₂) : Prop :=
  (∀ v, v ∈ B₁ → be (MvPowerSeries.X v) * g (.inl v) = W (be (MvPowerSeries.X v))) ∧
  (∀ v, v ∉ B₁ → g (.inl v) = W (be (MvPowerSeries.X v))) ∧
  ∀ j, g (.inr j) = W (be (MvPowerSeries.C (tt₁ j)))

def PullbackCommutesWithExteriorDerivative : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (κ₁ κ₂ : Type u) [Field κ₁] [Field κ₂] [Algebra k κ₁] [Algebra k κ₂]
    (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] (B₁ : Set V₁) (B₂ : Set V₂) (d₁ d₂ : ℕ) (tt₁ : Fin d₁ → κ₁)
    (tt₂ : Fin d₂ → κ₂),
    AlgebraicIndependent k tt₁ → FiniteDimensional (IntermediateField.adjoin k (Set.range tt₁)) κ₁ →
    AlgebraicIndependent k tt₂ → FiniteDimensional (IntermediateField.adjoin k (Set.range tt₂)) κ₂ →
  ∀ δ : V₁ ⊕ Fin d₁ → Derivation k (MvPowerSeries V₁ κ₁) (MvPowerSeries V₁ κ₁), IsPowerSeriesLogFrame k B₁ tt₁ δ →
  ∀ be : MvPowerSeries V₁ κ₁ →ₐ[k] MvPowerSeries V₂ κ₂,
    (∀ N : ℕ, ∃ M : ℕ, ∀ f ∈ powerSeriesMaximalIdeal V₁ κ₁ ^ M, be f ∈ powerSeriesMaximalIdeal V₂ κ₂ ^ N) →
    (∀ v ∈ B₁, ∃ (w : MvPowerSeries V₂ κ₂) (b : V₂ → ℕ), IsUnit w ∧ (∀ v', v' ∉ B₂ → b v' = 0) ∧
      be (MvPowerSeries.X v) = w * ∏ v', MvPowerSeries.X v' ^ b v') →
  ∀ W W' W'' : logDerivations k (MvPowerSeries V₂ κ₂) (fun v : B₂ => (MvPowerSeries.X (v : V₂) : MvPowerSeries V₂ κ₂)),
    (W'' : Derivation k (MvPowerSeries V₂ κ₂) (MvPowerSeries V₂ κ₂)) = ⁅(W : Derivation k (MvPowerSeries V₂ κ₂) (MvPowerSeries V₂ κ₂)), (W' : Derivation k (MvPowerSeries V₂ κ₂) (MvPowerSeries V₂ κ₂))⁆ →
  ∀ g g' g'' : V₁ ⊕ Fin d₁ → MvPowerSeries V₂ κ₂,
    IsPullbackFrameComponents B₁ tt₁ be (W : Derivation k (MvPowerSeries V₂ κ₂) (MvPowerSeries V₂ κ₂)) g →
    IsPullbackFrameComponents B₁ tt₁ be (W' : Derivation k (MvPowerSeries V₂ κ₂) (MvPowerSeries V₂ κ₂)) g' →
    IsPullbackFrameComponents B₁ tt₁ be (W'' : Derivation k (MvPowerSeries V₂ κ₂) (MvPowerSeries V₂ κ₂)) g'' →
    (∀ f, (W : Derivation k (MvPowerSeries V₂ κ₂) (MvPowerSeries V₂ κ₂)) (be f) = ∑ q, be (δ q f) * g q) ∧
    ∀ η : V₁ ⊕ Fin d₁ → MvPowerSeries V₁ κ₁,
      (W : Derivation k (MvPowerSeries V₂ κ₂) (MvPowerSeries V₂ κ₂)) (∑ q, be (η q) * g' q) - (W' : Derivation k (MvPowerSeries V₂ κ₂) (MvPowerSeries V₂ κ₂)) (∑ q, be (η q) * g q) -
          ∑ q, be (η q) * g'' q =
        ∑ q, ∑ q', be (δ q (η q')) * (g q * g' q' - g' q * g q')

section LemmaSSlice

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

variable {k Ω} in

def sliceParams {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) :
    Fin C.r ⊕ Fin D.numBoundary ⊕ {p : Fin C.c // p ≠ ⟨0, hc⟩} → SliceRing C hc
  | .inl i => Ideal.Quotient.mk _ (C.monomialParam i)
  | .inr (.inl i) => Ideal.Quotient.mk _ (C.boundaryParam i)
  | .inr (.inr p) => Ideal.Quotient.mk _ (C.freeParam p.1)

variable {k Ω} in

def IsCompletedAmbientMap {D : UniformizationData k Ω} {C : ChartData D} (cmp : C.R →ₐ[C.κ] ChartCompletion C) (epsh : ChartCompletion C →+* Ω) : Prop :=
  (∀ z, epsh (cmp z) = C.toAmbient z) ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ f ∈ chartCompletionMaximalIdeal C ^ N, ‖epsh f‖ < ε

variable {k Ω} in

def IsSlicedData (n : ℕ) {D : UniformizationData k Ω} {C : ChartData D} (hc : 0 < C.c) (ωH : LogForms k (SliceRing C hc) (sliceBoundary C hc))
    (ψ : SliceRing C hc →+* ChartCompletion C) (epsh : ChartCompletion C →+* Ω) (DH : UniformizationData k Ω) (aH : DH.A →ₐ[k] SliceRing C hc)
    (xH : Fin C.r → DH.A) (hr : DH.numBoundary = D.numBoundary) (sH : Fin DH.numBoundary → DH.A) : Prop :=
  DH.IsValidInAmbient (n - 1) ∧ Function.Injective aH ∧
  (∃ (_ : IsDomain (SliceRing C hc)) (haH : Function.Injective aH)
      (hk : ∀ c : k, ((fractionRingMapOfInjective aH.toRingHom haH).comp DH.φK.toRingHom) (algebraMap k DH.K c) =
        algebraMap k (FractionRing (SliceRing C hc)) c),
      IsSaturatedGenerator ((fractionRingMapOfInjective aH.toRingHom haH).comp DH.φK.toRingHom) hk DH.ω₀ ωH) ∧
  (∃ (_ : IsLocalRing (SliceRing C hc))
      (f : Localization.AtPrime ((IsLocalRing.maximalIdeal (SliceRing C hc)).comap aH.toRingHom) →+* SliceRing C hc),
      (∀ a, f (algebraMap DH.A _ a) = aH a) ∧ (letI := f.toAlgebra; Statement.IsHenselizationOf (Localization.AtPrime ((IsLocalRing.maximalIdeal (SliceRing C hc)).comap aH.toRingHom)) (SliceRing C hc))) ∧
  (∀ a, DH.ρ a = epsh (ψ (aH a))) ∧
  (∀ i, aH (xH i) = Ideal.Quotient.mk _ (C.monomialParam i)) ∧
  (∀ i, aH (sH i) = Ideal.Quotient.mk _ (C.boundaryParam (Fin.cast hr i))) ∧
  (∀ i, DH.boundary i = algebraMap DH.A DH.O (sH i)) ∧
  divisibleValueGroup DH.residueFieldAtCenter = divisibleValueGroup D.residueFieldAtCenter ∧
  ∀ z : Ω, ‖z‖ ≤ 1 → ∃ a ∈ relAlgClosure DH.residueFieldAtCenter, ‖z - a‖ < 1

def SliceIsHenselianWithSlicedData : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  ∀ ω : LogForms k C.R C.boundary, IsChartGenerator C ω → ω V = 0 →
  ∀ ωH : LogForms k (SliceRing C hc) (sliceBoundary C hc), IsSliceRestriction C hc ω ωH →
  ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ → ∀ epsh : ChartCompletion C →+* Ω, IsCompletedAmbientMap cmp epsh →
    IsHenselizationAtOrigin C.κ (SliceRing C hc) (sliceParams C hc) ∧
    ∃ (DH : UniformizationData k Ω) (aH : DH.A →ₐ[k] SliceRing C hc) (xH : Fin C.r → DH.A) (hr : DH.numBoundary = D.numBoundary)
      (sH : Fin DH.numBoundary → DH.A), IsSlicedData n hc ωH ψ epsh DH aH xH hr sH

variable {k Ω} in

noncomputable def slicedData (DH : UniformizationData k Ω) {r : ℕ} (xH : Fin r → DH.A) (Pos : Finset ℝ) (e : ℝ) : UniformizationData k Ω :=
  { DH with monomials := (haveI := Classical.decEq DH.A; Finset.univ.image xH), positiveValues := insert e Pos }

def IsAdicContinuous {V V' κ κ' : Type*} [Field κ] [Field κ'] (f : MvPowerSeries V κ →+* MvPowerSeries V' κ') : Prop :=
  ∀ N : ℕ, ∃ M : ℕ, ∀ g ∈ powerSeriesMaximalIdeal V κ ^ M, f g ∈ powerSeriesMaximalIdeal V' κ' ^ N

variable {k Ω} in

def IsAdicContinuousToAmbient {V κ : Type*} [Field κ] (f : MvPowerSeries V κ →+* Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ∈ powerSeriesMaximalIdeal V κ ^ N, ‖f g‖ < ε

def SlicedChartLiftsToCompletion : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  ∀ ω : LogForms k C.R C.boundary, IsChartGenerator C ω → ω V = 0 →
  ∀ ωH : LogForms k (SliceRing C hc) (sliceBoundary C hc), IsSliceRestriction C hc ω ωH →
  ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ → ∀ epsh : ChartCompletion C →+* Ω, IsCompletedAmbientMap cmp epsh →
  ∀ (DH : UniformizationData k Ω) (aH : DH.A →ₐ[k] SliceRing C hc) (xH : Fin C.r → DH.A) (hr : DH.numBoundary = D.numBoundary) (sH : Fin DH.numBoundary → DH.A),
    IsSlicedData n hc ωH ψ epsh DH aH xH hr sH →
  ∀ e : ℝ, e ∈ divisibleValueGroup D.residueFieldAtCenter → 0 < e → ‖epsh (MvPowerSeries.X (firstFreeParamIndex C hc))‖ < Real.exp (-e) →
  ∀ CH : ChartData (slicedData DH xH D.positiveValues e), CH.IsGoodChart →

    (∃! j : SliceRing C hc →+* CH.R, IsLocalHom j ∧ ∀ a, j (aH a) = CH.baseMap a) ∧
    (∀ j : SliceRing C hc →+* CH.R, IsLocalHom j → (∀ a, j (aH a) = CH.baseMap a) →
      Function.Injective j ∧ (∀ z, CH.toAmbient (j z) = epsh (ψ z)) ∧

      (∀ i, ∃ (w : CH.R) (b : Fin CH.r → ℕ), IsUnit w ∧ b ≠ 0 ∧ j (Ideal.Quotient.mk _ (C.monomialParam i)) = w * CH.monomial b) ∧
      (∀ i : Fin DH.numBoundary, ∃ (w : CH.R) (bp bm : Fin CH.r → ℕ), IsUnit w ∧
        j (Ideal.Quotient.mk _ (C.boundaryParam (Fin.cast hr i))) * CH.monomial bm = w * CH.monomial bp * CH.boundaryParam i)) ∧
    (∃ be : Fin CH.r → ℕ, (∀ i, 1 ≤ be i) ∧ addValReal (CH.toAmbient (CH.monomial be)) = e) ∧

    ∀ (j : SliceRing C hc →+* CH.R), IsLocalHom j → (∀ a, j (aH a) = CH.baseMap a) →
    ∀ (be : Fin CH.r → ℕ), addValReal (CH.toAmbient (CH.monomial be)) = e →
    ∀ cmpH : CH.R →ₐ[CH.κ] ChartCompletion CH, IsChartCompletionMap CH cmpH →
    ∀ incl : ChartCompletion CH →+* MvPowerSeries (Option (ParamIndex CH)) CH.κ,
      (∀ v, incl (MvPowerSeries.X v) = MvPowerSeries.X (some v)) → (∀ a, incl (MvPowerSeries.C a) = MvPowerSeries.C a) →
      (∃! βb : ChartCompletion C →+* MvPowerSeries (Option (ParamIndex CH)) CH.κ, IsAdicContinuous βb ∧
        (∀ z, βb (ψ z) = incl (cmpH (j z))) ∧
        βb (MvPowerSeries.X (firstFreeParamIndex C hc)) = incl (cmpH (CH.monomial be)) * MvPowerSeries.X none) ∧
      ∃! epsb : MvPowerSeries (Option (ParamIndex CH)) CH.κ →+* Ω, IsAdicContinuousToAmbient epsb ∧
        (∀ z, epsb (incl (cmpH z)) = CH.toAmbient z) ∧
        epsb (MvPowerSeries.X none) = epsh (MvPowerSeries.X (firstFreeParamIndex C hc)) / CH.toAmbient (CH.monomial be) ∧
        (∀ f, ‖epsb f‖ < 1 ↔ f ∈ powerSeriesMaximalIdeal (Option (ParamIndex CH)) CH.κ) ∧
        ∀ βb : ChartCompletion C →+* MvPowerSeries (Option (ParamIndex CH)) CH.κ, IsAdicContinuous βb →
          (∀ z, βb (ψ z) = incl (cmpH (j z))) →
          βb (MvPowerSeries.X (firstFreeParamIndex C hc)) = incl (cmpH (CH.monomial be)) * MvPowerSeries.X none →
          ∀ f, epsb (βb f) = epsh f

variable {k Ω} in

noncomputable def truncatedFlowRetraction {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary) (N : ℕ)
    (f : C.R) : C.R :=
  ∑ j ∈ Finset.range (N + 1), ((Nat.factorial j : k))⁻¹ • ((-C.freeParam ⟨0, hc⟩) ^ j * (⇑(V : Derivation k C.R C.R))^[j] f)

def TruncatedFlowApproximation : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  ∀ N : ℕ,
    (∃! ψN : SliceRing C hc →ₐ[k] C.R,
      (∀ j, ψN (Ideal.Quotient.mk _ (algebraMap C.κ C.R (C.transcendenceBasis j))) = truncatedFlowRetraction C hc V N (algebraMap C.κ C.R (C.transcendenceBasis j))) ∧
      (∀ v, v ≠ firstFreeParamIndex C hc → ψN (Ideal.Quotient.mk _ (C.params v)) = truncatedFlowRetraction C hc V N (C.params v)) ∧
      ∀ h, Ideal.Quotient.mk _ (ψN h) = h) ∧
    ∀ ψN : SliceRing C hc →ₐ[k] C.R, (∀ h, Ideal.Quotient.mk _ (ψN h) = h) →
      (∀ j, ψN (Ideal.Quotient.mk _ (algebraMap C.κ C.R (C.transcendenceBasis j))) = truncatedFlowRetraction C hc V N (algebraMap C.κ C.R (C.transcendenceBasis j))) →
      (∀ v, v ≠ firstFreeParamIndex C hc → ψN (Ideal.Quotient.mk _ (C.params v)) = truncatedFlowRetraction C hc V N (C.params v)) →
      ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ →
        ∀ h, cmp (ψN h) - ψ h ∈ Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)} ^ (N + 1)

def NewtonRootsInSlicedCompletion : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  ∀ ω : LogForms k C.R C.boundary, IsChartGenerator C ω → ω V = 0 →
  ∀ ωH : LogForms k (SliceRing C hc) (sliceBoundary C hc), IsSliceRestriction C hc ω ωH →
  ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ → ∀ epsh : ChartCompletion C →+* Ω, IsCompletedAmbientMap cmp epsh →
  ∀ (DH : UniformizationData k Ω) (aH : DH.A →ₐ[k] SliceRing C hc) (xH : Fin C.r → DH.A) (hr : DH.numBoundary = D.numBoundary) (sH : Fin DH.numBoundary → DH.A),
    IsSlicedData n hc ωH ψ epsh DH aH xH hr sH →
  ∀ e : ℝ, e ∈ divisibleValueGroup D.residueFieldAtCenter → 0 < e → ‖epsh (MvPowerSeries.X (firstFreeParamIndex C hc))‖ < Real.exp (-e) →
  ∀ CH : ChartData (slicedData DH xH D.positiveValues e), CH.IsGoodChart →
  ∀ (L : ℕ) (el : Fin L → CH.R) (P : Fin L → MvPolynomial (Option (Fin L)) DH.A) (c : Fin L → Fin CH.r → ℕ),
    (∀ l, ∀ v ∈ (P l).vars, v = none ∨ ∃ j, v = some j ∧ j < l) →
    (∀ l, MvPolynomial.aeval (fun v => Option.elim v (el l) el) ((P l).map CH.baseMap.toRingHom) = 0) →
    (∀ l, ∃ w, IsUnit w ∧ MvPolynomial.aeval (fun v => Option.elim v (el l) el)
        ((MvPolynomial.pderiv none (P l)).map CH.baseMap.toRingHom) = w * CH.monomial (c l)) →
  ∀ (j : SliceRing C hc →+* CH.R), IsLocalHom j → (∀ a, j (aH a) = CH.baseMap a) →
  ∀ (be : Fin CH.r → ℕ), addValReal (CH.toAmbient (CH.monomial be)) = e →
  ∀ cmpH : CH.R →ₐ[CH.κ] ChartCompletion CH, IsChartCompletionMap CH cmpH →
  ∀ incl : ChartCompletion CH →+* MvPowerSeries (Option (ParamIndex CH)) CH.κ,
    (∀ v, incl (MvPowerSeries.X v) = MvPowerSeries.X (some v)) → (∀ a, incl (MvPowerSeries.C a) = MvPowerSeries.C a) →
  ∀ βb : ChartCompletion C →+* MvPowerSeries (Option (ParamIndex CH)) CH.κ, IsAdicContinuous βb → (∀ z, βb (ψ z) = incl (cmpH (j z))) →
    βb (MvPowerSeries.X (firstFreeParamIndex C hc)) = incl (cmpH (CH.monomial be)) * MvPowerSeries.X none →
  let piI : Ideal (MvPowerSeries (Option (ParamIndex CH)) CH.κ) := Ideal.span {incl (cmpH (∏ i, CH.monomialParam i))}
  let a : Fin L → ℕ := fun l => 2 * ∑ l' ∈ Finset.univ.filter (· ≤ l), ∑ i, c l' i
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ψN : SliceRing C hc →ₐ[k] C.R, (∀ h, Ideal.Quotient.mk _ (ψN h) = h) →
      (∀ j', ψN (Ideal.Quotient.mk _ (algebraMap C.κ C.R (C.transcendenceBasis j'))) =
        truncatedFlowRetraction C hc V N (algebraMap C.κ C.R (C.transcendenceBasis j'))) →
      (∀ v, v ≠ firstFreeParamIndex C hc → ψN (Ideal.Quotient.mk _ (C.params v)) = truncatedFlowRetraction C hc V N (C.params v)) →
    let cf : DH.A →+* MvPowerSeries (Option (ParamIndex CH)) CH.κ :=
      βb.comp ((cmp.toRingHom.comp ψN.toRingHom).comp aH.toRingHom)
    ∃ et : Fin L → MvPowerSeries (Option (ParamIndex CH)) CH.κ, ∀ l,
      et l - incl (cmpH (el l)) ∈ piI ^ (N + 1 - a l) ∧
      MvPolynomial.aeval (fun v => Option.elim v (et l) et) ((P l).map cf) = 0 ∧
      (∃ w, IsUnit w ∧ MvPolynomial.aeval (fun v => Option.elim v (et l) et) ((MvPolynomial.pderiv none (P l)).map cf) =
        w * incl (cmpH (CH.monomial (c l)))) ∧
      ∀ y', y' - incl (cmpH (el l)) ∈ Ideal.span {incl (cmpH (CH.monomial (c l)))} * powerSeriesMaximalIdeal (Option (ParamIndex CH)) CH.κ →
        MvPolynomial.aeval (fun v => Option.elim v y' et) ((P l).map cf) = 0 → y' = et l

def NewChartFromSlicedCompletion : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypotheses n C hc V cmp Vh →
  ∀ ω : LogForms k C.R C.boundary, IsChartGenerator C ω → ω V = 0 →
  ∀ ωH : LogForms k (SliceRing C hc) (sliceBoundary C hc), IsSliceRestriction C hc ω ωH →
  ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ → ∀ epsh : ChartCompletion C →+* Ω, IsCompletedAmbientMap cmp epsh →
  ∀ (DH : UniformizationData k Ω) (aH : DH.A →ₐ[k] SliceRing C hc) (xH : Fin C.r → DH.A) (hr : DH.numBoundary = D.numBoundary) (sH : Fin DH.numBoundary → DH.A),
    IsSlicedData n hc ωH ψ epsh DH aH xH hr sH →
  ∀ e : ℝ, e ∈ divisibleValueGroup D.residueFieldAtCenter → 0 < e → ‖epsh (MvPowerSeries.X (firstFreeParamIndex C hc))‖ < Real.exp (-e) →
  ∀ CH : ChartData (slicedData DH xH D.positiveValues e), CH.IsGoodChart →
  ∀ (j : SliceRing C hc →+* CH.R), IsLocalHom j → (∀ a, j (aH a) = CH.baseMap a) →
  ∀ (be : Fin CH.r → ℕ), addValReal (CH.toAmbient (CH.monomial be)) = e →
  ∀ cmpH : CH.R →ₐ[CH.κ] ChartCompletion CH, IsChartCompletionMap CH cmpH →
  ∀ incl : ChartCompletion CH →+* MvPowerSeries (Option (ParamIndex CH)) CH.κ,
    (∀ v, incl (MvPowerSeries.X v) = MvPowerSeries.X (some v)) → (∀ a, incl (MvPowerSeries.C a) = MvPowerSeries.C a) →
  ∀ βb : ChartCompletion C →+* MvPowerSeries (Option (ParamIndex CH)) CH.κ, IsAdicContinuous βb → (∀ z, βb (ψ z) = incl (cmpH (j z))) →
    βb (MvPowerSeries.X (firstFreeParamIndex C hc)) = incl (cmpH (CH.monomial be)) * MvPowerSeries.X none →
  ∀ epsb : MvPowerSeries (Option (ParamIndex CH)) CH.κ →+* Ω, IsAdicContinuousToAmbient epsb → (∀ f, epsb (βb f) = epsh f) →
    (∀ z, epsb (incl (cmpH z)) = CH.toAmbient z) →
    Function.Injective (βb.comp cmp.toRingHom) ∧
    ∃ (C' : ChartData D) (ι' : C'.R →+* MvPowerSeries (Option (ParamIndex CH)) CH.κ) (j' : C.R →ₐ[k] C'.R),
      C'.IsGoodChart ∧ Function.Injective ι' ∧ Function.Injective j' ∧
      (∀ z, ι' (j' z) = βb (cmp z)) ∧ (∀ a, j' (C.baseMap a) = C'.baseMap a) ∧ (∀ z, C'.toAmbient z = epsb (ι' z)) ∧
      (∀ z, C'.toAmbient (j' z) = C.toAmbient z) ∧
      (∀ (f : MvPowerSeries (Option (ParamIndex CH)) CH.κ) (N : ℕ),
        ∃ z : C'.R, f - ι' z ∈ powerSeriesMaximalIdeal (Option (ParamIndex CH)) CH.κ ^ N) ∧
      ∀ z : C'.R, ¬ IsUnit z → ι' z ∈ powerSeriesMaximalIdeal (Option (ParamIndex CH)) CH.κ

end LemmaSSlice

end

end Foliation.CodimOne.Local
