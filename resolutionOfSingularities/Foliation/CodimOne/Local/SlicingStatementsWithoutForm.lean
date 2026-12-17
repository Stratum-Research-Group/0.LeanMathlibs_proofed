import Foliation.CodimOne.Local.SlicingStatements

universe u

namespace Foliation.CodimOne.Local

noncomputable section

open PowerSeries Statement Local Curves.Local.Derivations IsLocalRing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

variable {k Ω} in

def IsValidInAmbientWithoutForm (D : UniformizationData k Ω) (n : ℕ) : Prop :=
  (⊤ : IntermediateField k D.K).FG ∧ Algebra.trdeg k D.K = n ∧ 1 ≤ n ∧ Algebra.FiniteType k D.A ∧
  (letI := D.φK.toRingHom.toAlgebra; FiniteDimensional D.K (FractionRing D.A)) ∧
  IsRegularLocalRing D.O ∧ IsPartOfRegularSystem D.boundary ∧ RingHom.ker D.ρ = D.supportPrime ∧ (∀ a, ‖D.ρ a‖ ≤ 1) ∧
  (∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) ∧ (∃ a ∈ D.residueFieldAtCenter, a ≠ 0 ∧ ‖a‖ ≠ 1) ∧ IsAlgClosed Ω ∧ CompleteSpace Ω ∧
  (∀ a ∈ D.monomials, a ∉ D.supportPrime) ∧ ∀ γ ∈ D.positiveValues, γ ∈ divisibleValueGroup D.residueFieldAtCenter ∧ 0 < γ

variable {k Ω} in

theorem isValidInAmbientWithoutForm_of_isValidInAmbient (D : UniformizationData k Ω) (n : ℕ) (h : D.IsValidInAmbient n) : IsValidInAmbientWithoutForm D n :=
  ⟨h.isCodimOneFoliationData.1, h.isCodimOneFoliationData.2.1, h.isCodimOneFoliationData.2.2.1, h.finiteType, h.finiteDimensional, h.isRegularLocalRing, h.isPartOfRegularSystem, h.kerρ, h.norm_le_one, h.norm_algebraMap_eq_one, h.exists_norm_ne_one, h.isAlgClosed,
    h.completeSpace, h.monomials_not_mem_supportPrime, h.positiveValues_mem_divisibleValueGroup⟩

variable {k Ω} in

structure SlicingHypothesesWithoutForm (n : ℕ) {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary) : Prop where
  isValidInAmbientWithoutForm : IsValidInAmbientWithoutForm D n
  isSetup : IsCompletedAlgClosureSetup D.residueFieldAtCenter
  isChart : C.IsChart
  hasValueLatticeBasis : C.HasValueLatticeBasis
  hasTriangularPresentation : C.HasTriangularPresentation
  isIndEtaleAtCenter : C.IsIndEtaleAtCenter
  derivation_firstFreeParam_eq_one : (V : Derivation k C.R C.R) (C.freeParam ⟨0, hc⟩) = 1

variable {k Ω} in

theorem slicingHypothesesWithoutForm_of_slicingHypotheses (n : ℕ) {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (h : SlicingHypotheses n C hc V) : SlicingHypothesesWithoutForm n C hc V :=
  ⟨isValidInAmbientWithoutForm_of_isValidInAmbient D n h.isValid.1, h.isValid.2, h.isChart, h.hasValueLatticeBasis, h.hasTriangularPresentation, h.isIndEtaleAtCenter, h.derivation_firstFreeParam_eq_one⟩

variable {k Ω} in

def SlicingCompletionHypothesesWithoutForm (n : ℕ) {D : UniformizationData k Ω} (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) : Prop :=
  SlicingHypothesesWithoutForm n C hc V ∧ IsChartCompletionMap C cmp ∧ IsDerivationExtension cmp.toRingHom (V : Derivation k C.R C.R) Vh

def FlowRetractionOntoDerivationKernelWithoutForm : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
  let Φ := flowRetraction Vh (firstFreeParamIndex C hc)
  (∀ f g, Φ (f + g) = Φ f + Φ g) ∧ (∀ f g, Φ (f * g) = Φ f * Φ g) ∧ Φ 1 = 1 ∧
  (∀ (N : ℕ) f, f ∈ chartCompletionMaximalIdeal C ^ N → Φ f ∈ chartCompletionMaximalIdeal C ^ N) ∧
  (∀ f, Vh (Φ f) = 0) ∧ (∀ f, Φ f - f ∈ Ideal.span {MvPowerSeries.X (firstFreeParamIndex C hc)}) ∧
  (∀ f, Vh f = 0 → Φ f = f) ∧ (∀ f, Φ f = 0 ↔ f ∈ Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)}) ∧
  (∀ z : C.R, Φ (cmp z) = 0 ↔ z ∈ Ideal.span {C.freeParam ⟨0, hc⟩}) ∧
  ∀ f, Vh f = 0 → ∀ N : ℕ, ∃ z : C.R, Φ (cmp z) - f ∈ chartCompletionMaximalIdeal C ^ N

def TaylorExpansionAlongFlowWithoutForm : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
  let Φ := flowRetraction Vh (firstFreeParamIndex C hc)
  let u1 : ChartCompletion C := MvPowerSeries.X (firstFreeParamIndex C hc)
  (∀ f (N : ℕ), f - ∑ j ∈ Finset.range N,
      algebraMap C.κ (ChartCompletion C) ((Nat.factorial j : C.κ))⁻¹ * Φ ((⇑Vh)^[j] f) * u1 ^ j ∈ Ideal.span {u1} ^ N) ∧
  (∀ a : ℕ → ChartCompletion C, (∀ j, Vh (a j) = 0) → (∀ N : ℕ, ∑ j ∈ Finset.range N, a j * u1 ^ j ∈ Ideal.span {u1} ^ N) →
    ∀ j, a j = 0) ∧
  Vh u1 = 1

def FlowRetractionBoundaryUnitMultipleWithoutForm : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
  ∀ v : ParamIndex C, (v.isLeft ∨ ∃ i, v = .inr (.inl i)) →
    ∃ w : ChartCompletion C, IsUnit w ∧ w - 1 ∈ Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)} ∧
      flowRetraction Vh (firstFreeParamIndex C hc) (MvPowerSeries.X v) = w * MvPowerSeries.X v

def PullbackCommutesWithExteriorDerivative' : Prop := PullbackCommutesWithExteriorDerivative.{u}

def SliceIsHenselianAtOrigin : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
    IsHenselizationAtOrigin C.κ (SliceRing C hc) (sliceParams C hc)

def SliceValueGroupAndResidueAgree : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
  ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ → ∀ epsh : ChartCompletion C →+* Ω, IsCompletedAmbientMap cmp epsh →
    let KH : IntermediateField k Ω := IntermediateField.adjoin k (Set.range (epsh.comp ψ))
    (∀ z, ‖epsh (ψ z)‖ ≤ 1) ∧ (∃ a ∈ KH, a ≠ 0 ∧ ‖a‖ ≠ 1) ∧
    divisibleValueGroup KH = divisibleValueGroup D.residueFieldAtCenter ∧
    ∀ z : Ω, ‖z‖ ≤ 1 → ∃ a ∈ relAlgClosure KH, ‖z - a‖ < 1

variable {k Ω} in

def IsSlicedDataWithoutForm (n : ℕ) {D : UniformizationData k Ω} {C : ChartData D} (hc : 0 < C.c)
    (ψ : SliceRing C hc →+* ChartCompletion C) (epsh : ChartCompletion C →+* Ω) (DH : UniformizationData k Ω) (aH : DH.A →ₐ[k] SliceRing C hc)
    (xH : Fin C.r → DH.A) (hr : DH.numBoundary = D.numBoundary) (sH : Fin DH.numBoundary → DH.A) : Prop :=
  IsValidInAmbientWithoutForm DH (n - 1) ∧ Function.Injective aH ∧
  (∃ (_ : IsLocalRing (SliceRing C hc))
      (f : Localization.AtPrime ((IsLocalRing.maximalIdeal (SliceRing C hc)).comap aH.toRingHom) →+* SliceRing C hc),
      (∀ a, f (algebraMap DH.A _ a) = aH a) ∧ (letI := f.toAlgebra; Statement.IsHenselizationOf (Localization.AtPrime ((IsLocalRing.maximalIdeal (SliceRing C hc)).comap aH.toRingHom)) (SliceRing C hc))) ∧
  (∀ a, DH.ρ a = epsh (ψ (aH a))) ∧
  (∀ i, aH (xH i) = Ideal.Quotient.mk _ (C.monomialParam i)) ∧
  (∀ i, aH (sH i) = Ideal.Quotient.mk _ (C.boundaryParam (Fin.cast hr i))) ∧
  (∀ i, DH.boundary i = algebraMap DH.A DH.O (sH i)) ∧
  divisibleValueGroup DH.residueFieldAtCenter = divisibleValueGroup D.residueFieldAtCenter ∧
  ∀ z : Ω, ‖z‖ ≤ 1 → ∃ a ∈ relAlgClosure DH.residueFieldAtCenter, ‖z - a‖ < 1

def SlicedChartLiftsToCompletionWithoutForm : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
  ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ → ∀ epsh : ChartCompletion C →+* Ω, IsCompletedAmbientMap cmp epsh →
  ∀ (DH : UniformizationData k Ω) (aH : DH.A →ₐ[k] SliceRing C hc) (xH : Fin C.r → DH.A) (hr : DH.numBoundary = D.numBoundary) (sH : Fin DH.numBoundary → DH.A),
    IsSlicedDataWithoutForm n hc ψ epsh DH aH xH hr sH →
  ∀ e : ℝ, e ∈ divisibleValueGroup D.residueFieldAtCenter → 0 < e → ‖epsh (MvPowerSeries.X (firstFreeParamIndex C hc))‖ < Real.exp (-e) →
  ∀ CH : ChartData (slicedData DH xH D.positiveValues e), (CH.IsChart ∧ CH.HasValueLatticeBasis ∧ CH.HasTriangularPresentation ∧ CH.IsIndEtaleAtCenter) →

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

def TruncatedFlowApproximationWithoutForm : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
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

def NewtonRootsInSlicedCompletionWithoutForm : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
  ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ → ∀ epsh : ChartCompletion C →+* Ω, IsCompletedAmbientMap cmp epsh →
  ∀ (DH : UniformizationData k Ω) (aH : DH.A →ₐ[k] SliceRing C hc) (xH : Fin C.r → DH.A) (hr : DH.numBoundary = D.numBoundary) (sH : Fin DH.numBoundary → DH.A),
    IsSlicedDataWithoutForm n hc ψ epsh DH aH xH hr sH →
  ∀ e : ℝ, e ∈ divisibleValueGroup D.residueFieldAtCenter → 0 < e → ‖epsh (MvPowerSeries.X (firstFreeParamIndex C hc))‖ < Real.exp (-e) →
  ∀ CH : ChartData (slicedData DH xH D.positiveValues e), (CH.IsChart ∧ CH.HasValueLatticeBasis ∧ CH.HasTriangularPresentation ∧ CH.IsIndEtaleAtCenter) →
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

def NewChartFromSlicedCompletionWithoutForm : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
  ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ → ∀ epsh : ChartCompletion C →+* Ω, IsCompletedAmbientMap cmp epsh →
  ∀ (DH : UniformizationData k Ω) (aH : DH.A →ₐ[k] SliceRing C hc) (xH : Fin C.r → DH.A) (hr : DH.numBoundary = D.numBoundary) (sH : Fin DH.numBoundary → DH.A),
    IsSlicedDataWithoutForm n hc ψ epsh DH aH xH hr sH →
  ∀ e : ℝ, e ∈ divisibleValueGroup D.residueFieldAtCenter → 0 < e → ‖epsh (MvPowerSeries.X (firstFreeParamIndex C hc))‖ < Real.exp (-e) →
  ∀ CH : ChartData (slicedData DH xH D.positiveValues e), (CH.IsChart ∧ CH.HasValueLatticeBasis ∧ CH.HasTriangularPresentation ∧ CH.IsIndEtaleAtCenter) →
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
      C'.IsChart ∧ Function.Injective ι' ∧ Function.Injective j' ∧

      (∃ hrr : C'.r = CH.r,
        (∀ i, ∃ w : MvPowerSeries (Option (ParamIndex CH)) CH.κ, IsUnit w ∧ ι' (C'.monomialParam i) = w * MvPowerSeries.X (some (Sum.inl (Fin.cast hrr i) : ParamIndex CH))) ∧
        ∀ i : Fin D.numBoundary, ∃ w : MvPowerSeries (Option (ParamIndex CH)) CH.κ, IsUnit w ∧
          ι' (C'.boundaryParam i) = w * MvPowerSeries.X (some (Sum.inr (Sum.inl (Fin.cast hr.symm i)) : ParamIndex CH))) ∧
      (∀ z, ι' (j' z) = βb (cmp z)) ∧ (∀ a, j' (C.baseMap a) = C'.baseMap a) ∧ (∀ z, C'.toAmbient z = epsb (ι' z)) ∧
      (∀ z, C'.toAmbient (j' z) = C.toAmbient z) ∧
      (∀ (f : MvPowerSeries (Option (ParamIndex CH)) CH.κ) (N : ℕ),
        ∃ z : C'.R, f - ι' z ∈ powerSeriesMaximalIdeal (Option (ParamIndex CH)) CH.κ ^ N) ∧
      ∀ z : C'.R, ¬ IsUnit z → ι' z ∈ powerSeriesMaximalIdeal (Option (ParamIndex CH)) CH.κ

def NewChartConditionsFromSlicedCompletion : Prop :=
  ∀ (n : ℕ) (D : UniformizationData k Ω) (C : ChartData D) (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (cmp : C.R →ₐ[C.κ] ChartCompletion C) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)), SlicingCompletionHypothesesWithoutForm n C hc V cmp Vh →
  ∀ ψ : SliceRing C hc →+* ChartCompletion C, IsFlowRetractionOnSlice hc cmp Vh ψ → ∀ epsh : ChartCompletion C →+* Ω, IsCompletedAmbientMap cmp epsh →
  ∀ (DH : UniformizationData k Ω) (aH : DH.A →ₐ[k] SliceRing C hc) (xH : Fin C.r → DH.A) (hr : DH.numBoundary = D.numBoundary) (sH : Fin DH.numBoundary → DH.A),
    IsSlicedDataWithoutForm n hc ψ epsh DH aH xH hr sH →
  ∀ e : ℝ, e ∈ divisibleValueGroup D.residueFieldAtCenter → 0 < e → ‖epsh (MvPowerSeries.X (firstFreeParamIndex C hc))‖ < Real.exp (-e) →
  ∀ CH : ChartData (slicedData DH xH D.positiveValues e), (CH.IsChart ∧ CH.HasValueLatticeBasis ∧ CH.HasTriangularPresentation ∧ CH.IsIndEtaleAtCenter) →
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
      (C'.IsChart ∧ C'.HasValueLatticeBasis ∧ C'.HasTriangularPresentation ∧ C'.IsIndEtaleAtCenter) ∧ Function.Injective ι' ∧ Function.Injective j' ∧

      (∃ hrr : C'.r = CH.r,
        (∀ i, ∃ w : MvPowerSeries (Option (ParamIndex CH)) CH.κ, IsUnit w ∧ ι' (C'.monomialParam i) = w * MvPowerSeries.X (some (Sum.inl (Fin.cast hrr i) : ParamIndex CH))) ∧
        ∀ i : Fin D.numBoundary, ∃ w : MvPowerSeries (Option (ParamIndex CH)) CH.κ, IsUnit w ∧
          ι' (C'.boundaryParam i) = w * MvPowerSeries.X (some (Sum.inr (Sum.inl (Fin.cast hr.symm i)) : ParamIndex CH))) ∧
      (∀ z, ι' (j' z) = βb (cmp z)) ∧ (∀ a, j' (C.baseMap a) = C'.baseMap a) ∧ (∀ z, C'.toAmbient z = epsb (ι' z)) ∧
      (∀ z, C'.toAmbient (j' z) = C.toAmbient z) ∧
      (∀ (f : MvPowerSeries (Option (ParamIndex CH)) CH.κ) (N : ℕ),
        ∃ z : C'.R, f - ι' z ∈ powerSeriesMaximalIdeal (Option (ParamIndex CH)) CH.κ ^ N) ∧
      ∀ z : C'.R, ¬ IsUnit z → ι' z ∈ powerSeriesMaximalIdeal (Option (ParamIndex CH)) CH.κ

end

end Foliation.CodimOne.Local
