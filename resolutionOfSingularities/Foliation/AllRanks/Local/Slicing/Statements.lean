import Foliation.AllRanks.Local.Slicing.Defs

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def HomogeneousDerivationMonomialFactor : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E), D.IsValidWithoutDensity n ρ →
  ∀ (al : Fin D.numBoundary → ℤ) (X : Derivation k E E), IsHomogeneousDerivation D al X →
    ∃ X₀ : Derivation k E E, X = laurentMonomial D.n al • X₀ ∧ (∀ f ∈ D.K, X₀ f ∈ D.K) ∧
      ∀ β : Fin D.numBoundary → ℤ, X₀ (laurentMonomial D.n β) / laurentMonomial D.n β ∈ D.K

def SecondGradingExists : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c) (A1 : Subalgebra k E),
    SlicingHypotheses n ρ D C X al cg p0 → ChartPresentationFacts C A1 →
    ∃ (M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)) (N1 : ℕ) (ep : Fin C.r ⊕ Fin D.numBoundary → E), SecondGradingData C ep M1 N1

def KummerUnitsLieInChart : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c) (A1 : Subalgebra k E),
    SlicingHypotheses n ρ D C X al cg p0 → ChartPresentationFacts C A1 →
  ∀ (M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)) (N1 : ℕ) (ep : Fin C.r ⊕ Fin D.numBoundary → E), SecondGradingData C ep M1 N1 →
    ∃ C₂ : RationalChart D, IsFiniteResidueEnlargement C C₂ ∧ C₂.IsOfRationalType ∧ ∀ b, ep b ∈ C₂.R

def SliceHypothesesTransferToEnlargement : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c) (A1 : Subalgebra k E),
    SlicingHypotheses n ρ D C X al cg p0 → ChartPresentationFacts C A1 →
  ∀ (κ₂ : IntermediateField k E) (R₂ : Subalgebra k E) (hR : C.R ≤ R₂) (eps₂ : R₂ →ₐ[k] Ω),
    IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂) → (enlargeResidueField C κ₂ R₂ hR eps₂).IsOfRationalType →
      SlicingHypotheses n ρ D (enlargeResidueField C κ₂ R₂ hR eps₂) X al cg p0 ∧ ChartPresentationFacts (enlargeResidueField C κ₂ R₂ hR eps₂) A1 ∧
      chartIntersectBase (enlargeResidueField C κ₂ R₂ hR eps₂) = chartIntersectBase C ∧ (IsTowerChart C → IsTowerChart (enlargeResidueField C κ₂ R₂ hR eps₂)) ∧
      (IsFreeStronglyGoodAtCentreLocalization C → IsFreeStronglyGoodAtCentreLocalization (enlargeResidueField C κ₂ R₂ hR eps₂))

def ChartLocalIndEtaleOverScaledNormalization : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c) (A1 : Subalgebra k E),
    SlicingHypotheses n ρ D C X al cg p0 → ChartPresentationFacts C A1 →
  ∀ (M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)) (N1 : ℕ) (ep : Fin C.r ⊕ Fin D.numBoundary → E), SecondGradingData C ep M1 N1 →
    (∀ b, ep b ∈ C.R) → SecondGradingInChart C ep ∧ SecondGradingComparison C ep

def SliceEquationExists : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c) (A1 : Subalgebra k E),
    SlicingHypotheses n ρ D C X al cg p0 → ChartPresentationFacts C A1 →
  ∀ (M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)) (N1 : ℕ) (ep : Fin C.r ⊕ Fin D.numBoundary → E), SecondGradingData C ep M1 N1 →
    SecondGradingInChart C ep → SecondGradingComparison C ep →
    ∃ (k1 : E) (c1 : Fin C.r ⊕ Fin D.numBoundary → ℤ), SliceEquation C ep p0 k1 c1

def SliceFieldTruncatedFlow : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c) (A1 : Subalgebra k E),
    SlicingHypotheses n ρ D C X al cg p0 → ChartPresentationFacts C A1 →
  ∀ (M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)) (N1 : ℕ) (ep : Fin C.r ⊕ Fin D.numBoundary → E), SecondGradingData C ep M1 N1 →
    SecondGradingInChart C ep → SecondGradingComparison C ep →
  ∀ (k1 : E) (c1 : Fin C.r ⊕ Fin D.numBoundary → ℤ), SliceEquation C ep p0 k1 c1 →
    let ut := k1 * laurentMonomial (scaledBoundary C ep) c1
    let V : Derivation k E E := (X ut)⁻¹ • X
    let VVd : Derivation k E E := ut • V
    let X₀ : Derivation k E E := laurentMonomial D.n (-al) • X

    (IsUnitIn C.R (C.laurentMonomial (-cg) * X ut) ∧ V ∈ extendedFoliation D.K D.F ∧ IsLogDerivation C.R (chartBoundary C) V ∧ V ut = 1) ∧

    (X₀ ut / ut ∈ D.K ∧ X₀ ut ≠ 0 ∧ VVd = (ut / X₀ ut) • X₀ ∧ (∀ f ∈ D.K, VVd f ∈ D.K) ∧
      (∀ c z, IsHomogeneousForSecondGrading C ep c z → IsHomogeneousForSecondGrading C ep c (VVd z)) ∧ (∀ c z, IsHomogeneousForSecondGrading C ep c z → IsHomogeneousForSecondGrading C ep (c - c1) (V z)) ∧
      ∀ z ∈ scaledBoundaryNormalization C ep, V z ∈ scaledBoundaryNormalization C ep) ∧

    ((∀ (j : ℕ) (f : E), ut ^ j * (⇑V)^[j] f = fallingFactorialApply VVd j f) ∧
      (∀ (N : ℕ) (f : E), truncatedFlow V ut N f =
        ∑ j ∈ Finset.range (N + 1), (-1 : E) ^ j * fallingFactorialApply VVd j f / (Nat.factorial j : E)) ∧
      (∀ N, ∀ f ∈ D.K, truncatedFlow V ut N f ∈ D.K) ∧ (∀ N, ∀ f ∈ chartIntersectBase C, truncatedFlow V ut N f ∈ chartIntersectBase C) ∧
      (∀ N, ∀ f ∈ scaledBoundaryNormalization C ep, truncatedFlow V ut N f ∈ scaledBoundaryNormalization C ep) ∧
      ∀ N c z, IsHomogeneousForSecondGrading C ep c z → IsHomogeneousForSecondGrading C ep c (truncatedFlow V ut N z)) ∧

    ∀ cmp : C.R →+* ChartCompletion C, IsCompletionMap C cmp →
      (∃ Vh : Derivation k (ChartCompletion C) (ChartCompletion C), IsCompletionDerivationExtension C cmp V Vh ∧
        ∀ W : Derivation k (ChartCompletion C) (ChartCompletion C), IsCompletionDerivationExtension C cmp V W → W = Vh) ∧
      ∀ Vh : Derivation k (ChartCompletion C) (ChartCompletion C), IsCompletionDerivationExtension C cmp V Vh → ∀ uth : ChartCompletion C, IsCompletionImage C cmp ut uth →
        let Φ := completionFlow Vh uth

        ((∀ f g, Φ (f + g) = Φ f + Φ g) ∧ (∀ f g, Φ (f * g) = Φ f * Φ g) ∧ Φ 1 = 1 ∧
          (∀ (N : ℕ) f, f ∈ chartCompletionMaxIdeal C ^ N → Φ f ∈ chartCompletionMaxIdeal C ^ N) ∧
          (∀ f, Vh (Φ f) = 0) ∧ (∀ f, Φ f - f ∈ Ideal.span {uth}) ∧ (∀ f, Vh f = 0 → Φ f = f) ∧
          (∀ f, Φ f = 0 ↔ f ∈ Ideal.span {uth}) ∧
          (∀ z : C.R, Φ (cmp z) = 0 ↔ ∃ w ∈ C.R, (z : E) = ut * w) ∧
          ∀ f, Vh f = 0 → ∀ N : ℕ, ∃ z : C.R, Φ (cmp z) - f ∈ chartCompletionMaxIdeal C ^ N) ∧

        ((∀ f (N : ℕ), f - ∑ j ∈ Finset.range N,
            MvPowerSeries.C ((Nat.factorial j : C.κ))⁻¹ * Φ ((⇑Vh)^[j] f) * uth ^ j ∈ Ideal.span {uth} ^ N) ∧
          (∀ a : ℕ → ChartCompletion C, (∀ j, Vh (a j) = 0) →
            (∀ N : ℕ, ∑ j ∈ Finset.range N, a j * uth ^ j ∈ Ideal.span {uth} ^ N) → ∀ j, a j = 0) ∧
          Vh uth = 1) ∧

        (∀ v : ChartVars C, (v.isLeft ∨ ∃ i, v = .inr (.inl i)) →
          ∃ w : ChartCompletion C, IsUnit w ∧ w - 1 ∈ Ideal.span {uth} ∧ Φ (MvPowerSeries.X v) = w * MvPowerSeries.X v) ∧

        ∀ (N : ℕ) (z : C.R) (fh : ChartCompletion C), IsCompletionImage C cmp (truncatedFlow V ut N z) fh → fh - Φ (cmp z) ∈ Ideal.span {uth} ^ (N + 1)

def SliceProperties : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  (∃ (EH : Type u) (_ : Field EH) (_ : Algebra k EH) (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH) ∧
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →

    (Nonempty (IsRegularLocalRing (P.sliceScaledNormalization jH)) ∧
      (∀ w ∈ P.sliceScaledNormalization jH, ∃ (s : Finset (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)) (f : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → EH),
        (∀ c ∈ s, f c ∈ P.sliceField jH ∧ f c * laurentMonomial (P.sliceScaledBoundary jH) c ∈ P.sliceScaledNormalization jH) ∧ w = ∑ c ∈ s, f c * laurentMonomial (P.sliceScaledBoundary jH) c) ∧
      (∀ w, (w ∈ P.sliceScaledNormalization jH ∧ w ∈ P.sliceField jH) ↔ w ∈ P.sliceBaseRing jH) ∧
      Nonempty (IsLocalRing (P.sliceBaseRing jH)) ∧ IsIntegrallyClosed (P.sliceBaseRing jH) ∧
      (P.sliceField jH).FG ∧ Algebra.trdeg k (P.sliceField jH) = ((n - 1 : ℕ) : Cardinal) ∧
      (∀ c, laurentMonomial (P.sliceScaledBoundary jH) c ≠ 0) ∧
      (∀ (s : Finset (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)), (∀ c ∈ s, ∀ c' ∈ s, c - c' ∈ P.gradingLattice → c = c') →
        ∀ f : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → EH, (∀ c ∈ s, f c ∈ P.sliceField jH) →
          ∑ c ∈ s, f c * laurentMonomial (P.sliceScaledBoundary jH) c = 0 → ∀ c ∈ s, f c = 0) ∧
      (∀ w ∈ P.sliceScaledNormalization jH, w ∈ IntermediateField.adjoin (P.sliceField jH) (Set.range (P.sliceScaledBoundary jH))) ∧
      (P.sliceAffineRing jH).FG ∧ IsIntegrallyClosed (P.sliceAffineRing jH) ∧
      (∃ M : Ideal (P.sliceAffineRing jH), M.IsPrime ∧ (∀ a : P.sliceAffineRing jH, a ∈ M ↔ IsInMaximalIdeal (P.sliceBaseRing jH) a) ∧ P.sliceBaseRing jH = localizationAt (P.sliceAffineRing jH) M) ∧
      IsLocalIndEtaleOver (P.sliceScaledNormalization jH) (P.sliceRing jH) ∧ IsHenselizationAtOrigin (P.sliceCoefficientField jH) (P.sliceRing jH) (P.sliceVariables jH)) ∧

    ((∀ θ ∈ P.foliationLogDerivations, ∃ (s : Finset (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)) (θc : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → Derivation k E E),
        (∀ c ∈ s, θc c ∈ P.foliationLogDerivations ∧ P.IsHomogeneousDerivationForSecondGrading c (θc c)) ∧ θ = ∑ c ∈ s, θc c) ∧
      P.foliationLogDerivations ⊆ P.chartFoliationLogDerivations ∧
      (∀ θ ∈ P.chartFoliationLogDerivations, ∃ (m : ℕ) (a : Fin m → E) (θs : Fin m → Derivation k E E),
        (∀ i, a i ∈ P.chart.R ∧ θs i ∈ P.foliationLogDerivations) ∧ θ = ∑ i, a i • θs i) ∧
      P.normalizedDerivation ∈ P.foliationLogDerivations ∧ (∀ θ ∈ P.foliationLogDerivations, θ P.sliceElement ∈ scaledBoundaryNormalization P.chart P.boundaryScale ∧ θ - θ P.sliceElement • P.normalizedDerivation ∈ P.sliceTangentDerivations) ∧
      (∀ θ ∈ P.sliceTangentDerivations, ∃ (s : Finset (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)) (θc : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → Derivation k E E),
        (∀ c ∈ s, θc c ∈ P.sliceTangentDerivations ∧ P.IsHomogeneousDerivationForSecondGrading c (θc c)) ∧ θ = ∑ c ∈ s, θc c) ∧
      (∀ θ ∈ P.sliceTangentDerivations, ∀ θ' ∈ P.sliceTangentDerivations, ⁅θ, θ'⁆ ∈ P.sliceTangentDerivations) ∧ ∀ θ ∈ P.sliceTangentDerivations, ⁅P.normalizedDerivation, θ⁆ ∈ P.sliceTangentDerivations) ∧

    ((∀ θ ∈ P.sliceTangentDerivations, ∀ c, P.IsHomogeneousDerivationForSecondGrading c θ → ∀ δ : Derivation k EH EH, P.RestrictsToSlice jH θ δ →
        ∀ f ∈ P.sliceField jH, (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ * δ f ∈ P.sliceField jH) ∧
      (∀ X' ∈ P.sliceFoliation jH, ∀ Y' ∈ P.sliceFoliation jH, ⁅X', Y'⁆ ∈ P.sliceFoliation jH) ∧ Module.finrank (P.sliceField jH) (P.sliceFoliation jH) = ρ - 1 ∧
      ∃ zbs : Fin P.chart.r ⊕ Fin D.numBoundary → P.sliceScaledNormalization jH, (∀ b, (zbs b : EH) = P.sliceScaledBoundary jH b) ∧
        (∀ δ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (P.sliceScaledNormalization jH) zbs, ∃ θ ∈ P.sliceTangentDerivations, ∀ z, ∀ hz : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, ∀ h : z ∈ P.chart.R,
          ((δ ⟨jH ⟨z, h⟩, ⟨⟨z, h⟩, hz, rfl⟩⟩ : P.sliceScaledNormalization jH) : EH) = P.sliceMapExtendByZero jH (θ z)) ∧
        ∀ θ ∈ P.sliceTangentDerivations, ∃ δ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (P.sliceScaledNormalization jH) zbs, ∀ z, ∀ hz : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, ∀ h : z ∈ P.chart.R,
          ((δ ⟨jH ⟨z, h⟩, ⟨⟨z, h⟩, hz, rfl⟩⟩ : P.sliceScaledNormalization jH) : EH) = P.sliceMapExtendByZero jH (θ z)) ∧
    ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
      IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
      let Φ := completionFlow Vh uth

      ((∀ Y ∈ P.completedSliceTangentDerivations cmp, Y ∈ Submodule.span (ChartCompletion P.chart) (P.flowInvariantDerivations cmp Vh)) ∧
        (∀ θ ∈ P.sliceTangentDerivations, ∃! Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), Y ∈ P.flowInvariantDerivations cmp Vh ∧
          ∀ (z : P.chart.R) (h : θ z ∈ P.chart.R), Y (Φ (cmp z)) = Φ (cmp ⟨θ z, h⟩)) ∧
        (∀ Y ∈ P.flowInvariantDerivations cmp Vh, ∃ (m : ℕ) (a : Fin m → ChartCompletion P.chart) (θs : Fin m → Derivation k E E),
          (∀ i, Vh (a i) = 0 ∧ θs i ∈ P.sliceTangentDerivations) ∧
          ∀ (z : P.chart.R) (h : ∀ i, θs i z ∈ P.chart.R), Y (Φ (cmp z)) = ∑ i, a i * Φ (cmp ⟨θs i z, h i⟩)) ∧
        (∀ Y ∈ P.flowInvariantDerivations cmp Vh, (∀ z : P.chart.R, Y (Φ (cmp z)) = 0) → Y = 0) ∧
        ∀ θ ∈ P.chartFoliationLogDerivations, ∀ θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), IsCompletionDerivationExtension P.chart cmp θ θh →
          ∃ Y ∈ Submodule.span (ChartCompletion P.chart) (P.flowInvariantDerivations cmp Vh), θh = θh uth • Vh + Y) ∧

      ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
        (∃ QR : Ideal (P.sliceRing jH), QR.IsPrime ∧
          (∀ w : P.sliceRing jH, w ∈ QR ↔ ∃ z : P.chart.R, jH z = w ∧ epsh (Φ (cmp z)) = 0) ∧
          ∃ sb : Fin D.numBoundary → localizationAt (P.sliceRing jH) QR, (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) ∧
            IsFreeStronglyGoodAt (P.sliceField jH) (P.sliceFoliation jH) (localizationAt (P.sliceRing jH) QR) sb) ∧
        ∃ Q : Ideal (P.sliceScaledNormalization jH), Q.IsPrime ∧
          (∀ w : P.sliceScaledNormalization jH, w ∈ Q ↔ ∃ z : P.chart.R, jH z = w ∧ epsh (Φ (cmp z)) = 0) ∧
          (∀ i, IsUnitIn (localizationAt (P.sliceScaledNormalization jH) Q) (P.sliceScaledBoundary jH (.inl i))) ∧
          ∃ sb : Fin D.numBoundary → localizationAt (P.sliceScaledNormalization jH) Q, (∀ i, (sb i : EH) = P.sliceScaledBoundary jH (.inr i)) ∧
            IsFreeStronglyGoodAt (P.sliceField jH) (P.sliceFoliation jH) (localizationAt (P.sliceScaledNormalization jH) Q) sb

def ThirdGradingLowerRankData : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
    ∃ (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω),
      qA.IsPrime ∧ (∀ a : P.sliceAffineRing jH, a ∈ qA ↔ P.IsSlicePointValue jH cmp Vh uth epsh a 0) ∧
      (∀ a : P.sliceAffineRing jH, P.IsSlicePointValue jH cmp Vh uth epsh a (ρH a)) ∧

      (∀ i, P.sliceScaledBoundary jH (.inl i) ^ P.gradingExponent ∈ localizationAt (P.sliceAffineRing jH) qA) ∧
      IsWeaklyVeryGood (P.sliceField jH) (P.sliceFoliation jH) (localizationAt (P.sliceAffineRing jH) qA) (fun i => P.sliceScaledBoundary jH (.inr i) ^ P.gradingExponent) (fun i => P.sliceScaledBoundary jH (.inr i))
        P.gradingExponent ∧

      ∃ ups n' : Fin D.numBoundary → EH, (∀ i, n' i = ups i * P.sliceScaledBoundary jH (.inr i)) ∧
        (∀ i, IsUnitIn (localizationAt (P.sliceAffineRing jH) qA) (ups i ^ P.gradingExponent)) ∧

        ∀ (Mon : Finset (P.sliceAffineRing jH)) (Pos : Finset ℝ) (Div : Finset (P.sliceAffineRing jH)),
          (∀ a ∈ Mon, a ∉ qA) → (∀ γ ∈ Pos, γ ∈ divisibleValueGroup D.residueField ∧ 0 < γ) → (∀ a ∈ Div, a ∈ qA) →
          (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH Mon Pos Div).IsValidWithoutDensity (n - 1) (ρ - 1) ∧
          divisibleValueGroup (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH Mon Pos Div).residueField = divisibleValueGroup D.residueField ∧
          ∀ z ∈ relAlgClosure D.residueField, ‖z‖ ≤ 1 →
            ∃ a ∈ relAlgClosure (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH Mon Pos Div).residueField, ‖z - a‖ < 1

def LowerRankChartMonomialForm : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
  ∀ (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (ups n' : Fin D.numBoundary → EH), P.IsSliceDataObjects jH cmp Vh uth epsh qA ρH ups n' →
  ∀ (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ) (e : ℝ), P.SliceListsAdmissible jH uth epsh qA ρH ups MonH PosH e →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).IsValidWithoutDensity (n - 1) (ρ - 1) →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).StandingConventions →
  ∀ CH : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅), CH.IsOfRationalType → CH.IsFreeStronglyGood →
    ∃ CH₂ : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅),
      IsFiniteResidueEnlargement CH CH₂ ∧ CH₂.IsOfRationalType ∧ CH₂.IsFreeStronglyGood ∧

      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℕ, (∀ j, 1 ≤ b j) ∧ P.sliceScaledBoundary jH (.inl i) = (w : EH) * CH₂.monomial b) ∧
      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℤ, ups i = (w : EH) * CH₂.laurentMonomial b) ∧
      (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℤ, P.sliceScaledBoundary jH (.inr i) = (w : EH) * CH₂.laurentMonomial b * CH₂.boundaryParam i) ∧

      (∀ z ∈ IntermediateField.adjoin (P.sliceField jH)
          ({ζ : EH | ζ ^ P.gradingExponent = 1} ∪ Set.range (P.sliceScaledBoundary jH) ∪ Set.range n'), IsInFractionField CH₂.R z) ∧
      ∃ g : EH ≃ₐ[P.sliceField jH] EH,
        (∀ w ∈ P.sliceScaledNormalization jH, g w ∈ CH₂.R ∧ CH₂.epsExtended (g w) = P.slicePoint jH cmp Vh uth epsh w) ∧
        (∀ i, ∃ ζ : EH, ζ ^ P.gradingExponent = 1 ∧ g (n' i) = ζ * n' i) ∧
        (∀ w, IsInMaximalIdeal (P.sliceScaledNormalization jH) w → IsInMaximalIdeal CH₂.R (g w)) ∧
        (∀ c ∈ P.sliceCoefficientField jH, ∃ c'' ∈ CH₂.κ, ∃ h : c'' ∈ CH₂.R,
          ‖CH₂.toAmbient ⟨c'', h⟩ - P.slicePoint jH cmp Vh uth epsh c‖ < 1) ∧
        (∃! ψ : P.sliceRing jH →ₐ[k] CH₂.R, P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ) ∧
        ∀ ψ : P.sliceRing jH →ₐ[k] CH₂.R, P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ →
          Function.Injective ψ ∧ (∀ w : P.sliceRing jH, CH₂.toAmbient (ψ w) = P.slicePoint jH cmp Vh uth epsh w) ∧

          (∃ be : Fin CH₂.r → ℕ, (∀ j, 1 ≤ be j) ∧ addValReal (CH₂.toAmbient (sliceScaleMonomial CH₂ be)) = e) ∧
          ∀ (be : Fin CH₂.r → ℕ), addValReal (CH₂.toAmbient (sliceScaleMonomial CH₂ be)) = e →
          ∀ cmpH : CH₂.R →+* ChartCompletion CH₂, IsCompletionMap CH₂ cmpH → ∀ incl : ChartCompletion CH₂ →+* SliceCompletionWithVariable CH₂, IsSliceCompletionInclusion CH₂ incl →
            (∃! βb : ChartCompletion P.chart →+* SliceCompletionWithVariable CH₂, CodimOne.Local.IsAdicContinuous βb ∧
              (∀ z : P.chart.R, βb (completionFlow Vh uth (cmp z)) = incl (cmpH (ψ ⟨jH z, jH.mem_range_self z⟩))) ∧
              βb uth = incl (cmpH (sliceScaleMonomial CH₂ be)) * MvPowerSeries.X none) ∧
            (∃! epsb : SliceCompletionWithVariable CH₂ →+* Ω, CodimOne.Local.IsAdicContinuousToAmbient epsb ∧ (∀ z, epsb (incl (cmpH z)) = CH₂.toAmbient z) ∧
              epsb (MvPowerSeries.X none) = epsh uth / CH₂.toAmbient (sliceScaleMonomial CH₂ be)) ∧
            ∀ βb : ChartCompletion P.chart →+* SliceCompletionWithVariable CH₂, CodimOne.Local.IsAdicContinuous βb →
              (∀ z : P.chart.R, βb (completionFlow Vh uth (cmp z)) = incl (cmpH (ψ ⟨jH z, jH.mem_range_self z⟩))) →
              βb uth = incl (cmpH (sliceScaleMonomial CH₂ be)) * MvPowerSeries.X none →
              (∀ epsb : SliceCompletionWithVariable CH₂ →+* Ω, CodimOne.Local.IsAdicContinuousToAmbient epsb → (∀ z, epsb (incl (cmpH z)) = CH₂.toAmbient z) →
                epsb (MvPowerSeries.X none) = epsh uth / CH₂.toAmbient (sliceScaleMonomial CH₂ be) →
                (∀ f, ‖epsb f‖ < 1 ↔ f ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars CH₂)) CH₂.κ) ∧ ∀ f, epsb (βb f) = epsh f) ∧
              ∀ (N : ℕ) (f : P.chart.R) (h : truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ P.chart.R),
                βb (cmp ⟨truncatedFlow P.normalizedDerivation P.sliceElement N f, h⟩) - incl (cmpH (ψ ⟨jH f, jH.mem_range_self f⟩)) ∈
                  Ideal.span {incl (cmpH (sliceScaleMonomial CH₂ be))} ^ (N + 1)

def SliceListLifts : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →

    (∀ j, Q.sliceChart.transcendenceBasis j ∈ P.sliceField Q.sliceMap) ∧

    (∀ (fb gb : Q.sliceAmbient) (hfb : fb ∈ Q.sliceChart.R) (hgb : gb ∈ Q.sliceChart.R), fb ∈ P.sliceAffineRing Q.sliceMap → gb ∈ P.sliceAffineRing Q.sliceMap → gb ≠ 0 →
      Q.sliceChart.IsUnitMulMonomial gb →
      ∀ f g : E, f ∈ chartIntersectBase P.chart → g ∈ chartIntersectBase P.chart → P.sliceMapExtendByZero Q.sliceMap f = fb → P.sliceMapExtendByZero Q.sliceMap g = gb →
        (∀ N, truncatedFlow P.normalizedDerivation P.sliceElement N f / truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ D.K) ∧
        (∀ (N : ℕ) (hf : truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ P.chart.R) (hg : truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ P.chart.R),
          Q.βb (Q.completionMap ⟨_, hf⟩) * Q.completionInclusion (Q.sliceCompletionMap ⟨gb, hgb⟩) - Q.completionInclusion (Q.sliceCompletionMap ⟨fb, hfb⟩) * Q.βb (Q.completionMap ⟨_, hg⟩) ∈
            Ideal.span {Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))} ^ (N + 1)) ∧
        ∀ (wg : Q.sliceChart.R) (bg : Fin Q.sliceChart.r → ℕ), IsUnit wg → gb = (wg : Q.sliceAmbient) * Q.sliceChart.monomial bg →
          (∀ (N : ℕ) (hg : truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ P.chart.R), (∀ j, bg j ≤ N) →
            ∃ s, Q.IsBoundarySmall (N + 1 - Finset.univ.sup bg) s ∧
              Q.βb (Q.completionMap ⟨_, hg⟩) = Q.completionInclusion (Q.sliceCompletionMap ⟨gb, hgb⟩) * (1 + s)) ∧
          ∀ (wf : Q.sliceChart.R) (bf : Fin Q.sliceChart.r → ℕ), IsUnit wf → fb = (wf : Q.sliceAmbient) * Q.sliceChart.monomial bf →
            ∀ N : ℕ, (∀ j, bg j ≤ N ∧ bf j ≤ N) →
              ∃ s, Q.IsBoundarySmall (N + 1 - max (Finset.univ.sup bf) (Finset.univ.sup bg)) s ∧
                ∀ x : Q.ExtendedFractionField, Q.IsSliceFractionImage (fb / gb) x →
                  Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N f / truncatedFlow P.normalizedDerivation P.sliceElement N g) (x * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + s))) ∧

    ∀ (p : Fin Q.sliceChart.c) (kb : Q.sliceAmbient) (al' : Fin D.numBoundary → ℤ), Q.sliceChart.center p = 0 → kb ∈ P.sliceField Q.sliceMap →
      Q.sliceChart.y p = kb * laurentMonomial Q.sliceBoundary al' →
      ∃ fb gb : Q.sliceAmbient, fb ∈ P.sliceScaledNormalization Q.sliceMap ∧ (∃ k₀ ∈ P.sliceField Q.sliceMap, fb = k₀ * laurentMonomial (P.sliceScaledBoundary Q.sliceMap) (Sum.elim 0 al')) ∧
        gb ∈ P.sliceAffineRing Q.sliceMap ∧ gb ≠ 0 ∧ Q.sliceChart.IsUnitMulMonomial gb ∧ fb / gb = Q.sliceChart.y p * laurentMonomial Q.unitFactor (-al') ∧
        ∀ f g : E, f ∈ scaledBoundaryNormalization P.chart P.boundaryScale → IsHomogeneousForSecondGrading P.chart P.boundaryScale (Sum.elim 0 al') f → P.sliceMapExtendByZero Q.sliceMap f = fb →
          g ∈ chartIntersectBase P.chart → P.sliceMapExtendByZero Q.sliceMap g = gb →
          ∃ (bL : Fin Q.sliceChart.r → ℤ) (D0 : ℕ), ∀ N : ℕ, D0 ≤ N →
            ∃ k₂ ∈ D.K, truncatedFlow P.normalizedDerivation P.sliceElement N f = k₂ * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 al') ∧
              IsHomogeneousOfDegree D al' (k₂ / truncatedFlow P.normalizedDerivation P.sliceElement N g * laurentMonomial D.n al') ∧
              ∃ (w s : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ Q.IsBoundarySmall (N + 1 - D0) s ∧
                Q.IsFractionImage (k₂ / truncatedFlow P.normalizedDerivation P.sliceElement N g * laurentMonomial D.n al')
                  (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial bL *
                    algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s))

def LiftedPolynomialRoots : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (p : Fin Q.sliceChart.c), Q.sliceChart.center p ≠ 0 →
  ∀ (fl gl : Fin (Q.sliceChart.numCenterParams p) → E), (∀ l, Q.IsDegreeZeroLift (Q.sliceChart.centerParam p l) (fl l) (gl l)) →
  ∀ (xf xg : Fin Q.sliceChart.r → E), (∀ j, Q.IsDegreeZeroLift (Q.sliceChart.x j) (xf j) (xg j)) →
  ∃ D0 : ℕ, ∀ N : ℕ, 2 * D0 ≤ N →

    AlgebraicIndependent k (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l)) ∧
    ∃ φ : Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p)) ≃ₐ[k]
        Algebra.adjoin k (Set.range (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l))),
      (∀ l, φ ⟨Q.sliceChart.centerParam p l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ =
        ⟨truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l), Algebra.subset_adjoin (Set.mem_range_self l)⟩) ∧
      Irreducible ((Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom) ∧
      ∃ θF : Algebra.adjoin k (Set.range (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l))) →ₐ[k] Q.ExtendedFractionField,
        (∀ c : Algebra.adjoin k (Set.range (fun l => truncatedFlow P.normalizedDerivation P.sliceElement N (fl l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl l))),
          Q.IsFractionImage (c : E) (θF c)) ∧

        (∀ a' ∈ centrePolynomialRoots Q.sliceChart p, ∀ aF : Q.ExtendedFractionField, Q.IsSliceFractionImage a' aF →
          ∃! at' : Q.ExtendedFractionField, (((Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom).map θF.toRingHom).IsRoot at' ∧ Q.IsInCompletionLocalized at' ∧
            ∃ s, Q.IsBoundarySmall (N + 1 - D0) s ∧ at' - aF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField s) ∧

        Q.IsUnitLaurent (((Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom).map θF.toRingHom).leadingCoeff ∧
        ∀ a' ∈ centrePolynomialRoots Q.sliceChart p, ∀ a'' ∈ centrePolynomialRoots Q.sliceChart p, a' ≠ a'' → ∀ aF aF' : Q.ExtendedFractionField, Q.IsSliceFractionImage a' aF → Q.IsSliceFractionImage a'' aF' →
        ∀ at' at'' : Q.ExtendedFractionField,
          (((Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom).map θF.toRingHom).IsRoot at' → Q.IsInCompletionLocalized at' →
          (∃ s, Q.IsBoundarySmall (N + 1 - D0) s ∧ at' - aF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField s) →
          (((Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom).map θF.toRingHom).IsRoot at'' → Q.IsInCompletionLocalized at'' →
          (∃ s, Q.IsBoundarySmall (N + 1 - D0) s ∧ at'' - aF' = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField s) →
          Q.IsUnitLaurent (at' - at'') ∧
          ∀ (m : ℕ), D0 ≤ m → m ≤ N + 1 →
          ∀ xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField, (∀ j, Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (xf j) / truncatedFlow P.normalizedDerivation P.sliceElement N (xg j)) (xt j)) →
            Q.IsLiftedBoundaryParams xt m xtt →
            ∃ s, Q.IsBoundarySmall (m - D0) s ∧
              (at' - at'') / ∏ i, xtt i ^ Q.sliceChart.radiusExponent p i =
                (aF - aF') / Q.completionLaurentMonomial (Q.sliceChart.radiusExponent p) * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + s) ∧
              (Q.IsInCompletion ((at' - at'') / ∏ i, xtt i ^ Q.sliceChart.radiusExponent p i) ∨
                Q.IsInCompletion ((∏ i, xtt i ^ Q.sliceChart.radiusExponent p i) / (at' - at'')))

def LiftedParametersExist : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →

  (∃ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl) ∧
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D0 : ℕ,

    (∀ N : ℕ, D0 ≤ N → ∃ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField)
      (newF : Q.LiftedChartVars → Q.ExtendedFractionField), Q.IsLiftedParameters N (N + 1 - D0) xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF) ∧
  ∀ N m : ℕ, D0 ≤ m → m ≤ N + 1 →
  ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →

    ((∀ i, ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ newF (.inr (.inl i)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.boundaryParam i)))) ∧
      (∀ p, Q.sliceChart.center p ≠ 0 → ∃ s, Q.IsBoundarySmall (m - D0) s ∧
        newF (.inr (.inr (some p))) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s)) ∧
      (∀ p, Q.sliceChart.center p = 0 → ∃ w s : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ Q.IsBoundarySmall (m - D0) s ∧
        newF (.inr (.inr (some p))) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s))) ∧
      ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ newF (.inr (.inr none)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * MvPowerSeries.X none)) ∧

    ((∀ v, Q.IsInCompletion (newF v)) ∧
      Ideal.span {r : SliceCompletionWithVariable Q.sliceChart | ∃ v, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r = newF v} = CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ∧
      (∀ j, ∃ r : SliceCompletionWithVariable Q.sliceChart, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r = ttF j ∧
        ∀ h : Q.sliceChart.transcendenceBasis j ∈ Q.sliceChart.κ, r - MvPowerSeries.C ⟨Q.sliceChart.transcendenceBasis j, h⟩ ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ) ∧
      (∀ v, Q.IsAlgebraicOverChart (newF v)) ∧ ∀ j, Q.IsAlgebraicOverChart (ttF j)) ∧

    ∃ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
      (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE

def LiftedChartIsOfRationalType : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D0 : ℕ, ∀ N m : ℕ, D0 ≤ m → m ≤ N + 1 →
  ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →
  ∀ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
    (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE →
    ∃ C' : RationalChart D, C'.IsOfRationalType ∧ ExtendsChart P.chart C' ∧ C'.R = R'E ∧ C'.κ = κ' ∧
      Set.range (chartVariables C') = Set.range (fun v => ((yv v : R'E) : E)) ∧
      Set.range (chartBoundary C') = Set.range (fun b : Fin Q.sliceChart.r ⊕ Fin D.numBoundary =>
        ((yv (Sum.elim (fun i => .inl i) (fun i => .inr (.inl i)) b) : R'E) : E)) ∧
      Set.range C'.transcendenceBasis = Set.range (fun j => ((tE j : R'E) : E)) ∧
      ∀ (z : E) (h : z ∈ C'.R) (h' : z ∈ R'E), C'.toAmbient ⟨z, h⟩ = Q.extendedPoint (ι ⟨z, h'⟩)

set_option synthInstance.maxHeartbeats 100000 in
def VectorFieldTransportToCompletion : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D0 : ℕ, ∀ N m : ℕ, D0 ≤ m → m ≤ N + 1 →
  ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →
  ∀ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
    (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE →
  ∀ dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart), Q.IsSliceVariableDerivative dU →
    (∀ θ ∈ P.chartFoliationLogDerivations, ∃ θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous θb ∧ ∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))) ∧
    (∀ θ ∈ P.chartFoliationLogDerivations, ∀ θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), IsCompletionDerivationExtension P.chart Q.completionMap θ θh →
      ∀ (a : ChartCompletion P.chart) (m : ℕ) (b : Fin m → ChartCompletion P.chart) (θs : Fin m → Derivation k E E)
        (Ys : Fin m → Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)),
        (∀ j, θs j ∈ P.sliceTangentDerivations ∧ Ys j ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation ∧
          ∀ (z : P.chart.R) (h : θs j z ∈ P.chart.R), Ys j (Q.completionFlowMap (Q.completionMap z)) = Q.completionFlowMap (Q.completionMap ⟨θs j z, h⟩)) →
        θh = a • Q.completedDerivation + ∑ j, b j • Ys j →
      ∀ δ : Fin m → Derivation k Q.sliceAmbient Q.sliceAmbient, (∀ j, P.RestrictsToSlice Q.sliceMap (θs j) (δ j)) →
        (∀ j, ∃ Ybu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous Ybu ∧ Ybu (Q.βb Q.completedSliceElement) = 0 ∧
          ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δ j (Q.galoisTwist.symm z))) x → Ybu (Q.completionInclusion (Q.sliceCompletionMap z)) = x) ∧
        ∀ (Ybu : Fin m → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField),
          (∀ j, Q.IsMeromorphicContinuous (Ybu j) ∧ Ybu j (Q.βb Q.completedSliceElement) = 0 ∧
            ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δ j (Q.galoisTwist.symm z))) x → Ybu j (Q.completionInclusion (Q.sliceCompletionMap z)) = x) →
        ∀ θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous θb → (∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))) →
          θb = (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb a) * (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))))⁻¹) •
              (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU +
            ∑ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (b j)) • Ybu j) ∧
    ∀ (m : ℕ) (th : Fin m → Derivation k Q.sliceChart.R Q.sliceChart.R),
      (∀ j, th j ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary) →
      (∀ δ ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, ∃ c : Fin m → Q.sliceChart.R, δ = ∑ j, c j • th j) →
      (∀ j, ∃ thu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous thu ∧ thu (Q.βb Q.completedSliceElement) = 0 ∧
        ∀ z : Q.sliceChart.R, thu (Q.completionInclusion (Q.sliceCompletionMap z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (th j z)))) ∧
      ∀ thu : Fin m → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField,
        (∀ j, Q.IsMeromorphicContinuous (thu j) ∧ thu j (Q.βb Q.completedSliceElement) = 0 ∧
          ∀ z : Q.sliceChart.R, thu j (Q.completionInclusion (Q.sliceCompletionMap z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (th j z)))) →
        Submodule.span Q.ExtendedFractionField {θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField | Q.IsMeromorphicContinuous θb ∧
            ∃ θ ∈ P.chartFoliationLogDerivations, ∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))} =
          Submodule.span Q.ExtendedFractionField (insert ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) (Set.range thu))

def LiftedChartIsFreeStronglyGood : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D0 : ℕ, ∀ N m : ℕ, D0 ≤ m → m ≤ N + 1 →
  ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →
  ∀ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
    (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE →
  ∀ C' : RationalChart D, C'.IsOfRationalType → ExtendsChart P.chart C' → C'.R = R'E → C'.κ = κ' →
    Set.range (chartVariables C') = Set.range (fun v => ((yv v : R'E) : E)) →
    Set.range (chartBoundary C') = Set.range (fun b : Fin Q.sliceChart.r ⊕ Fin D.numBoundary =>
      ((yv (Sum.elim (fun i => .inl i) (fun i => .inr (.inl i)) b) : R'E) : E)) →
    (∀ (z : E) (h : z ∈ C'.R) (h' : z ∈ R'E), C'.toAmbient ⟨z, h⟩ = Q.extendedPoint (ι ⟨z, h'⟩)) →
    C'.IsFreeStronglyGood

def SlicingLemmaOfFreeStronglyGoodAtCentre : Prop :=
  ∀ n ρ : ℕ, ExistsFreeStronglyGoodRationalChart k Ω (n - 1) (ρ - 1) →
  ∀ (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c),
    SlicingHypotheses n ρ D C X al cg p0 → IsFreeStronglyGoodAtCentreLocalization C →
    ∃ C' : RationalChart D, C'.IsOfRationalType ∧ C'.IsFreeStronglyGood ∧ ExtendsChart C C'

def SlicingLemma : Prop :=
  ∀ n ρ : ℕ, ExistsFreeStronglyGoodRationalChart k Ω (n - 1) (ρ - 1) →
  ∀ (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c),
    SlicingHypotheses n ρ D C X al cg p0 → IsTowerChart C →
    ∃ C' : RationalChart D, C'.IsOfRationalType ∧ C'.IsFreeStronglyGood ∧ ExtendsChart C C'

end Foliation.AllRanks.Local.Slicing
