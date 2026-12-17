import Mathlib
import Foliation.Statement.RationalCharts
import Foliation.Algebra.EssentiallyEtaleDefs
import Foliation.CodimOne.Local.SlicingStatements

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def laurentMonomial {ι : Type*} [Fintype ι] (z : ι → E) (c : ι → ℤ) : E := ∏ b, z b ^ c b

def IsUnitIn (S : Subalgebra k E) (z : E) : Prop := z ∈ S ∧ z ≠ 0 ∧ z⁻¹ ∈ S

def IsInMaximalIdeal (S : Subalgebra k E) (z : E) : Prop := z ∈ S ∧ ¬ IsUnitIn S z

def IsLogDerivation (S : Subalgebra k E) {ι : Type*} (x : ι → E) (X : Derivation k E E) : Prop :=
  (∀ s ∈ S, X s ∈ S) ∧ ∀ i, ∃ w ∈ S, X (x i) = x i * w

def IsInFractionField (S : Subalgebra k E) (z : E) : Prop := ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b

def IsPartOfRegularParams (S : Subalgebra k E) {ι : Type*} [Fintype ι] (f : ι → E) (hom : E → Prop) : Prop :=
  ∃ _ : IsRegularLocalRing S, ∃ fb : ι → S, (∀ i, (fb i : E) = f i) ∧
    ∃ (e : ℕ) (nl : Fin e → S), (∀ l, hom (nl l)) ∧
      Ideal.span (Set.range fb ∪ Set.range nl) = maximalIdeal S ∧
      (((Fintype.card ι + e : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim S

def IsLocalIndEtaleOver (S T : Subalgebra k E) : Prop :=
  ∃ h : S ≤ T, letI := (Subalgebra.inclusion h).toRingHom.toAlgebra; Algebra.LocalIndEtale S T

end Gen

section Setting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def IsHomogeneousOfDegree (D : UniformizationData k Ω E) (al : Fin D.numBoundary → ℤ) (z : E) : Prop := ∃ k₀ ∈ D.K, z = k₀ * laurentMonomial D.n al

def IsHomogeneousDerivation (D : UniformizationData k Ω E) (al : Fin D.numBoundary → ℤ) (X : Derivation k E E) : Prop :=
  ∀ (β : Fin D.numBoundary → ℤ) (z : E), IsHomogeneousOfDegree D β z → IsHomogeneousOfDegree D (β + al) (X z)

def IsFoliationLogDerivation (D : UniformizationData k Ω E) (X : Derivation k E E) : Prop := X ∈ extendedFoliation D.K D.F ∧ IsLogDerivation D.boundaryNormalization D.n X

section

variable {D : UniformizationData k Ω E} (C : RationalChart D)

def chartBoundary : Fin C.r ⊕ Fin D.numBoundary → E := fun b => ((C.boundary b : C.R) : E)

def chartVariables : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → E := fun v => ((C.vars v : C.R) : E)

def chartBoundaryFin : Fin (C.r + D.numBoundary) → E := fun i => (chartBoundary C) (finSumFinEquiv.symm i)

noncomputable def monomialValue (b : Fin C.r → ℤ) : ℝ := ∑ j, (b j : ℝ) * C.valuationXPrime j

noncomputable def centrePolynomialRoots (p : Fin C.c) : Multiset E := ((C.centerPoly p).map (algebraMap _ E)).roots

def chartLocalizationAtCentre : Subalgebra k E := localizationAt C.R C.epsKernel

def chartIntersectBase : Subalgebra k E := C.R ⊓ D.K.toSubalgebra

def ExtendsChart (C' : RationalChart D) : Prop :=
  C.R ≤ C'.R ∧ ∀ (z : E) (h : z ∈ C.R) (h' : z ∈ C'.R), C'.toAmbient ⟨z, h'⟩ = C.toAmbient ⟨z, h⟩

def enlargeResidueField (κ₂ : IntermediateField k E) (R₂ : Subalgebra k E) (hR : C.R ≤ R₂) (eps₂ : R₂ →ₐ[k] Ω) : RationalChart D :=
  { C with
    κ := κ₂
    R := R₂
    monomialParam := (fun i => Subalgebra.inclusion hR (C.monomialParam i))
    boundaryParam := (fun i => Subalgebra.inclusion hR (C.boundaryParam i))
    u := (fun p => Subalgebra.inclusion hR (C.u p))
    toAmbient := eps₂ }

def IsFiniteResidueEnlargement (C₂ : RationalChart D) : Prop :=
  ∃ (κ₂ : IntermediateField k E) (R₂ : Subalgebra k E) (hR : C.R ≤ R₂) (eps₂ : R₂ →ₐ[k] Ω),
    C₂ = enlargeResidueField C κ₂ R₂ hR eps₂ ∧
    (∃ h : C.κ ≤ κ₂, FiniteDimensional C.κ (IntermediateField.extendScalars h)) ∧
    ∀ z : C.R, eps₂ (Subalgebra.inclusion hR z) = C.toAmbient z

end

open Slicing

def ExistsFreeStronglyGoodRationalChart (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (n ρ : ℕ) : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E), D.IsValidWithoutDensity n ρ → D.StandingConventions →
    ∃ C : RationalChart D, C.IsOfRationalType ∧ C.IsFreeStronglyGood

structure SlicingHypotheses (n ρ : ℕ) (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E) (al : Fin D.numBoundary → ℤ)
    (cg : Fin C.r → ℤ) (p0 : Fin C.c) : Prop where
  two_le_dim : 2 ≤ n
  ρ1 : 1 ≤ ρ
  satisfiesConditionsWithoutDensity : D.IsValidWithoutDensity n ρ
  standingConventions : D.StandingConventions
  isOfRationalType : C.IsOfRationalType
  isHomogeneous : IsHomogeneousDerivation D al X
  isFoliationLogDerivation : IsFoliationLogDerivation D X
  scaled_isLogDerivation : IsLogDerivation C.R (chartBoundary C) (C.laurentMonomial (-cg) • X)
  scaled_apply_isUnit : IsUnitIn C.R (C.laurentMonomial (-cg) * X (C.u p0))
  centre_separated : C.center p0 ≠ 0 → ∀ a' ∈ (centrePolynomialRoots C) p0, a' ≠ C.center p0 →
    ∃ w : C.R, IsUnit w ∧ ∃ b : Fin C.r → ℤ, C.center p0 - a' = (w : E) * C.laurentMonomial b ∧ (monomialValue C) b ≤ (monomialValue C) (C.radiusExponent p0)

def IsTowerChart {D : UniformizationData k Ω E} (C : RationalChart D) : Prop := IsLocalIndEtaleOver D.boundaryNormalization (chartLocalizationAtCentre C)

def IsFreeStronglyGoodAtCentreLocalization {D : UniformizationData k Ω E} (C : RationalChart D) : Prop :=
  ∃ sb : Fin D.numBoundary → (chartLocalizationAtCentre C), (∀ i, (sb i : E) = C.boundaryParam i) ∧ IsFreeStronglyGoodAt D.K D.F (chartLocalizationAtCentre C) sb

def ChartPresentationFacts {D : UniformizationData k Ω E} (C : RationalChart D) (A1 : Subalgebra k E) : Prop :=
  IsLocalIndEtaleOver (C.R ⊓ ((IntermediateField.adjoin D.K
      ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range (chartBoundary C))).restrictScalars k).toSubalgebra) C.R ∧
  IsWeakKummerData D.K (chartIntersectBase C) (fun i => (chartBoundaryFin C) i ^ C.chartRootOrder) (chartBoundaryFin C) C.chartRootOrder ∧
  (∀ a : D.A, (a : E) ∈ A1) ∧ A1 ≤ (chartIntersectBase C) ∧ A1.FG ∧ IsIntegrallyClosed A1 ∧
  (∃ M : Ideal A1, M.IsPrime ∧ (∀ a : A1, a ∈ M ↔ IsInMaximalIdeal C.R a) ∧ (chartIntersectBase C) = localizationAt A1 M) ∧
  ∀ z ∈ (chartIntersectBase C), ∃ f g : D.A, (g : E) ≠ 0 ∧ z = (f : E) / g ∧ C.IsUnitMulMonomial (g : E)

end Setting

noncomputable section R1

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

open Slicing

def scaledBoundary (C : RationalChart D) (ep : Fin C.r ⊕ Fin D.numBoundary → E) : Fin C.r ⊕ Fin D.numBoundary → E := fun b => ep b * chartBoundary C b

def scaledBoundaryField (C : RationalChart D) (ep : Fin C.r ⊕ Fin D.numBoundary → E) : IntermediateField k E :=
  (IntermediateField.adjoin D.K (Set.range (scaledBoundary C ep))).restrictScalars k

def scaledBoundaryNormalization (C : RationalChart D) (ep : Fin C.r ⊕ Fin D.numBoundary → E) : Subalgebra k E :=
  (integralClosure (chartIntersectBase C) E).restrictScalars k ⊓ (scaledBoundaryField C ep).toSubalgebra

def IsHomogeneousForSecondGrading (C : RationalChart D) (ep : Fin C.r ⊕ Fin D.numBoundary → E) (c : Fin C.r ⊕ Fin D.numBoundary → ℤ) (z : E) : Prop :=
  ∃ k₀ ∈ D.K, z = k₀ * laurentMonomial (scaledBoundary C ep) c

def SecondGradingData (C : RationalChart D) (ep : Fin C.r ⊕ Fin D.numBoundary → E) (M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)) (N1 : ℕ) :
    Prop :=
  0 < N1 ∧ (∀ c, N1 • c ∈ M1) ∧ (∀ N' : ℕ, 0 < N' → (∀ c, N' • c ∈ M1) → N1 ∣ N') ∧
  (∀ b, IsUnitIn (chartIntersectBase C) (ep b ^ C.chartRootOrder)) ∧
  (∀ c, laurentMonomial (scaledBoundary C ep) c ∈ D.K ↔ c ∈ M1) ∧
  (∀ (s : Finset (Fin C.r ⊕ Fin D.numBoundary → ℤ)), (∀ c ∈ s, ∀ c' ∈ s, c - c' ∈ M1 → c = c') →
    ∀ f : (Fin C.r ⊕ Fin D.numBoundary → ℤ) → E, (∀ c ∈ s, f c ∈ D.K) → ∑ c ∈ s, f c * laurentMonomial (scaledBoundary C ep) c = 0 →
      ∀ c ∈ s, f c = 0) ∧
  (∀ o ∈ scaledBoundaryNormalization C ep, ∃ (s : Finset (Fin C.r ⊕ Fin D.numBoundary → ℤ)) (f : (Fin C.r ⊕ Fin D.numBoundary → ℤ) → E),
    (∀ c ∈ s, f c ∈ D.K ∧ f c * laurentMonomial (scaledBoundary C ep) c ∈ scaledBoundaryNormalization C ep) ∧ o = ∑ c ∈ s, f c * laurentMonomial (scaledBoundary C ep) c) ∧
  IsPartOfRegularParams (scaledBoundaryNormalization C ep) (scaledBoundary C ep) (fun g => ∃ c, IsHomogeneousForSecondGrading C ep c g) ∧
  (∀ z, (z ∈ scaledBoundaryNormalization C ep ∧ z ∈ D.K) ↔ z ∈ chartIntersectBase C) ∧
  ∀ z ∈ scaledBoundaryNormalization C ep, ∃ a ∈ chartIntersectBase C, IsInMaximalIdeal (scaledBoundaryNormalization C ep) (z - a)

def SecondGradingInChart (C : RationalChart D) (ep : Fin C.r ⊕ Fin D.numBoundary → E) : Prop :=
  (∀ b, ep b ∈ C.R) ∧ (∀ z ∈ scaledBoundaryField C ep, IsInFractionField C.R z) ∧ IsLocalIndEtaleOver (scaledBoundaryNormalization C ep) C.R ∧
  (∀ z, (z ∈ C.R ∧ z ∈ scaledBoundaryField C ep) ↔ z ∈ scaledBoundaryNormalization C ep) ∧
  ∀ z : C.R, IsInMaximalIdeal C.R z ↔ z ∈ Ideal.span {w : C.R | IsInMaximalIdeal (scaledBoundaryNormalization C ep) w}

def boundaryExponent (C : RationalChart D) (i : Fin D.numBoundary) : Fin C.r ⊕ Fin D.numBoundary → ℤ := Sum.elim (C.boundaryExponent i) (Pi.single i 1)

def boundaryExponentSum (C : RationalChart D) (al : Fin D.numBoundary → ℤ) : Fin C.r ⊕ Fin D.numBoundary → ℤ := ∑ i, al i • boundaryExponent C i

def SecondGradingComparison (C : RationalChart D) (ep : Fin C.r ⊕ Fin D.numBoundary → E) : Prop :=
  (∀ i, ∃ w : E, IsUnitIn C.R w ∧ (∃ N : ℕ, 0 < N ∧ IsUnitIn (chartIntersectBase C) (w ^ N)) ∧ D.n i = w * laurentMonomial (scaledBoundary C ep) (boundaryExponent C i)) ∧
  ∀ al : Fin D.numBoundary → ℤ, ∃ w : E, IsUnitIn C.R w ∧ laurentMonomial D.n al = w * laurentMonomial (scaledBoundary C ep) (boundaryExponentSum C al)

def SliceEquation (C : RationalChart D) (ep : Fin C.r ⊕ Fin D.numBoundary → E) (p0 : Fin C.c) (k1 : E) (c1 : Fin C.r ⊕ Fin D.numBoundary → ℤ) :
    Prop :=
  k1 ∈ D.K ∧ k1 ≠ 0 ∧ (∃ w : E, IsUnitIn C.R w ∧ k1 * laurentMonomial (scaledBoundary C ep) c1 = w * C.u p0) ∧
  k1 * laurentMonomial (scaledBoundary C ep) c1 ∈ scaledBoundaryNormalization C ep ∧
  IsPartOfRegularParams (scaledBoundaryNormalization C ep) (fun o : Option (Fin C.r ⊕ Fin D.numBoundary) => o.elim (k1 * laurentMonomial (scaledBoundary C ep) c1) (scaledBoundary C ep))
    (fun g => ∃ c, IsHomogeneousForSecondGrading C ep c g) ∧
  (C.center p0 ≠ 0 → ∀ i, c1 (.inr i) = 0)

def fallingFactorialApply (W : Derivation k E E) : ℕ → E → E
  | 0, f => f
  | j + 1, f => W (fallingFactorialApply W j f) - (j : E) * fallingFactorialApply W j f

noncomputable def truncatedFlow (V : Derivation k E E) (ut : E) (N : ℕ) (f : E) : E :=
  ∑ j ∈ Finset.range (N + 1), (-ut) ^ j * (⇑V)^[j] f / (Nat.factorial j : E)

abbrev ChartVars (C : RationalChart D) : Type := Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c

abbrev ChartCompletion (C : RationalChart D) : Type u := MvPowerSeries (ChartVars C) C.κ

def chartCompletionMaxIdeal (C : RationalChart D) : Ideal (ChartCompletion C) := Ideal.span (Set.range (MvPowerSeries.X : ChartVars C → ChartCompletion C))

def IsCompletionMap (C : RationalChart D) (cmp : C.R →+* ChartCompletion C) : Prop :=
  (∀ (c : C.κ) (h : (c : E) ∈ C.R), cmp ⟨c, h⟩ = MvPowerSeries.C c) ∧ ∀ v, cmp (C.vars v) = MvPowerSeries.X v

def IsCompletionImage (C : RationalChart D) (cmp : C.R →+* ChartCompletion C) (z : E) (fh : ChartCompletion C) : Prop := ∃ h : z ∈ C.R, cmp ⟨z, h⟩ = fh

def IsCompletionDerivationExtension (C : RationalChart D) (cmp : C.R →+* ChartCompletion C) (V : Derivation k E E) (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) :
    Prop :=
  ∀ (z : C.R) (h : V z ∈ C.R), Vh (cmp z) = cmp ⟨V z, h⟩

noncomputable def completionFlow {C : RationalChart D} (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) (uth : ChartCompletion C) (f : ChartCompletion C) :
    ChartCompletion C :=
  fun m => ∑ j ∈ Finset.range (m.sum (fun _ e => e) + 1),
    ((Nat.factorial j : C.κ))⁻¹ * MvPowerSeries.coeff m ((-uth) ^ j * (⇑Vh)^[j] f)

end R1

noncomputable section Slice

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

open Slicing

structure SliceChoices (D : UniformizationData k Ω E) where
  chart : RationalChart D
  derivation : Derivation k E E
  degree : Fin D.numBoundary → ℤ
  scalingExponent : Fin chart.r → ℤ
  sliceCoordinate : Fin chart.c
  affineRing : Subalgebra k E
  gradingLattice : AddSubgroup (Fin chart.r ⊕ Fin D.numBoundary → ℤ)
  gradingExponent : ℕ
  boundaryScale : Fin chart.r ⊕ Fin D.numBoundary → E
  sliceCoefficient : E
  sliceExponent : Fin chart.r ⊕ Fin D.numBoundary → ℤ

namespace SliceChoices

variable {D : UniformizationData k Ω E} (P : SliceChoices D)

def sliceElement : E := P.sliceCoefficient * laurentMonomial (scaledBoundary P.chart P.boundaryScale) P.sliceExponent

def normalizedDerivation : Derivation k E E := (P.derivation P.sliceElement)⁻¹ • P.derivation

def sliceEulerDerivation : Derivation k E E := P.sliceElement • P.normalizedDerivation

def IsAdmissible (n ρ : ℕ) : Prop :=
  SlicingHypotheses n ρ D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate ∧ ChartPresentationFacts P.chart P.affineRing ∧ SecondGradingData P.chart P.boundaryScale P.gradingLattice P.gradingExponent ∧ SecondGradingInChart P.chart P.boundaryScale ∧
    SecondGradingComparison P.chart P.boundaryScale ∧ SliceEquation P.chart P.boundaryScale P.sliceCoordinate P.sliceCoefficient P.sliceExponent

def IsHomogeneousDerivationForSecondGrading (c : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) (θ : Derivation k E E) : Prop :=
  ∀ (c' : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) (z : E), IsHomogeneousForSecondGrading P.chart P.boundaryScale c' z → IsHomogeneousForSecondGrading P.chart P.boundaryScale (c' + c) (θ z)

def foliationLogDerivations : Set (Derivation k E E) := {θ | θ ∈ extendedFoliation D.K D.F ∧ IsLogDerivation (scaledBoundaryNormalization P.chart P.boundaryScale) (scaledBoundary P.chart P.boundaryScale) θ}

def sliceTangentDerivations : Set (Derivation k E E) := {θ | θ ∈ P.foliationLogDerivations ∧ θ P.sliceElement = 0}

def chartFoliationLogDerivations : Set (Derivation k E E) := {θ | θ ∈ extendedFoliation D.K D.F ∧ IsLogDerivation P.chart.R (chartBoundary P.chart) θ}

def completedSliceTangentDerivations (cmp : P.chart.R →+* ChartCompletion P.chart) : Submodule (ChartCompletion P.chart) (Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) :=
  Submodule.span (ChartCompletion P.chart) {Y | ∃ θ ∈ P.sliceTangentDerivations, IsCompletionDerivationExtension P.chart cmp θ Y}

def flowInvariantDerivations (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) :
    Set (Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) :=
  {Y | Y ∈ P.completedSliceTangentDerivations cmp ∧ ⁅Vh, Y⁆ = 0}

def flowInvariants (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) : Subalgebra k (ChartCompletion P.chart) where
  carrier := {f | Vh f = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    exact Derivation.map_algebraMap Vh c

def IsContinuousPointExtension (cmp : P.chart.R →+* ChartCompletion P.chart) (epsh : ChartCompletion P.chart →+* Ω) : Prop :=
  (∀ z, epsh (cmp z) = P.chart.toAmbient z) ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ f ∈ chartCompletionMaxIdeal P.chart ^ N, ‖epsh f‖ < ε

section H

variable {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

open Classical in

def sliceMapExtendByZero (z : E) : EH := if h : z ∈ P.chart.R then jH ⟨z, h⟩ else 0

def sliceRing : Subalgebra k EH := jH.range

def sliceScaledNormalization : Subalgebra k EH := Subalgebra.map jH (Subalgebra.comap P.chart.R.val (scaledBoundaryNormalization P.chart P.boundaryScale))

def sliceBaseRing : Subalgebra k EH := Subalgebra.map jH (Subalgebra.comap P.chart.R.val (chartIntersectBase P.chart))

def sliceField : IntermediateField k EH := IntermediateField.adjoin k (P.sliceBaseRing jH : Set EH)

def sliceAffineImage : Subalgebra k EH := Subalgebra.map jH (Subalgebra.comap P.chart.R.val P.affineRing)

def sliceAffineRing : Subalgebra k EH := (integralClosure (P.sliceAffineImage jH) EH).restrictScalars k ⊓ (P.sliceField jH).toSubalgebra

def sliceScaledBoundary : Fin P.chart.r ⊕ Fin D.numBoundary → EH := fun b => P.sliceMapExtendByZero jH (scaledBoundary P.chart P.boundaryScale b)

def sliceCoefficientField : IntermediateField k EH := IntermediateField.adjoin k (P.sliceMapExtendByZero jH '' (P.chart.κ : Set E))

def sliceVariables : {v : ChartVars P.chart // v ≠ .inr (.inr P.sliceCoordinate)} → P.sliceRing jH := fun v => ⟨jH (P.chart.vars v.1), jH.mem_range_self _⟩

def IsSliceMap : Prop :=
  IsAlgClosed EH ∧ (∀ z : P.chart.R, jH z = 0 ↔ ∃ w ∈ P.chart.R, (z : E) = P.sliceElement * w) ∧ Algebra.IsAlgebraic (P.sliceField jH) EH

def RestrictsToSlice (θ : Derivation k E E) (δ : Derivation k EH EH) : Prop :=
  ∀ z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, z ∈ P.chart.R → θ z ∈ P.chart.R → δ (P.sliceMapExtendByZero jH z) = P.sliceMapExtendByZero jH (θ z)

def sliceFoliation : Submodule (P.sliceField jH) (Derivation k (P.sliceField jH) (P.sliceField jH)) :=
  Submodule.span (P.sliceField jH) {D' | ∃ θ ∈ P.sliceTangentDerivations, ∃ c, P.IsHomogeneousDerivationForSecondGrading c θ ∧ ∃ δ : Derivation k EH EH, P.RestrictsToSlice jH θ δ ∧
    ∀ f : P.sliceField jH, ((D' f : P.sliceField jH) : EH) = (laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ * δ f}

def IsSlicePointValue (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (uth : ChartCompletion P.chart)
    (epsh : ChartCompletion P.chart →+* Ω) (w : EH) (val : Ω) : Prop :=
  ∃ z : P.chart.R, jH z = w ∧ epsh (completionFlow Vh uth (cmp z)) = val

end H

end SliceChoices

def IsLocalizationDerivationExtension {A L : Type*} [CommRing A] [CommRing L] [Algebra k A] [Algebra k L] [Algebra A L]
    (θ : Derivation k A A) (θ' : Derivation k L L) : Prop :=
  ∀ a : A, θ' (algebraMap A L a) = algebraMap A L (θ a)

def SpanIsFreeStronglyGood (O : Type*) [CommRing O] [IsLocalRing O] [Algebra k O] (gens : Set (Derivation k O O)) : Prop :=
  Module.Free O (Submodule.span O gens) ∧ Module.Finite O (Submodule.span O gens) ∧ IsStronglyGood (Submodule.span O gens)

end Slice

noncomputable section HData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

def SliceChoices.sliceData (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (qA : Ideal (P.sliceAffineRing jH))
    (G n' : Fin D.numBoundary → EH) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (Mon : Finset (P.sliceAffineRing jH)) (Pos : Finset ℝ)
    (Div : Finset (P.sliceAffineRing jH)) : UniformizationData k Ω EH where
  K := P.sliceField jH
  F := P.sliceFoliation jH
  A := P.sliceAffineRing jH
  supportPrime := qA
  numBoundary := D.numBoundary
  rootOrder := P.gradingExponent
  G := G
  n := n'
  ρ := ρH
  monomials := Mon
  positiveValues := Pos
  divisorEquations := Div

end HData

noncomputable section Call

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

namespace SliceChoices

variable (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

open Classical in

def slicePoint (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (uth : ChartCompletion P.chart)
    (epsh : ChartCompletion P.chart →+* Ω) (w : EH) : Ω :=
  if h : ∃ z : P.chart.R, jH z = w then epsh (completionFlow Vh uth (cmp h.choose)) else 0

def IsSliceDataObjects (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (uth : ChartCompletion P.chart)
    (epsh : ChartCompletion P.chart →+* Ω) (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (ups n' : Fin D.numBoundary → EH) : Prop :=
  qA.IsPrime ∧ (∀ a : P.sliceAffineRing jH, a ∈ qA ↔ P.IsSlicePointValue jH cmp Vh uth epsh a 0) ∧
    (∀ a : P.sliceAffineRing jH, P.IsSlicePointValue jH cmp Vh uth epsh a (ρH a)) ∧ (∀ i, n' i = ups i * P.sliceScaledBoundary jH (.inr i)) ∧
    ∀ i, IsUnitIn (localizationAt (P.sliceAffineRing jH) qA) (ups i ^ P.gradingExponent)

def SliceListsAdmissible (uth : ChartCompletion P.chart) (epsh : ChartCompletion P.chart →+* Ω) (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω)
    (ups : Fin D.numBoundary → EH) (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ) (e : ℝ) : Prop :=
  (∀ a ∈ MonH, a ∉ qA) ∧
  (∀ i, ∃ a ∈ MonH, ∃ b ∈ MonH, (b : EH) ≠ 0 ∧ ups i ^ P.gradingExponent = (a : EH) / b) ∧
  (∀ i, ∃ a ∈ MonH, ∃ b ∈ MonH, (b : EH) ≠ 0 ∧ P.sliceScaledBoundary jH (.inl i) ^ P.gradingExponent = (a : EH) / b) ∧
  D.positiveValues ⊆ PosH ∧ (∀ j, P.chart.valuationXPrime j ∈ PosH) ∧
  (∀ i, ∀ a ∈ MonH, ∀ b ∈ MonH, (b : EH) ≠ 0 → ups i ^ P.gradingExponent = (a : EH) / b →
    addValReal (ρH a) - addValReal (ρH b) ≠ 0 → |addValReal (ρH a) - addValReal (ρH b)| / P.gradingExponent ∈ PosH) ∧
  e ∈ PosH ∧ e ∈ divisibleValueGroup D.residueField ∧ 0 < e ∧ ‖epsh uth‖ < Real.exp (-e) ∧
  ∀ γ ∈ PosH, γ ∈ divisibleValueGroup D.residueField ∧ 0 < γ

def IsGoodSliceChartMap (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (uth : ChartCompletion P.chart)
    (epsh : ChartCompletion P.chart →+* Ω) (R' : Subalgebra k EH) (eps' : R' →ₐ[k] Ω) (g : EH ≃ₐ[P.sliceField jH] EH)
    (ψ : P.sliceRing jH →ₐ[k] R') : Prop :=
  IsLocalHom ψ ∧ (∀ w : P.sliceRing jH, (w : EH) ∈ P.sliceScaledNormalization jH → (ψ w : EH) = g w) ∧
    ∀ w : P.sliceRing jH, (w : EH) ∈ P.sliceCoefficientField jH → ‖eps' (ψ w) - P.slicePoint jH cmp Vh uth epsh w‖ < 1

end SliceChoices

abbrev SliceCompletionWithVariable {EH : Type u} [Field EH] [Algebra k EH] {DH : UniformizationData k Ω EH} (CH : RationalChart DH) : Type u :=
  MvPowerSeries (Option (ChartVars CH)) CH.κ

def IsSliceCompletionInclusion {EH : Type u} [Field EH] [Algebra k EH] {DH : UniformizationData k Ω EH} (CH : RationalChart DH)
    (incl : ChartCompletion CH →+* SliceCompletionWithVariable CH) : Prop :=
  (∀ v, incl (MvPowerSeries.X v) = MvPowerSeries.X (some v)) ∧ (∀ a, incl (MvPowerSeries.C a) = MvPowerSeries.C a) ∧
    CodimOne.Local.IsAdicContinuous incl

def sliceScaleMonomial {EH : Type u} [Field EH] [Algebra k EH] {DH : UniformizationData k Ω EH} (CH : RationalChart DH) (be : Fin CH.r → ℕ) : CH.R :=
  ∏ j, CH.monomialParam j ^ be j

end Call

noncomputable section PostSec

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

structure SliceLiftChoices (P : SliceChoices D) where
  sliceAmbient : Type u
  [fEH : Field sliceAmbient]
  [aEH : Algebra k sliceAmbient]
  sliceMap : P.chart.R →ₐ[k] sliceAmbient
  completionMap : P.chart.R →+* ChartCompletion P.chart
  completedDerivation : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)
  completedSliceElement : ChartCompletion P.chart
  completedPoint : ChartCompletion P.chart →+* Ω
  slicePrime : Ideal (P.sliceAffineRing sliceMap)
  ρH : P.sliceAffineRing sliceMap →ₐ[k] Ω
  unitFactor : Fin D.numBoundary → sliceAmbient
  sliceBoundary : Fin D.numBoundary → sliceAmbient
  sliceMonomials : Finset (P.sliceAffineRing sliceMap)
  slicePositives : Finset ℝ
  sliceValue : ℝ
  sliceChart : RationalChart (P.sliceData sliceMap slicePrime (fun i => sliceBoundary i ^ P.gradingExponent) sliceBoundary ρH sliceMonomials slicePositives ∅)
  galoisTwist : sliceAmbient ≃ₐ[P.sliceField sliceMap] sliceAmbient
  ψ : P.sliceRing sliceMap →ₐ[k] sliceChart.R
  scaleExponent : Fin sliceChart.r → ℕ
  sliceCompletionMap : sliceChart.R →+* ChartCompletion sliceChart
  completionInclusion : ChartCompletion sliceChart →+* SliceCompletionWithVariable sliceChart
  βb : ChartCompletion P.chart →+* SliceCompletionWithVariable sliceChart
  extendedPoint : SliceCompletionWithVariable sliceChart →+* Ω

attribute [instance] SliceLiftChoices.fEH SliceLiftChoices.aEH

namespace SliceLiftChoices

variable {P : SliceChoices D} (Q : SliceLiftChoices P)

abbrev sliceUniformizationData : UniformizationData k Ω Q.sliceAmbient := P.sliceData Q.sliceMap Q.slicePrime (fun i => Q.sliceBoundary i ^ P.gradingExponent) Q.sliceBoundary Q.ρH Q.sliceMonomials Q.slicePositives ∅

abbrev completionFlowMap : ChartCompletion P.chart → ChartCompletion P.chart := completionFlow Q.completedDerivation Q.completedSliceElement

abbrev slicePointValue (w : Q.sliceAmbient) : Ω := P.slicePoint Q.sliceMap Q.completionMap Q.completedDerivation Q.completedSliceElement Q.completedPoint w

abbrev ExtendedFractionField : Type u := FractionRing (SliceCompletionWithVariable Q.sliceChart)

def sliceBoundaryInCompletion (j : Fin Q.sliceChart.r) : SliceCompletionWithVariable Q.sliceChart := Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.monomialParam j))

def boundaryProduct : SliceCompletionWithVariable Q.sliceChart := ∏ j, Q.sliceBoundaryInCompletion j

def IsBoundarySmall (m : ℕ) (s : SliceCompletionWithVariable Q.sliceChart) : Prop := s ∈ Ideal.span {Q.boundaryProduct} ^ m

def IsFractionImage (z : E) (x : Q.ExtendedFractionField) : Prop :=
  ∃ a b : P.chart.R, (b : E) ≠ 0 ∧ z = (a : E) / b ∧
    algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap a)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap b)) * x

def IsSliceFractionImage (z : Q.sliceAmbient) (x : Q.ExtendedFractionField) : Prop :=
  ∃ a b : Q.sliceChart.R, (b : Q.sliceAmbient) ≠ 0 ∧ z = (a : Q.sliceAmbient) / b ∧
    algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap a)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap b)) * x

def completionMonomial (b : Fin Q.sliceChart.r → ℕ) : SliceCompletionWithVariable Q.sliceChart := ∏ j, Q.sliceBoundaryInCompletion j ^ b j

def completionLaurentMonomial (b : Fin Q.sliceChart.r → ℤ) : Q.ExtendedFractionField := ∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ^ b j

def IsAdmissible (n ρ : ℕ) : Prop :=
  P.IsAdmissible n ρ ∧ IsFreeStronglyGoodAtCentreLocalization P.chart ∧ P.IsSliceMap Q.sliceMap ∧ IsCompletionMap P.chart Q.completionMap ∧ IsCompletionDerivationExtension P.chart Q.completionMap P.normalizedDerivation Q.completedDerivation ∧
  IsCompletionImage P.chart Q.completionMap P.sliceElement Q.completedSliceElement ∧ P.IsContinuousPointExtension Q.completionMap Q.completedPoint ∧
  P.IsSliceDataObjects Q.sliceMap Q.completionMap Q.completedDerivation Q.completedSliceElement Q.completedPoint Q.slicePrime Q.ρH Q.unitFactor Q.sliceBoundary ∧
  P.SliceListsAdmissible Q.sliceMap Q.completedSliceElement Q.completedPoint Q.slicePrime Q.ρH Q.unitFactor Q.sliceMonomials Q.slicePositives Q.sliceValue ∧
  Q.sliceUniformizationData.IsValidWithoutDensity (n - 1) (ρ - 1) ∧ Q.sliceUniformizationData.StandingConventions ∧ Q.sliceChart.IsOfRationalType ∧ Q.sliceChart.IsFreeStronglyGood ∧

  (∀ i, ∃ w : Q.sliceChart.R, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ j, 1 ≤ b j) ∧ P.sliceScaledBoundary Q.sliceMap (.inl i) = (w : Q.sliceAmbient) * Q.sliceChart.monomial b) ∧
  (∀ i, ∃ w : Q.sliceChart.R, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℤ, Q.unitFactor i = (w : Q.sliceAmbient) * Q.sliceChart.laurentMonomial b) ∧
  (∀ i, ∃ w : Q.sliceChart.R, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℤ, P.sliceScaledBoundary Q.sliceMap (.inr i) = (w : Q.sliceAmbient) * Q.sliceChart.laurentMonomial b * Q.sliceChart.boundaryParam i) ∧

  (∀ w ∈ P.sliceScaledNormalization Q.sliceMap, Q.galoisTwist w ∈ Q.sliceChart.R ∧ Q.sliceChart.epsExtended (Q.galoisTwist w) = Q.slicePointValue w) ∧
  (∀ i, ∃ ζ : Q.sliceAmbient, ζ ^ P.gradingExponent = 1 ∧ Q.galoisTwist (Q.sliceBoundary i) = ζ * Q.sliceBoundary i) ∧
  P.IsGoodSliceChartMap Q.sliceMap Q.completionMap Q.completedDerivation Q.completedSliceElement Q.completedPoint Q.sliceChart.R Q.sliceChart.toAmbient Q.galoisTwist Q.ψ ∧ Function.Injective Q.ψ ∧
  (∀ w : P.sliceRing Q.sliceMap, Q.sliceChart.toAmbient (Q.ψ w) = Q.slicePointValue w) ∧

  (∀ j, 1 ≤ Q.scaleExponent j) ∧ addValReal (Q.sliceChart.toAmbient (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) = Q.sliceValue ∧ IsCompletionMap Q.sliceChart Q.sliceCompletionMap ∧ IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion ∧
  CodimOne.Local.IsAdicContinuous Q.βb ∧ (∀ z : P.chart.R, Q.βb (Q.completionFlowMap (Q.completionMap z)) = Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩))) ∧
  Q.βb Q.completedSliceElement = Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) * MvPowerSeries.X none ∧
  CodimOne.Local.IsAdicContinuousToAmbient Q.extendedPoint ∧ (∀ z, Q.extendedPoint (Q.completionInclusion (Q.sliceCompletionMap z)) = Q.sliceChart.toAmbient z) ∧
  Q.extendedPoint (MvPowerSeries.X none) = Q.completedPoint Q.completedSliceElement / Q.sliceChart.toAmbient (sliceScaleMonomial Q.sliceChart Q.scaleExponent) ∧
  (∀ f, ‖Q.extendedPoint f‖ < 1 ↔ f ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ) ∧ (∀ f, Q.extendedPoint (Q.βb f) = Q.completedPoint f) ∧
  ∀ (N : ℕ) (f : P.chart.R) (h : truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ P.chart.R),
    Q.βb (Q.completionMap ⟨truncatedFlow P.normalizedDerivation P.sliceElement N f, h⟩) - Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap f, Q.sliceMap.mem_range_self f⟩)) ∈
      Ideal.span {Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))} ^ (N + 1)

end SliceLiftChoices

end PostSec

noncomputable section NewChart

open Slicing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

namespace SliceLiftChoices

variable {P : SliceChoices D} (Q : SliceLiftChoices P)

def IsInCompletion (x : Q.ExtendedFractionField) : Prop := ∃ r : SliceCompletionWithVariable Q.sliceChart, x = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r

def IsInCompletionLocalized (x : Q.ExtendedFractionField) : Prop := ∃ s : ℕ, Q.IsInCompletion (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField Q.boundaryProduct ^ s * x)

def IsUnitLaurent (x : Q.ExtendedFractionField) : Prop :=
  ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℤ, x = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial b

def IsDegreeZeroLift (ebr : Q.sliceAmbient) (f g : E) : Prop :=
  ∃ fb gb : Q.sliceAmbient, fb ∈ P.sliceAffineRing Q.sliceMap ∧ gb ∈ P.sliceAffineRing Q.sliceMap ∧ gb ≠ 0 ∧ Q.sliceChart.IsUnitMulMonomial gb ∧ ebr = fb / gb ∧
    f ∈ chartIntersectBase P.chart ∧ g ∈ chartIntersectBase P.chart ∧ P.sliceMapExtendByZero Q.sliceMap f = fb ∧ P.sliceMapExtendByZero Q.sliceMap g = gb

def IsHomogeneousCoordinateLift (p : Fin Q.sliceChart.c) (al' : Fin D.numBoundary → ℤ) (f g : E) : Prop :=
  Q.sliceChart.center p = 0 ∧ (∃ kb ∈ P.sliceField Q.sliceMap, Q.sliceChart.y p = kb * laurentMonomial Q.sliceBoundary al') ∧
  ∃ fb gb : Q.sliceAmbient, fb ∈ P.sliceScaledNormalization Q.sliceMap ∧ (∃ k₀ ∈ P.sliceField Q.sliceMap, fb = k₀ * laurentMonomial (P.sliceScaledBoundary Q.sliceMap) (Sum.elim 0 al')) ∧
    gb ∈ P.sliceAffineRing Q.sliceMap ∧ gb ≠ 0 ∧ Q.sliceChart.IsUnitMulMonomial gb ∧ fb / gb = Q.sliceChart.y p * laurentMonomial Q.unitFactor (-al') ∧
    f ∈ scaledBoundaryNormalization P.chart P.boundaryScale ∧ IsHomogeneousForSecondGrading P.chart P.boundaryScale (Sum.elim 0 al') f ∧ P.sliceMapExtendByZero Q.sliceMap f = fb ∧ g ∈ chartIntersectBase P.chart ∧ P.sliceMapExtendByZero Q.sliceMap g = gb

def IsLiftedBoundaryParams (xt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (m : ℕ) (xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) : Prop :=
  ∀ i, xtt i ^ Q.sliceChart.chartRootOrder = ∏ j, xt j ^ Q.sliceChart.monomialExponent i j ∧
    ∃ s, Q.IsBoundarySmall m s ∧ xtt i = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion i * (1 + s))

end SliceLiftChoices

end NewChart

noncomputable section NewChart2

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

open Slicing

namespace SliceLiftChoices

variable {P : SliceChoices D} (Q : SliceLiftChoices P)

open Classical in

abbrev LiftedChartVars : Type := Fin Q.sliceChart.r ⊕ Fin D.numBoundary ⊕ Option (Fin Q.sliceChart.c)

def IsAlgebraicOverChart (x : Q.ExtendedFractionField) : Prop :=
  ∃ Pol : Polynomial P.chart.R, Pol ≠ 0 ∧
    (Pol.map ((algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).comp (Q.βb.comp Q.completionMap))).eval x = 0

open Classical in

def IsLiftedParameters (N m : ℕ) (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ)
    (yf yg : Fin Q.sliceChart.c → E) (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E) (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField)
    (newF : Q.LiftedChartVars → Q.ExtendedFractionField) : Prop :=
  (∀ j, Q.IsDegreeZeroLift (Q.sliceChart.x j) (xf j) (xg j) ∧ Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (xf j) / truncatedFlow P.normalizedDerivation P.sliceElement N (xg j)) (xt j)) ∧
  (∀ j, Q.IsDegreeZeroLift (Q.sliceChart.transcendenceBasis j) (tf j) (tg j) ∧ Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (tf j) / truncatedFlow P.normalizedDerivation P.sliceElement N (tg j)) (ttF j)) ∧
  Q.IsLiftedBoundaryParams xt m xtt ∧
  (∀ i, newF (.inl i) = xtt i) ∧
  (∀ i, ∃ (bσ : Fin Q.sliceChart.r → ℤ) (w : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ ∃ x : Q.ExtendedFractionField, Q.IsFractionImage (D.n i) x ∧
    x = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.boundaryParam i))) * Q.completionLaurentMonomial bσ ∧
    newF (.inr (.inl i)) = x / ∏ j, xtt j ^ bσ j) ∧
  (∀ p, Q.sliceChart.center p ≠ 0 → Q.IsDegreeZeroLift (Q.sliceChart.y p) (yf p) (yg p) ∧
    Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (yf p) / truncatedFlow P.normalizedDerivation P.sliceElement N (yg p)) (yt p) ∧
    (∃ aF, Q.IsSliceFractionImage (Q.sliceChart.center p) aF ∧ ∃ s, Q.IsBoundarySmall m s ∧ atF p - aF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField s) ∧
    (∀ l, Q.IsDegreeZeroLift (Q.sliceChart.centerParam p l) (fl p l) (gl p l)) ∧
    (∃ φ : Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p)) →ₐ[k] E,
      (∀ l, φ ⟨Q.sliceChart.centerParam p l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ =
        truncatedFlow P.normalizedDerivation P.sliceElement N (fl p l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl p l)) ∧
      ∃ cF : ℕ → Q.ExtendedFractionField, (∀ i, Q.IsFractionImage (((Q.sliceChart.centerPoly p).map φ.toRingHom).coeff i) (cF i)) ∧
        ∑ i ∈ Finset.range (((Q.sliceChart.centerPoly p).map φ.toRingHom).natDegree + 1), cF i * atF p ^ i = 0) ∧
    newF (.inr (.inr (some p))) = (yt p - atF p) / ∏ i, xtt i ^ Q.sliceChart.radiusExponent p i) ∧
  (∀ p, Q.sliceChart.center p = 0 → Q.IsHomogeneousCoordinateLift p (al' p) (yf p) (yg p) ∧
    Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (yf p) / laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 (al' p)) / truncatedFlow P.normalizedDerivation P.sliceElement N (yg p) *
      laurentMonomial D.n (al' p)) (yt p) ∧
    ∃ (bL : Fin Q.sliceChart.r → ℤ) (w s : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ Q.IsBoundarySmall m s ∧
      yt p = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial bL * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s) ∧
      newF (.inr (.inr (some p))) = yt p / ∏ i, xtt i ^ bL i) ∧
  ∃ (b1 : Fin Q.sliceChart.r → ℤ) (w : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ ∃ x : Q.ExtendedFractionField,
    Q.IsFractionImage (if P.chart.center P.sliceCoordinate = 0 then P.chart.y P.sliceCoordinate else P.sliceCoefficient) x ∧
    x = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial b1 * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (MvPowerSeries.X none) ∧
    newF (.inr (.inr none)) = x / ∏ j, xtt j ^ b1 j

def LiftsValid (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ)
    (yf yg : Fin Q.sliceChart.c → E) (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E) : Prop :=
  (∀ j, Q.IsDegreeZeroLift (Q.sliceChart.x j) (xf j) (xg j)) ∧ (∀ j, Q.IsDegreeZeroLift (Q.sliceChart.transcendenceBasis j) (tf j) (tg j)) ∧
  (∀ p, Q.sliceChart.center p ≠ 0 → Q.IsDegreeZeroLift (Q.sliceChart.y p) (yf p) (yg p) ∧ ∀ l, Q.IsDegreeZeroLift (Q.sliceChart.centerParam p l) (fl p l) (gl p l)) ∧
  ∀ p, Q.sliceChart.center p = 0 → Q.IsHomogeneousCoordinateLift p (al' p) (yf p) (yg p)

abbrev LiftedChartVarsOf (r r' : ℕ) (c : ℕ) : Type := Fin r ⊕ Fin r' ⊕ Option (Fin c)

end SliceLiftChoices

end NewChart2

noncomputable section NewChart3

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

namespace SliceLiftChoices

variable {P : SliceChoices D} (Q : SliceLiftChoices P)

def IsLiftedChart (newF : Q.LiftedChartVars → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (κ' : IntermediateField k E) (R'E : Subalgebra k E)
    (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E) (tE : Fin Q.sliceChart.d → R'E) : Prop :=
  P.chart.R ≤ R'E ∧ Function.Injective ι ∧
  (∀ (z : P.chart.R) (h : (z : E) ∈ R'E), ι ⟨z, h⟩ = Q.βb (Q.completionMap z)) ∧
  (∀ v, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (yv v)) = newF v) ∧ (∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (tE j)) = ttF j) ∧
  (∀ r : SliceCompletionWithVariable Q.sliceChart, (∃ z, ι z = r) ↔
    IsAlgebraic (Algebra.adjoin k (Set.range (fun j => ι (tE j)) ∪ Set.range (fun v => ι (yv v)))) r) ∧
  (∀ c ∈ κ', c ∈ R'E) ∧
  (∀ z : R'E, (z : E) ∈ κ' ↔ IsAlgebraic (Algebra.adjoin k (Set.range (fun j => ((tE j : R'E) : E)))) (z : E)) ∧
  (∃ h : IntermediateField.adjoin k (Set.range (fun j => ((tE j : R'E) : E))) ≤ κ',
    FiniteDimensional (IntermediateField.adjoin k (Set.range (fun j => ((tE j : R'E) : E))))
      (IntermediateField.extendScalars h)) ∧
  IsHenselizationAtOrigin κ' R'E yv ∧
  (∀ (f : SliceCompletionWithVariable Q.sliceChart) (M : ℕ), ∃ z : R'E, f - ι z ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ M) ∧
  (∀ z : R'E, ¬ IsUnit z ↔ ‖Q.extendedPoint (ι z)‖ < 1) ∧
  ∀ (z : P.chart.R) (h : (z : E) ∈ R'E), Q.extendedPoint (ι ⟨z, h⟩) = P.chart.toAmbient z

def IsLiftedChartFractionImage {R'E : Subalgebra k E} (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (w : E) (x : Q.ExtendedFractionField) : Prop :=
  ∃ a b : R'E, (b : E) ≠ 0 ∧ w = (a : E) / b ∧
    algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι a) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι b) * x

def IsMeromorphicContinuous (θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) : Prop :=
  ∃ g : SliceCompletionWithVariable Q.sliceChart, g ≠ 0 ∧ ∃ T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart),
    (∀ x, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField g * θb x = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (T x)) ∧
    ∀ N : ℕ, ∃ M : ℕ, ∀ x ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ M,
      T x ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ N

def IsSliceVariableDerivative (dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)) : Prop :=
  dU (MvPowerSeries.X none) = 1 ∧ (∀ v, dU (MvPowerSeries.X (some v)) = 0) ∧ (∀ c, dU (MvPowerSeries.C c) = 0) ∧
    ∀ N : ℕ, ∃ M : ℕ, ∀ x ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ M,
      dU x ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ N

end SliceLiftChoices

end NewChart3

end Foliation.AllRanks.Local.Slicing
