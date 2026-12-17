import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ σ' : Type}

noncomputable def radiusPow (ρ : σ → ℝ) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => ρ i ^ n

def IsBoundedOnPolydisc (w : Desingularization.LogRegularModels.SeminormPoint k K) (ρ : σ → ℝ) (F : MvPowerSeries σ K) (t : ℝ) : Prop :=
  HasCoeffsIn w.R F ∧ ∀ d, w.v (coeff d F) * radiusPow ρ d ≤ t

def IsInvariantUnderPolydisc (w : Desingularization.LogRegularModels.SeminormPoint k K) (ρ : σ → ℝ) (τ : K → MvPowerSeries σ K) : Prop := ∀ f ∈ w.R, IsBoundedOnPolydisc w ρ (τ f) (w.v f)

abbrev IsInvariantUnderUnitPolydisc (w : Desingularization.LogRegularModels.SeminormPoint k K) (τ : K → MvPowerSeries σ K) : Prop := IsInvariantUnderPolydisc w (fun _ => 1) τ

noncomputable def rescaleSeries (v : σ → K) (τ : K → MvPowerSeries σ K) : K → MvPowerSeries σ K := fun f => rescale v (τ f)

def IsCoordinateBall [Fintype σ] (k : Type u) [Field k] [Algebra k K] (q : K → MvPowerSeries σ K) (x : σ → K) (ε : σ → Bool) : Prop :=
  IsDeformation q ∧ IsSeparablyGenerated k x ∧ Algebra.trdeg k K = (Fintype.card σ : ℕ) ∧ TranslatesCoords q x ε X 1 ∧ ∀ i, ε i = true → x i ≠ 0

def IsInvariantUnderBall (η : Desingularization.LogRegularModels.SeminormPoint k K) : Prop := ∃ (n : ℕ) (q : SeriesAlgHom k K (Fin n)) (x : Fin n → K) (ε : Fin n → Bool) (r : ℝ),
  0 < r ∧ IsCoordinateBall k q x ε ∧ IsInvariantUnderPolydisc η (fun _ => r) q

noncomputable def polynomialSubalgebra (S : Subalgebra k K) (σ : Type) : Subalgebra k (MvPowerSeries σ K) :=
  Algebra.adjoin k ((fun f => (C f : MvPowerSeries σ K)) '' (S : Set K) ∪ Set.range X)

def HasUnitCoeff (R : Subalgebra k K) (F : MvPowerSeries σ K) : Prop := ∃ d, Desingularization.LogRegularModels.IsUnitIn R (coeff d F)

def InHenselization (R S : Subalgebra k K) (τ : K → MvPowerSeries σ K) : Prop :=
  S ≤ R ∧ PreservesCoeffs τ S ∧ ∃ (θ n₀ d₀ : MvPowerSeries σ K) (G : Polynomial (MvPowerSeries σ K)), HasCoeffsIn S θ ∧ G.Monic ∧
    (∀ i, G.coeff i ∈ polynomialSubalgebra S σ) ∧ G.eval θ = 0 ∧ HasUnitCoeff R ((Polynomial.derivative G).eval θ) ∧
    n₀ ∈ polynomialSubalgebra S σ ∧ d₀ ∈ polynomialSubalgebra S σ ∧ HasUnitCoeff R d₀ ∧ HasCoeffsIn (Desingularization.LogRegularModels.nonUnits R) (d₀ * θ - n₀) ∧
    ∀ f ∈ S, ∃ P₁ ∈ polynomialSubalgebra S σ ⊔ Algebra.adjoin k {θ}, ∃ P₂ ∈ polynomialSubalgebra S σ ⊔ Algebra.adjoin k {θ}, HasUnitCoeff R P₂ ∧ P₂ * τ f = P₁

structure IsFamilyAt (η : Desingularization.LogRegularModels.SeminormPoint k K) (R S : Subalgebra k K) (p : LocalPresentation k K) : Prop where
  grp : p.IsGroupLaw
  T_le : η.v p.T ≤ 1
  fixes_valuation : IsInvariantUnderUnitPolydisc η p.τ
  frac : SpansFractionField S
  car : InHenselization R S p.τ

def IsSeparableAlgebraic (k : Type u) [Field k] [Algebra k K] (τ : K → MvPowerSeries σ K) : Prop :=
  ∀ f, ∃ G : Polynomial (MvPowerSeries σ K), (∀ i, G.coeff i ∈ polynomialSubalgebra (⊤ : Subalgebra k K) σ) ∧ G.eval (τ f) = 0 ∧
    (Polynomial.derivative G).eval (τ f) ≠ 0

def IsStandardEtale (x : σ → K) (A : Subalgebra k K) (h : K) : Prop := ∃ (θ : K) (g : Polynomial K), g.Monic ∧
  (∀ i, g.coeff i ∈ Algebra.adjoin k (Set.range x)) ∧ g.eval θ = 0 ∧ θ ∈ A ∧ (∀ i, x i ∈ A) ∧ h ≠ 0 ∧
  (∃ h' ∈ Algebra.adjoin k (insert θ (Set.range x)), h = h' * (Polynomial.derivative g).eval θ) ∧
  ∀ f ∈ A, ∃ n : ℕ, h ^ n * f ∈ Algebra.adjoin k (insert θ (Set.range x))

structure LogCoordinateSystem (η : Desingularization.LogRegularModels.SeminormPoint k K) where
  (r c d : ℕ)
  R : Subalgebra k K
  x : Fin r → K
  y : Fin c → K
  W : Fin d → K
  pt : IsPoint R
  cen : η.HasCenter R
  x_ne : ∀ i, x i ≠ 0
  maxl : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R (Set.range x ∪ Set.range y)
  res : Desingularization.LogRegularModels.IsResidueTranscendenceBasis R W
  sep : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k,
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ Desingularization.LogRegularModels.nonUnits R ∧
    Desingularization.LogRegularModels.IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))
  dim : Algebra.trdeg k K = (r + c + d : ℕ)

namespace LogCoordinateSystem
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η)

abbrev CoordinateIndex : Type := Fin C.r ⊕ Fin C.c ⊕ Fin C.d

def coord : C.CoordinateIndex → K := Sum.elim C.x (Sum.elim C.y C.W)

def isMonomialIndex : C.CoordinateIndex → Bool := Sum.elim (fun _ => true) fun _ => false

def IsMonomial (f : K) : Prop := ∃ a : Fin C.r → ℤ, Desingularization.LogRegularModels.IsUnitIn C.R (f / ∏ i, C.x i ^ a i)

def IsAdaptedMonomial (f : K) : Prop := C.IsMonomial f ∧ (η.v f ≤ 1 → f ∈ C.R) ∧ (η.v f < 1 → f / ∏ i, C.x i ∈ C.R)

def HasMonomialDenominators (A : Subalgebra k K) : Prop := A ≤ C.R ∧ ∀ f ∈ C.R, ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A

def PreservesChart (τ : K → MvPowerSeries σ K) : Prop := PreservesCoeffs τ C.R ∧ ∀ i, MapsToUnitMultiple C.R τ (C.x i)

def IsChart : Prop :=
  (∀ a : Fin C.r → ℤ, ∏ i, η.v (C.x i) ^ a i = 1 → a = 0) ∧
  (∀ f, f ≠ 0 → ∃ (n : ℕ) (a : Fin C.r → ℤ), 0 < n ∧ η.v f ^ n = ∏ i, η.v (C.x i) ^ a i) ∧
  ∀ f, η.v f ≤ 1 → ∃ q : MvPolynomial (Option (Fin C.d)) k, q ≠ 0 ∧
    η.v (MvPolynomial.aeval (fun o => Option.elim o f C.W) q) < 1

def IsCoordinateTranslation (l : C.CoordinateIndex) (α : K → MvPowerSeries Unit K) : Prop :=
  IsDeformation α ∧ ∀ i, α (C.coord i) = if i = l then
    (if C.isMonomialIndex i then MvPowerSeries.C (C.coord i) * (1 + X ()) else MvPowerSeries.C (C.coord i) + X ()) else MvPowerSeries.C (C.coord i)

end LogCoordinateSystem

def MovesVisibly (R : Subalgebra k K) (M : Set K) (τ : K → MvPowerSeries σ K) : Prop :=
  ∃ d, d ≠ 0 ∧ ((∃ f ∈ R, Desingularization.LogRegularModels.IsUnitIn R (coeff d (τ f))) ∨ ∃ m ∈ M, Desingularization.LogRegularModels.IsUnitIn R (coeff d (τ m) / m))

def IsPureTranscendentalExtension {ι : Type} (i : K →ₐ[k] K') (v : ι → K') : Prop :=
  AlgebraicIndependent i.fieldRange v ∧ IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤

def IsGaussExtension {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ) (η : Desingularization.LogRegularModels.SeminormPoint k K) (η' : Desingularization.LogRegularModels.SeminormPoint k K') : Prop :=
  Cubes.IsRestriction i η' η ∧ IsLocalizationOf (Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v)) η'.R ∧ (∀ a, η'.v (v a) = c a) ∧
  ∀ P : MvPolynomial ι K, (∀ d, P.coeff d ∈ η.R) → ∀ d,
    η.v (P.coeff d) * radiusPow c d ≤ η'.v (MvPolynomial.eval₂ (i : K →+* K') v P)

def ExtendsFixing {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (τ : K → MvPowerSeries σ K) (τ' : K' → MvPowerSeries σ K') : Prop :=
  (∀ f d, coeff d (τ' (i f)) = i (coeff d (τ f))) ∧ ∀ a, τ' (v a) = C (v a)

def IsCoordinateTorus {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (i : Fin j) (p : LocalPresentation k K) : Prop :=
  ∃ l : Fin p.N, (∀ f ∈ K₀, p.τ f = C f) ∧ ∀ i', p.τ (χ i') = if i' = i then C (χ i') * (1 + X l) else C (χ i')

structure TorusInvariantData {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R₀ : Subalgebra k K)
    (P : List (LocalPresentation k K)) : Prop where
  val : η.R = ⊤
  nt : ∃ f, f ≠ 0 ∧ η.v f < 1
  fg : A.FG
  frac : SpansFractionField A
  mem : R₀ ∈ Desingularization.LogRegularModels.spec A
  cen : η.HasCenter R₀
  vars : IsPureTranscendentalExtension K₀.val χ
  exists_isCoordinateTorus : ∀ i, ∃ p ∈ P, IsCoordinateTorus K₀ χ i p
  fam : ∀ p ∈ P, ∃ S, IsFamilyAt η R₀ S p

def IsScaledExtension (i : K →ₐ[k] K') (u : K') (q : K → MvPowerSeries σ K) (ψ : K' → MvPowerSeries σ K') : Prop :=
  IsDeformation ψ ∧ (∀ f d, coeff d (ψ (i f)) = u ^ Finsupp.degree d * i (coeff d (q f))) ∧ ψ u = C u

def IsGaussPointOfBall (η : Desingularization.LogRegularModels.SeminormPoint k K) (q : K → MvPowerSeries σ K) (A : Subalgebra k K) (m : ℝ) (η₁ : Desingularization.LogRegularModels.SeminormPoint k K) : Prop :=
  η₁.R = ⊤ ∧ ∀ f ∈ A, IsBoundedOnPolydisc η (fun _ => m) (q f) (η₁.v f) ∧ ∃ d, η.v (coeff d (q f)) * m ^ Finsupp.degree d = η₁.v f

def BallInUnitBall (π : Desingularization.LogRegularModels.IdealSheaf k K) (τ : K → MvPowerSeries σ K) (y : Subalgebra k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) (r : ℝ) : Prop :=
  (∀ f ∈ y, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1) ∧ ∀ m ∈ Desingularization.LogRegularModels.monomials π y, IsBoundedOnPolydisc w (fun _ => r) (τ m) (w.v m)

end Desingularization.SemistableReduction.CubeTranslations
