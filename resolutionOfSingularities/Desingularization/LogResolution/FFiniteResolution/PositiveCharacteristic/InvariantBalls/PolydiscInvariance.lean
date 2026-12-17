import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.Frame
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LocalUniformization.ResolutionAndUniformization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ σ' : Type}

noncomputable def radiusPow (ρ : σ → ℝ) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => ρ i ^ n

def IsBoundedOnPolydisc (w : SeminormPoint k K) (ρ : σ → ℝ) (F : MvPowerSeries σ K) (t : ℝ) : Prop :=
  HasCoeffsIn w.R F ∧ ∀ d, w.v (coeff d F) * radiusPow ρ d ≤ t

def IsInvariantUnderPolydisc (w : SeminormPoint k K) (ρ : σ → ℝ) (τ : K → MvPowerSeries σ K) : Prop := ∀ f ∈ w.R, IsBoundedOnPolydisc w ρ (τ f) (w.v f)

abbrev IsInvariantUnderUnitPolydisc (w : SeminormPoint k K) (τ : K → MvPowerSeries σ K) : Prop := IsInvariantUnderPolydisc w (fun _ => 1) τ

noncomputable def rescaleFamily (v : σ → K) (τ : K → MvPowerSeries σ K) : K → MvPowerSeries σ K := fun f => rescale v (τ f)

def IsTranslationBall [Fintype σ] (k : Type u) [Field k] [Algebra k K] (q : K → MvPowerSeries σ K) (x : σ → K) (ε : σ → Bool) : Prop :=
  IsConstantCoeffSection q ∧ GeneratesOverPthPowers k x ∧ HasPDegree (ringExpChar K) K (Fintype.card σ) ∧ Translates q x ε X 1 ∧ ∀ i, ε i = true → x i ≠ 0

def IsInvariantUnderEtaleBall (η : SeminormPoint k K) : Prop := ∃ (n : ℕ) (q : PowerSeriesHom k K (Fin n)) (x : Fin n → K) (ε : Fin n → Bool) (r : ℝ),
  0 < r ∧ IsTranslationBall k q x ε ∧ IsInvariantUnderPolydisc η (fun _ => r) q

noncomputable def polynomialSubalgebra (S : Subalgebra k K) (σ : Type) : Subalgebra k (MvPowerSeries σ K) :=
  Algebra.adjoin k ((fun f => (C f : MvPowerSeries σ K)) '' (S : Set K) ∪ Set.range X)

def MovesPBasisRationally (k : Type u) [Field k] [Algebra k K] (τ : K → MvPowerSeries σ K) : Prop :=
  ∃ S : Set K, IsPGenerating (⊤ : Subalgebra k K) S ∧ ∀ f ∈ S, IsRationalModulo (Set.univ : Set K) 0 (τ f)

def IsCarriedBy (R S : Subalgebra k K) (τ : K → MvPowerSeries σ K) : Prop :=
  S ≤ R ∧ Preserves τ S ∧ (∃ t ∈ S, t ∈ nonUnitsIn R ∧ (∀ f ∈ S, ∀ n : ℕ, IsRationalModulo S (t ^ n) (τ f)) ∧
    ∀ c : k, ∃ G, HasCoeffsIn S G ∧ τ (algebraMap k K c) - C (algebraMap k K c) = C t * G) ∧ MovesPBasisRationally k τ

structure IsFamily (η : SeminormPoint k K) (R S : Subalgebra k K) (p : LocalPresentation k K) : Prop where
  grp : p.IsGroupLaw
  T_le : η.v p.T ≤ 1
  isInvariantUnderUnitPolydisc : IsInvariantUnderUnitPolydisc η p.τ
  frac : IsFractionSubalgebra S
  car : IsCarriedBy R S p.τ

def IsInPowerConductor (x : σ → K) (A : Subalgebra k K) (h : K) : Prop := (∀ i, x i ∈ A) ∧ h ∈ A ∧ h ≠ 0 ∧
  ∀ f ∈ A, h ^ ringExpChar K * f ∈ Subring.closure ({z | ∃ g ∈ A, z = g ^ ringExpChar K} ∪ Set.range x)

structure LogRegularLocalRing (η : SeminormPoint k K) where
  (r c d : ℕ)
  R : Subalgebra k K
  x : Fin r → K
  y : Fin c → K
  W : Fin d → K
  pt : IsPoint R
  cen : η.HasCenterOn R
  x_ne : ∀ i, x i ≠ 0
  maxl : nonUnitsIn R = spanIn R (Set.range x ∪ Set.range y)
  res : IsResiduePBasisLift R W
  dim : HasPDegree (ringExpChar K) K (r + c + d)

namespace LogRegularLocalRing
variable {η : SeminormPoint k K} (C : LogRegularLocalRing η)

abbrev CoordinateIndex : Type := Fin C.r ⊕ Fin C.c ⊕ Fin C.d

def coord : C.CoordinateIndex → K := Sum.elim C.x (Sum.elim C.y C.W)

def isLogCoord : C.CoordinateIndex → Bool := Sum.elim (fun _ => true) fun _ => false

def IsMonomial (f : K) : Prop := ∃ a : Fin C.r → ℤ, IsUnitIn C.R (f / ∏ i, C.x i ^ a i)

def IsAdaptedMonomial (f : K) : Prop := C.IsMonomial f ∧ (η.v f ≤ 1 → f ∈ C.R) ∧ (η.v f < 1 → f / ∏ i, C.x i ∈ C.R)

def HasMonomialDenominators (A : Subalgebra k K) : Prop := A ≤ C.R ∧ ∀ f ∈ C.R, ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A

def PreservesRingAndMonomials (τ : K → MvPowerSeries σ K) : Prop := Preserves τ C.R ∧ ∀ i, IsUnitMultiple C.R τ (C.x i)

def IsChart : Prop :=
  (∀ a : Fin C.r → ℤ, ∏ i, η.v (C.x i) ^ a i = 1 → a = 0) ∧
  (∀ f, f ≠ 0 → ∃ (n : ℕ) (a : Fin C.r → ℤ), 0 < n ∧ η.v f ^ n = ∏ i, η.v (C.x i) ^ a i) ∧
  ∀ f, η.v f ≤ 1 → ∃ q : Polynomial K, (∀ i, q.coeff i ∈ C.R) ∧ (∃ i, IsUnitIn C.R (q.coeff i)) ∧ η.v (q.eval f) < 1

def IsCoordinateTranslation (l : C.CoordinateIndex) (α : K → MvPowerSeries Unit K) : Prop :=
  IsConstantCoeffSection α ∧ ∀ i, α (C.coord i) = if i = l then
    (if C.isLogCoord i then MvPowerSeries.C (C.coord i) * (1 + X ()) else MvPowerSeries.C (C.coord i) + X ()) else MvPowerSeries.C (C.coord i)

end LogRegularLocalRing

def MovesVisibly (R : Subalgebra k K) (M : Set K) (τ : K → MvPowerSeries σ K) : Prop :=
  ∃ d, d ≠ 0 ∧ ((∃ f ∈ R, IsUnitIn R (coeff d (τ f))) ∨ ∃ m ∈ M, IsUnitIn R (coeff d (τ m) / m))

def IsPureTranscendentalBy {ι : Type} (i : K →ₐ[k] K') (v : ι → K') : Prop :=
  AlgebraicIndependent i.fieldRange v ∧ IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤

def IsGaussExtension {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ) (η : SeminormPoint k K) (η' : SeminormPoint k K') : Prop :=
  BallAppending.IsRestriction i η' η ∧ IsLocalizationOf (Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v)) η'.R ∧ (∀ a, η'.v (v a) = c a) ∧
  ∀ P : MvPolynomial ι K, (∀ d, P.coeff d ∈ η.R) → ∀ d,
    η.v (P.coeff d) * radiusPow c d ≤ η'.v (MvPolynomial.eval₂ (i : K →+* K') v P)

def IsExtensionFixing {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (τ : K → MvPowerSeries σ K) (τ' : K' → MvPowerSeries σ K') : Prop :=
  (∀ f d, coeff d (τ' (i f)) = i (coeff d (τ f))) ∧ ∀ a, τ' (v a) = C (v a)

def IsTorusFamily {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (i : Fin j) (p : LocalPresentation k K) : Prop :=
  ∃ l : Fin p.N, (∀ f ∈ K₀, p.τ f = C f) ∧ ∀ i', p.τ (χ i') = if i' = i then C (χ i') * (1 + X l) else C (χ i')

structure TorusInvariantData {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint k K) (A R₀ : Subalgebra k K)
    (P : List (LocalPresentation k K)) : Prop where
  val : η.R = ⊤
  nt : ∃ f, f ≠ 0 ∧ η.v f < 1
  fg : A.FG
  frac : IsFractionSubalgebra A
  mem : R₀ ∈ spec A
  cen : η.HasCenterOn R₀
  vars : IsPureTranscendentalBy K₀.val χ
  exists_isTorusFamily : ∀ i, ∃ p ∈ P, IsTorusFamily K₀ χ i p
  fam : ∀ p ∈ P, ∃ S, IsFamily η R₀ S p

def IsGaussPointOfBall (η : SeminormPoint k K) (q : K → MvPowerSeries σ K) (A : Subalgebra k K) (m : ℝ) (η₁ : SeminormPoint k K) : Prop :=
  η₁.R = ⊤ ∧ ∀ f ∈ A, IsBoundedOnPolydisc η (fun _ => m) (q f) (η₁.v f) ∧ ∃ d, η.v (coeff d (q f)) * m ^ Finsupp.degree d = η₁.v f

def IsBallInUnitBall (π : IdealSheaf k K) (τ : K → MvPowerSeries σ K) (y : Subalgebra k K) (w : SeminormPoint k K) (r : ℝ) : Prop :=
  (∀ f ∈ y, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1) ∧ ∀ m ∈ monomials π y, IsBoundedOnPolydisc w (fun _ => r) (τ m) (w.v m)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
