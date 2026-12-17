import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FramesAndCubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.ResolutionAndLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ σ' : Type}

noncomputable def radiusPow (ρ : σ → ℝ) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => ρ i ^ n

def IsBoundedOnPolydisc (w : SeminormPoint vk K) (ρ : σ → ℝ) (F : MvPowerSeries σ K) (t : ℝ) : Prop :=
  HasCoeffsIn w.R F ∧ ∀ d, w.v (coeff d F) * radiusPow ρ d ≤ t

def IsInvariantUnderPolydisc (w : SeminormPoint vk K) (ρ : σ → ℝ) (τ : K → MvPowerSeries σ K) : Prop := ∀ f ∈ w.R, IsBoundedOnPolydisc w ρ (τ f) (w.v f)

abbrev IsInvariantUnderUnitPolydisc (w : SeminormPoint vk K) (τ : K → MvPowerSeries σ K) : Prop := IsInvariantUnderPolydisc w (fun _ => 1) τ

noncomputable def rescaleBy (v : σ → K) (τ : K → MvPowerSeries σ K) : K → MvPowerSeries σ K := fun f => rescale v (τ f)

def IsTranslationBall [Fintype σ] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (q : K → MvPowerSeries σ K) (x : σ → K) (ε : σ → Bool) : Prop :=
  IsDeformationMap q ∧ IsSeparablyGenerated vk x ∧ Algebra.trdeg k K = (Fintype.card σ : ℕ) ∧ IsTranslationBy q x ε X 1 ∧ ∀ i, ε i = true → x i ≠ 0

def IsInvariantUnderEtaleBall (η : SeminormPoint vk K) : Prop := ∃ (n : ℕ) (q : PowerSeriesHom vk K (Fin n)) (x : Fin n → K) (ε : Fin n → Bool) (r : ℝ),
  0 < r ∧ IsTranslationBall vk q x ε ∧ IsInvariantUnderPolydisc η (fun _ => r) q

noncomputable def polynomialSubalgebra (S : Subalgebra vk.integer K) (σ : Type) : Subalgebra vk.integer (MvPowerSeries σ K) :=
  Algebra.adjoin vk.integer ((fun f => (C f : MvPowerSeries σ K)) '' (S : Set K) ∪ Set.range X)

def HasUnitCoeff (R : Subalgebra vk.integer K) (F : MvPowerSeries σ K) : Prop := ∃ d, IsUnitIn R (coeff d F)

def IsInHenselization (R S : Subalgebra vk.integer K) (τ : K → MvPowerSeries σ K) : Prop :=
  S ≤ R ∧ MapsCoeffsInto τ S ∧ ∃ (θ n₀ d₀ : MvPowerSeries σ K) (G : Polynomial (MvPowerSeries σ K)), HasCoeffsIn S θ ∧ G.Monic ∧
    (∀ i, G.coeff i ∈ polynomialSubalgebra S σ) ∧ G.eval θ = 0 ∧ HasUnitCoeff R ((Polynomial.derivative G).eval θ) ∧
    n₀ ∈ polynomialSubalgebra S σ ∧ d₀ ∈ polynomialSubalgebra S σ ∧ HasUnitCoeff R d₀ ∧ HasCoeffsIn (nonunitsIn R) (d₀ * θ - n₀) ∧
    (∀ f ∈ S, ∃ P₁ ∈ polynomialSubalgebra S σ ⊔ Algebra.adjoin vk.integer {θ}, ∃ P₂ ∈ polynomialSubalgebra S σ ⊔ Algebra.adjoin vk.integer {θ}, HasUnitCoeff R P₂ ∧ P₂ * τ f = P₁) ∧
    HasCoeffsInFieldOfDefinition vk θ

structure IsFamilyAt (η : SeminormPoint vk K) (R S : Subalgebra vk.integer K) (p : LocalPresentation vk K) : Prop where
  grp : p.HasGroupLaw
  T_le : η.v p.T ≤ 1
  isInvariantUnderUnitPolydisc : IsInvariantUnderUnitPolydisc η p.τ
  frac : IsFractionSubalgebra S
  car : IsInHenselization R S p.τ

def IsSeparableAlgebraic {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] (τ : K → MvPowerSeries σ K) : Prop :=
  ∀ f, ∃ G : Polynomial (MvPowerSeries σ K), (∀ i, G.coeff i ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) ∧ G.eval (τ f) = 0 ∧
    (Polynomial.derivative G).eval (τ f) ≠ 0

def IsStandardEtale (S : Set K) (x : σ → K) (A : Subalgebra vk.integer K) (h : K) : Prop := ∃ (θ : K) (g : Polynomial K), g.Monic ∧
  (∀ i, g.coeff i ∈ Algebra.adjoin vk.integer S) ∧ g.eval θ = 0 ∧ θ ∈ A ∧ (∀ i, x i ∈ A) ∧ h ≠ 0 ∧
  (∃ h' ∈ Algebra.adjoin vk.integer (insert θ S), h = h' * (Polynomial.derivative g).eval θ) ∧
  ∀ f ∈ A, ∃ n : ℕ, h ^ n * f ∈ Algebra.adjoin vk.integer (insert θ S)

structure FramedSemistableRing (η : SeminormPoint vk K) where
  (r c d : ℕ)
  R : Subalgebra vk.integer K
  x : Fin r → K
  y : Fin c → K
  W : Fin d → K
  pt : IsPoint R
  cen : η.HasCenter R
  x_ne : ∀ i, x i ≠ 0
  ϖ : k
  ϖne : ϖ ≠ 0
  ϖlt : vk ϖ < 1
  x0 : algebraMap k K ϖ / ∏ i, x i ∈ R
  s : ℕ := 0
  x' : Fin s → K := fun _ => 1
  x'unit : ∀ a, IsUnitIn η.R (x' a) := by intro a; exact ⟨by simp, by simp, by simp⟩
  maxl : nonunitsIn R = span R ({f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K c} ∪ {algebraMap k K ϖ / ∏ i, x i} ∪ Set.range x ∪ Set.range y ∪
    Set.range x')
  res : IsResidueTranscendenceBasis R W
  sep : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R ∧
    IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))
  dim : Algebra.trdeg k K = (r + c + d + s : ℕ)

namespace FramedSemistableRing
variable {η : SeminormPoint vk K} (C : FramedSemistableRing η)

abbrev CoordIndex : Type := Fin C.r ⊕ Fin C.c ⊕ Fin C.d ⊕ Fin C.s

def coord : C.CoordIndex → K := Sum.elim C.x (Sum.elim C.y (Sum.elim C.W C.x'))

def isMultiplicative : C.CoordIndex → Bool := Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) fun _ => true))

def complementaryCoord : K := algebraMap k K C.ϖ / ∏ i, C.x i

def IsMonomial (f : K) : Prop := ∃ (γ : k) (a : Fin C.r → ℤ) (b : Fin C.s → ℤ), γ ≠ 0 ∧
  IsUnitIn C.R (f / (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j))

def IsAdaptedMonomial (f : K) : Prop := C.IsMonomial f ∧ (η.v f ≤ 1 → f ∈ C.R) ∧
  (η.v f < 1 → f ∈ span C.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c})

def HasMonomialDenominators (A : Subalgebra vk.integer K) : Prop := A ≤ C.R ∧ ∀ f ∈ C.R, ∃ b ∈ A, C.IsMonomial b ∧ f * b ∈ A

def PreservesCoordinates (τ : K → MvPowerSeries σ K) : Prop := MapsCoeffsInto τ C.R ∧ (∀ i, ScalesByUnit C.R τ (C.x i)) ∧ ∀ j, ScalesByUnit C.R τ (C.x' j)

def IsChart : Prop :=
  η.R = ⊤ ∧
  (∀ (γ : k) (a : Fin C.r → ℤ), γ ≠ 0 → ∏ i, η.v (C.x i) ^ a i = ((vk γ : NNReal) : ℝ) → a = 0) ∧
  (∀ f, f ≠ 0 → ∃ (n : ℕ) (γ : k) (a : Fin C.r → ℤ), 0 < n ∧ γ ≠ 0 ∧ η.v f ^ n = ((vk γ : NNReal) : ℝ) * ∏ i, η.v (C.x i) ^ a i) ∧
  (∀ f, η.v f ≤ 1 → ∃ q : MvPolynomial (Option (Fin C.d)) k, IsPrimitive vk q ∧
    η.v (MvPolynomial.aeval (fun o => Option.elim o f C.W) q) < 1) ∧
  C.s = 0

def IsCoordinateTranslation (l : C.CoordIndex) (α : K → MvPowerSeries Unit K) : Prop :=
  IsDeformationMap α ∧ α C.complementaryCoord * ∏ i, α (C.x i) = MvPowerSeries.C (algebraMap k K C.ϖ) ∧ ∀ i, α (C.coord i) = if i = l then
    (if C.isMultiplicative i then MvPowerSeries.C (C.coord i) * (1 + X ()) else MvPowerSeries.C (C.coord i) + X ()) else MvPowerSeries.C (C.coord i)

end FramedSemistableRing

def MovesVisibly (R : Subalgebra vk.integer K) (M : Set K) (τ : K → MvPowerSeries σ K) : Prop :=
  ∃ d, d ≠ 0 ∧ ((∃ f ∈ R, IsUnitIn R (coeff d (τ f))) ∨ ∃ m ∈ M, IsUnitIn R (coeff d (τ m) / m))

def IsPurelyTranscendentalBy {ι : Type} (i : K →ₐ[k] K') (v : ι → K') : Prop :=
  AlgebraicIndependent i.fieldRange v ∧ IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤

def IsGaussExtension {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ) (η : SeminormPoint vk K) (η' : SeminormPoint vk K') : Prop :=
  CubeTowers.IsRestriction i η' η ∧ IsLocalizationOf (Algebra.adjoin vk.integer (i '' (η.R : Set K) ∪ Set.range v)) η'.R ∧ (∀ a, η'.v (v a) = c a) ∧
  ∀ P : MvPolynomial ι K, (∀ d, P.coeff d ∈ η.R) → ∀ d,
    η.v (P.coeff d) * radiusPow c d ≤ η'.v (MvPolynomial.eval₂ (i : K →+* K') v P)

def IsExtensionFixing {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (τ : K → MvPowerSeries σ K) (τ' : K' → MvPowerSeries σ K') : Prop :=
  (∀ f d, coeff d (τ' (i f)) = i (coeff d (τ f))) ∧ ∀ a, τ' (v a) = C (v a)

def IsTorusPresentation {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (i : Fin j) (p : LocalPresentation vk K) : Prop :=
  ∃ l : Fin p.N, (∀ f ∈ K₀, p.τ f = C f) ∧ ∀ i', p.τ (χ i') = if i' = i then C (χ i') * (1 + X l) else C (χ i')

structure TorusInvariantSetup {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K)
    (P : List (LocalPresentation vk K)) : Prop where
  val : η.R = ⊤
  nt : ∃ f, f ≠ 0 ∧ η.v f < 1
  ground : ∀ c : k, η.v (algebraMap k K c) = vk c
  fg : A.FG
  frac : IsFractionSubalgebra A
  mem : R₀ ∈ spec A
  cen : η.HasCenter R₀
  vars : IsPurelyTranscendentalBy K₀.val χ
  exists_isTorusPresentation : ∀ i, ∃ p ∈ P, IsTorusPresentation K₀ χ i p
  fam : ∀ p ∈ P, ∃ S, IsFamilyAt η R₀ S p

def IsScaledExtension (i : K →ₐ[k] K') (u : K') (q : K → MvPowerSeries σ K) (ψ : K' → MvPowerSeries σ K') : Prop :=
  IsDeformationMap ψ ∧ (∀ f d, coeff d (ψ (i f)) = u ^ Finsupp.degree d * i (coeff d (q f))) ∧ ψ u = C u

def IsGaussPointOfBall (η : SeminormPoint vk K) (q : K → MvPowerSeries σ K) (A : Subalgebra vk.integer K) (m : ℝ) (η₁ : SeminormPoint vk K) : Prop :=
  η₁.R = ⊤ ∧ ∀ f ∈ A, IsBoundedOnPolydisc η (fun _ => m) (q f) (η₁.v f) ∧ ∃ d, η.v (coeff d (q f)) * m ^ Finsupp.degree d = η₁.v f

def IsBallInUnitBall (π : IdealSheaf vk K) (τ : K → MvPowerSeries σ K) (y : Subalgebra vk.integer K) (w : SeminormPoint vk K) (r : ℝ) : Prop :=
  (∀ f ∈ y, IsBoundedOnPolydisc w (fun _ => r) (τ f) 1) ∧ ∀ m ∈ monomials π y, IsBoundedOnPolydisc w (fun _ => r) (τ m) (w.v m)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
