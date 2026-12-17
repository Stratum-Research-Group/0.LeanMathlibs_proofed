import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.PresentationFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation

open MvPowerSeries

inductive FamilySide | A | B
  deriving DecidableEq

def appendCoordinates {A : Type*} {r n m : ℕ} (X : Fin r → A) (θ : Fin n → A) (ω : Fin m → A) : Fin (r + n + m) → A :=
  Fin.append (Fin.append X θ) ω

structure TorusCharacterGrading (κ A : Type u) [Field κ] [CommRing A] [Algebra κ A] (j : ℕ) where
  pc : (Fin j → ℤ) → Submodule κ A
  one : (1 : A) ∈ pc 0
  mul : ∀ l l' x y, x ∈ pc l → y ∈ pc l' → x * y ∈ pc (l + l')
  internal : DirectSum.IsInternal pc

structure SharpChartMorphism (κ A : Type u) [Field κ] [CommRing A] [Algebra κ A] {r nθ nω : ℕ}
    (X : Fin r → A) (θ : Fin nθ → A) (ω : Fin nω → A) (π : A) where
  B : Type u
  [instCommRing : CommRing B]
  [instAlgebra : Algebra κ B]
  ft : Algebra.FiniteType κ B
  sg : B →ₐ[κ] A ⧸ Ideal.span {π}
  Xb : Fin r → B
  overX : ∀ i, sg (Xb i) = Ideal.Quotient.mk _ (X i)
  lam : Fin nθ → B
  θpull : ∀ i, sg (lam i) = Ideal.Quotient.mk _ (θ i)
  isOpenImmersion : AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom sg.toRingHom (fun k => Ideal.Quotient.mk (Ideal.span {π}) (ω k)))))

attribute [instance] SharpChartMorphism.instCommRing SharpChartMorphism.instAlgebra

structure MonomialChartDatum (p : ℕ) (κ A : Type u) [Field κ] [CommRing A] [Algebra κ A] (j : ℕ) where
  dom : IsDomain A
  noeth : IsNoetherianRing A
  r : ℕ
  nθ : ℕ
  nω : ℕ
  X : Fin r → A
  γ : Fin r → ℕ
  γpos : ∀ i, 0 < γ i
  r0 : ℕ
  r0pos : 0 < r0
  Xne : ∀ i, X i ≠ 0
  θ : FamilySide → Fin nθ → A
  ω : Fin nω → A
  pb : ∀ s, IsPBasisOfRing p (appendCoordinates X (θ s) ω)
  gr : TorusCharacterGrading κ A j
  wX : Fin r → Fin j → ℤ
  wθ : FamilySide → Fin nθ → Fin j → ℤ
  wω : Fin nω → Fin j → ℤ
  homX : ∀ i, X i ∈ gr.pc (wX i)
  homθ : ∀ s i, θ s i ∈ gr.pc (wθ s i)
  homω : ∀ k, ω k ∈ gr.pc (wω k)
  torX : ∃ lam : Fin r → Fin j → ℤ, ∀ i l, ∑ k, wX i k * lam l k = if i = l then 1 else 0
  sh : ∀ s, SharpChartMorphism κ A X (θ s) ω ((∏ i, X i ^ γ i) ^ r0)

namespace MonomialChartDatum
variable {p : ℕ} {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {j : ℕ}

def radius (D : MonomialChartDatum p κ A j) : A := ∏ i, D.X i ^ D.γ i
def boundaryElement (D : MonomialChartDatum p κ A j) : A := D.radius ^ D.r0
def numVars (D : MonomialChartDatum p κ A j) : ℕ := D.nθ + D.nω
def thetaParam (D : MonomialChartDatum p κ A j) (i : Fin D.nθ) : Fin D.numVars := Fin.castAdd D.nω i
def omegaParam (D : MonomialChartDatum p κ A j) (k : Fin D.nω) : Fin D.numVars := Fin.natAdd D.nθ k

end MonomialChartDatum

def IsMemberExpansion {p : ℕ} {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {j : ℕ} (D : MonomialChartDatum p κ A j)
    (s : FamilySide) (τ : A →+* MvPowerSeries (Fin D.numVars) A) : Prop :=
  (∀ f, constantCoeff (τ f) = f) ∧
  (∀ i, τ (D.X i) = C (D.X i)) ∧
  (∀ i, τ (D.θ s i) = C (D.θ s i) + C D.radius * X (D.thetaParam i)) ∧
  (∀ k, τ (D.ω k) = C (D.ω k) + X (D.omegaParam k))

structure ChartMember {p : ℕ} {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {j : ℕ} (D : MonomialChartDatum p κ A j)
    (s : FamilySide) where
  τ : A →+* MvPowerSeries (Fin D.numVars) A
  isTau : IsMemberExpansion D s τ

section
variable {p : ℕ} {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {j : ℕ}

def FixesSharpPullbackModRadius (D : MonomialChartDatum p κ A j) (s : FamilySide) (τ : A →+* MvPowerSeries (Fin D.numVars) A) : Prop :=
  ∀ f g : A, ∀ b : (D.sh s).B, (D.sh s).sg b = Ideal.Quotient.mk _ g → f - g ∈ Ideal.span {D.radius} →
    ∃ G : MvPowerSeries (Fin D.numVars) A, τ f - C f = C D.radius * G

def PreservesSharpPullbackModRadius (D : MonomialChartDatum p κ A j) (τA : A →+* MvPowerSeries (Fin D.numVars) A) : Prop :=
  ∀ g : A, ∀ b : (D.sh FamilySide.B).B, (D.sh FamilySide.B).sg b = Ideal.Quotient.mk _ g →
    ∀ d, ∃ h : A, ∃ b' : (D.sh FamilySide.B).B, (D.sh FamilySide.B).sg b' = Ideal.Quotient.mk _ h ∧
      coeff d (τA g) - h ∈ Ideal.span {D.radius}

end

section
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable (p : ℕ) [Fact p.Prime]

variable {p}
variable {κ K : Type u} [Field κ] [Field K] [Algebra κ K] {j : ℕ}

def sharpPullbackModRadiusAt (A : Subalgebra κ K) (D : MonomialChartDatum p κ A j) (s : FamilySide) (R : Subalgebra κ K) : Set K :=
  {f | f ∈ R ∧ ∃ a u : A, ∃ b c : (D.sh s).B, IsUnitIn R (u : K) ∧ (D.sh s).sg b = Ideal.Quotient.mk _ a ∧
    (D.sh s).sg c = Ideal.Quotient.mk _ u ∧ f - (a : K) / (u : K) ∈ spanIn R {((D.radius : A) : K)}}

structure GlobalChartFamily (F : TorusVarietyWithBoundary κ K j) where
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra κ K
  D : ∀ i, MonomialChartDatum p κ (A i) j
  T : K
  hT : ∀ i, (((D i).radius : A i) : K) = T
  r : ℕ
  X : Fin r → K
  hr : ∀ i, (D i).r = r
  hX : ∀ i k, (((D i).X (Fin.cast (hr i).symm k) : A i) : K) = X k
  chart : ∀ i, IsAffineChart (A i) ∧ spec (A i) ⊆ F.X
  cover : ∀ R ∈ F.X, ∃ i, R ∈ spec (A i)
  grad : ∀ i l, ∀ a : A i, a ∈ (D i).gr.pc l ↔ (a : K) ∈ F.G.pc l
  hπ : ∀ i, ∀ R ∈ spec (A i), F.π R = spanIn R {(((D i).boundaryElement : A i) : K)}
  coh : ∀ i l s, ∀ k : Fin (D l).nθ, ∀ R ∈ spec (A i) ∩ spec (A l),
    (((D l).θ s k : A l) : K) ∈ sharpPullbackModRadiusAt (A i) (D i) s R
  add : ∀ i, ∀ τA : A i →+* MvPowerSeries (Fin (D i).numVars) (A i), IsMemberExpansion (D i) FamilySide.A τA → PreservesSharpPullbackModRadius (D i) τA

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation
