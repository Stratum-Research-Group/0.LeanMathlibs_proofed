import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
structure IsLogCoordinateSystem (π : IdealSheaf k K) (y : Subalgebra k K) {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ) :
    Prop where
  move : IsConstantCoeffSection τ₀
  tr : Translates τ₀ x ε X 1
  sep : GeneratesOverPthPowers k x
  card : HasPDegree (ringExpChar K) K (Fintype.card σ)
  keeps : Preserves τ₀ y
  scales : ∀ m ∈ monomials π y, IsUnitMultiple y τ₀ m
  mem : ∀ a, if ε a then ∃ m ∈ monomials π y, ∃ m' ∈ monomials π y, x a = m / m' else x a ∈ y
  rat : IsRationalAt π y τ₀
def logCoords {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : Fin r ⊕ Fin c ⊕ Fin d → K :=
  Sum.elim (fun i => (e i : K)) (Sum.elim y W)
def logCoordFlags (r c d : ℕ) : Fin r ⊕ Fin c ⊕ Fin d → Bool := Sum.elim (fun _ => true) fun _ => false
def IsBallTranslation (i : K →ₐ[k] K') {σ : Type} (x : σ → K) (ε : σ → Bool) (T : K') (p : LocalPresentation k K') (e : Fin p.N ≃ σ) : Prop :=
  p.T = T ∧ Translates p.τ (fun a => i (x (e a))) (fun a => ε (e a)) X T
end
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

structure BallTranslationProperties : Prop where
  pt : ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf k K) (y : Subalgebra k K) (c : LogCoordinates y (π y)), IsPoint y → π y ⊆ y →
    (∃ f ∈ π y, f ≠ 0) → (∃ τ₀, IsLogCoordinateSystem π y (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsConstantCoeffSection τ₀ → (IsLogTaylorTranslation c 1 τ₀ ↔ IsLogCoordinateSystem π y (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) τ₀)
  chart : ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) Q
    (y : Fin c → K) (W : Fin d → K) a₀, LogCharts.IsLogChart π A e Q y W a₀ →
    ∃ τ₀ : PowerSeriesHom k K (Fin r ⊕ Fin c ⊕ Fin d), Preserves τ₀ A ∧ ∀ R ∈ spec A, π R ⊆ R → IsLogCoordinateSystem π R (logCoords e y W) (logCoordFlags r c d) τ₀
  into : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) (A R z : Subalgebra k K), IsConstantCoeffSection τ →
    IsPoint z → IsFractionSubalgebra A → (∀ f ∈ A, HasCoeffsIn z (τ f)) → R ∈ spec (GlobalPresentations.normalization A) → R ≤ z →
    ∀ f ∈ R, HasCoeffsIn z (τ f)
  ex : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ), IsAlgIndepGenerators i ![T] → IsConstantCoeffSection τ₀ → Translates τ₀ x ε X 1 → GeneratesOverPthPowers k x →
    ∃ (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsBallTranslation i x ε T p e ∧ (∀ a, p.ε a = ε (e a)) ∧ p.IsGroupLaw
  sep : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type}
    (x : σ → K), IsAlgIndepGenerators i ![T] → GeneratesOverPthPowers k x → GeneratesOverPthPowers k (Sum.elim (fun a => i (x a)) (fun _ : Unit => T))
  coef : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsConstantCoeffSection τ₀ → Translates τ₀ x ε X 1 →
    GeneratesOverPthPowers k x → IsBallTranslation i x ε T p e → ∀ f d,
      coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f))
  pres_iff : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K)
    (y : Subalgebra k K) (p : LocalPresentation k K'), IsBallPresentation i π y ![T] T p ↔
      ∃ (c : LogCoordinates y (π y)) (e : Fin p.N ≃ _), IsBallTranslation i (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) T p e
  rel : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K)
    (y : Subalgebra k K) (z : Subalgebra k K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) τ₀
    (x' : σ' → K) (ε' : σ' → Bool) τ₀' (p p' : LocalPresentation k K') e e', IsAlgIndepGenerators i ![T] → IsLogCoordinateSystem π y x ε τ₀ → IsLogCoordinateSystem π y x' ε' τ₀' →
    IsBallTranslation i x ε T p e → IsBallTranslation i x' ε' T p' e' → y.map i ≤ z → T ∈ z →
    ∃ c, IsReparametrization z c ∧ ∀ f, p'.τ f = subst c (p.τ f)
  deg : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} (c : σ → MvPowerSeries σ' K)
    (F : MvPowerSeries σ K), HasZeroConstantCoeffIn R c → ∀ d', coeff d' (subst c F) ∈
      spanIn R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d F}
def TorusActsOnCube : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → (∀ f (S : AddSubgroup A.K), HasCoeffsIn S (A.c.tor.τ f) → HasCoeffsIn (i '' S) (B.c.tor.τ (i f))) ∧
  (∀ (R : Subalgebra k A.K) m, IsUnitMultiple R A.c.tor.τ m → IsUnitMultiple (R.map i) B.c.tor.τ (i m)) ∧
  ∃ s : ι → Fin B.c.tor.N, Function.Injective s ∧ ∀ a, B.c.tor.τ (v a) = C (v a) * (1 + X (s a))
def BallsPreservePoints : Prop := ∀ (A B : LocalizedFrame k) i T N s V C c J', IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → ∀ u ∈ B.F.tube {z},
    ∀ R₀ ∈ B.space, Dominates z R₀ → ∀ f ∈ J' R₀, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u (p.τ f) ≤ B.idealNorm J' u) →
  ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → Preserves p.τ z
def ExistsBallFamily : Prop := ∀ (A B : LocalizedFrame k) i T N s V C c J', IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → Preserves p.τ z) →
  ∃ m : PresentationFamily C.X, (∀ l, (m.p l).T = T) ∧ ∀ z ∈ C.X, ∀ p ∈ m.presentationsAt z, IsBallPresentationAt i A.boundaryIdeal V ![T] T z p ∧
    ∀ y ∈ V, Dominates z (y.map i) → ∃ (σ : Type) (_ : Fintype σ) (x : σ → A.K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k A.K σ)
      (e : Fin p.N ≃ σ), IsLogCoordinateSystem A.boundaryIdeal y x ε τ₀ ∧ IsBallTranslation i x ε T p e
def ExistsIdealOfDerivativeNorm : Prop := ∀ (A : LocalizedFrame k) (s J : IdealSheaf k A.K) (n : ℕ), A.IsStable s → A.IsStable J → IsStrictlyStable A.c A.space J →
  ∃ (D : IdealSheaf k A.K) (d : ℕ), A.IsStable D ∧
  ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s w → A.idealNorm D w = A.idealNorm s w ^ d * maxDerivNorm A.F s J n w

structure InducedPresentationProperties : Prop where
  ex : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K')
    (p : LocalPresentation k K), IsResidueMap ξ ρ → Preserves p.τ ξ → Preserves p.τ (nonUnitsIn ξ) → p.T ∈ ξ → ∃ p', InducesPresentation ξ ρ p p'
  grp : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') p p',
    Function.Surjective ρ → InducesPresentation ξ ρ p p' → p.IsGroupLaw → p'.IsGroupLaw
  rep : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') p p' q q'
    (R : Subalgebra k K) (R' : Subalgebra k K'), Function.Surjective ρ → R ≤ ξ → residueImage ρ R ≤ R' → InducesPresentation ξ ρ p p' →
    InducesPresentation ξ ρ q q' → ((∃ c, IsReparametrization R c ∧ ∀ f, q.τ f = subst c (p.τ f)) →
      ∃ c, IsReparametrization R' c ∧ ∀ f, q'.τ f = subst c (p'.τ f)) ∧ (PresentationsCommute R p q → PresentationsCommute R' p' q')
  res : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') p p'
    (A : Subalgebra k K) (h : A ≤ ξ), InducesPresentation ξ ρ p p' → Preserves p.τ A → p.T ∈ A →
    InducesPresentation A (ρ.comp (Subalgebra.inclusion h)) p p' ∧ Preserves p'.τ (residueImage ρ A)
  coef : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') p p'
    (S : Set K) (f : ξ), InducesPresentation ξ ρ p p' → HasCoeffsIn S (p.τ f) → HasCoeffsIn (residueImageSet ρ S) (p'.τ (ρ f))
  tor : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {j}
    (G : TorusGrading k K j) (G' : TorusGrading k K' j) p p', (∀ l x, x ∈ G'.pc l ↔ ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x) →
    InducesPresentation ξ ρ p p' → IsTorusPresentation G p → IsTorusPresentation G' p'
def ExistsRestrictedFrame : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : IdealSheaf k A.K) (r c : ℕ), ξ ∈ A.space → IsResidueMap ξ ρ → Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.IsStrictlyStable A.c (closureIdeal ξ) → IsStablePrincipal A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) →
  ∃ F' : TorusVarietyWithBoundary k K' A.j, BoundaryIdealPrincipal F' ∧ F'.X = restrictSpace A.space ρ ∧ F'.π = restrictIdeal A.space ρ φ ∧
    ∀ l x, x ∈ F'.G.pc l ↔ ∃ f : ξ, (f : A.K) ∈ A.F.G.pc l ∧ ρ f = x
def RestrictionPreservesUnit : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : IdealSheaf k A.K) (r c : ℕ), ξ ∈ A.space → IsResidueMap ξ ρ → Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.IsStrictlyStable A.c (closureIdeal ξ) → IsStablePrincipal A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) → IsSncWhereRadiusIsUnit A →
  ∀ R' ∈ restrictSpace A.space ρ, ∀ R, LiesOverInClosure A.space ρ R' R →
    (∀ a : ξ, (a : A.K) ∈ monomials A.F.π R → ρ a ≠ 0 → ρ a ∈ monomials (restrictIdeal A.space ρ φ) R') ∧
    ∀ m ∈ A.c.M, ∀ q ∈ m.presentationsAt R, ∀ t' q', InducesPresentation ξ ρ A.c.tor t' → InducesPresentation ξ ρ q q' → IsUnitIn R' q'.T →
      IsLogSubmersive (restrictIdeal A.space ρ φ) R' (wordExpansion [t', q']) ∧ IsRationalAt (restrictIdeal A.space ρ φ) R' q'.τ
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
