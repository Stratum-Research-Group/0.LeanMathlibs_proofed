import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.Cubes
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
structure IsLogCoordSystem (π : Desingularization.LogRegularModels.IdealSheaf k K) (y : Subalgebra k K) {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool) (τ₀ : SeriesAlgHom k K σ) :
    Prop where
  move : IsDeformation τ₀
  tr : TranslatesCoords τ₀ x ε X 1
  sep : IsSeparablyGenerated k x
  card : Algebra.trdeg k K = (Fintype.card σ : ℕ)
  keeps : PreservesCoeffs τ₀ y
  scales : ∀ m ∈ Desingularization.LogRegularModels.monomials π y, MapsToUnitMultiple y τ₀ m
  mem : ∀ a, if ε a then ∃ m ∈ Desingularization.LogRegularModels.monomials π y, ∃ m' ∈ Desingularization.LogRegularModels.monomials π y, x a = m / m' else x a ∈ y
def logChartCoords {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : Fin r ⊕ Fin c ⊕ Fin d → K :=
  Sum.elim (fun i => (e i : K)) (Sum.elim y W)
def logChartFlags (r c d : ℕ) : Fin r ⊕ Fin c ⊕ Fin d → Bool := Sum.elim (fun _ => true) fun _ => false
def IsBallTranslation (i : K →ₐ[k] K') {σ : Type} (x : σ → K) (ε : σ → Bool) (T : K') (p : LocalPresentation k K') (e : Fin p.N ≃ σ) : Prop :=
  p.T = T ∧ TranslatesCoords p.τ (fun a => i (x (e a))) (fun a => ε (e a)) X T
end
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

structure LogChartBallPresentationProperties : Prop where
  pt : ∀ {K : Type u} [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (y : Subalgebra k K) (c : Desingularization.LogRegularModels.LogCoordinates y (π y)), IsPoint y → π y ⊆ y →
    (∃ f ∈ π y, f ≠ 0) → (∃ τ₀, IsLogCoordSystem π y (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsDeformation τ₀ → (IsLogTranslation c 1 τ₀ ↔ IsLogCoordSystem π y (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) τ₀)
  chart : ∀ {K : Type u} [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) Q
    (y : Fin c → K) (W : Fin d → K) a₀, LogCharts.IsEtaleLogChart π A e Q y W a₀ →
    ∃ τ₀ : SeriesAlgHom k K (Fin r ⊕ Fin c ⊕ Fin d), PreservesCoeffs τ₀ A ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, π R ⊆ R → IsLogCoordSystem π R (logChartCoords e y W) (logChartFlags r c d) τ₀
  into : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) (A R z : Subalgebra k K), IsDeformation τ →
    IsPoint z → SpansFractionField A → (∀ f ∈ A, HasCoeffsIn z (τ f)) → R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization A) → R ≤ z →
    ∀ f ∈ R, HasCoeffsIn z (τ f)
  ex : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : SeriesAlgHom k K σ), IsPureTranscendentalBasis i ![T] → IsDeformation τ₀ → TranslatesCoords τ₀ x ε X 1 → IsSeparablyGenerated k x →
    ∃ (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsBallTranslation i x ε T p e ∧ (∀ a, p.ε a = ε (e a)) ∧ p.IsGroupLaw
  sep : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type}
    (x : σ → K), IsPureTranscendentalBasis i ![T] → IsSeparablyGenerated k x → IsSeparablyGenerated k (Sum.elim (fun a => i (x a)) (fun _ : Unit => T))
  coef : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : SeriesAlgHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsDeformation τ₀ → TranslatesCoords τ₀ x ε X 1 →
    IsSeparablyGenerated k x → IsBallTranslation i x ε T p e → ∀ f d,
      coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f))
  pres_iff : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : Desingularization.LogRegularModels.IdealSheaf k K)
    (y : Subalgebra k K) (p : LocalPresentation k K'), IsBallPresentation i π y ![T] T p ↔
      ∃ (c : Desingularization.LogRegularModels.LogCoordinates y (π y)) (e : Fin p.N ≃ _), IsBallTranslation i (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) T p e
  rel : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : Desingularization.LogRegularModels.IdealSheaf k K)
    (y : Subalgebra k K) (z : Subalgebra k K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) τ₀
    (x' : σ' → K) (ε' : σ' → Bool) τ₀' (p p' : LocalPresentation k K') e e', IsPureTranscendentalBasis i ![T] → IsLogCoordSystem π y x ε τ₀ → IsLogCoordSystem π y x' ε' τ₀' →
    IsBallTranslation i x ε T p e → IsBallTranslation i x' ε' T p' e' → y.map i ≤ z → T ∈ z →
    ∃ c, IsReparametrization z c ∧ ∀ f, p'.τ f = subst c (p.τ f)
  deg : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} (c : σ → MvPowerSeries σ' K)
    (F : MvPowerSeries σ K), HasZeroConstantCoeffIn R c → ∀ d', coeff d' (subst c F) ∈
      Desingularization.LogRegularModels.spanIn R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d F}
def CubeTorusCompatible : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → (∀ f (S : AddSubgroup A.K), HasCoeffsIn S (A.c.tor.τ f) → HasCoeffsIn (i '' S) (B.c.tor.τ (i f))) ∧
  (∀ (R : Subalgebra k A.K) m, MapsToUnitMultiple R A.c.tor.τ m → MapsToUnitMultiple (R.map i) B.c.tor.τ (i m)) ∧
  ∃ s : ι → Fin B.c.tor.N, Function.Injective s ∧ ∀ a, B.c.tor.τ (v a) = C (v a) * (1 + X (s a))
def BallsPreservePoints : Prop := ∀ (A B : LocalizedFrame k) i T N s V C c J', IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p → ∀ u ∈ B.F.tube {z},
    ∀ R₀ ∈ B.space, Desingularization.LogRegularModels.Dominates z R₀ → ∀ f ∈ J' R₀, Desingularization.SemistableReduction.BallPresentations.gaussNorm u (p.τ f) ≤ B.idealNorm J' u) →
  ∀ z ∈ C.X, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p → PreservesCoeffs p.τ z
def ExistsBallFamily : Prop := ∀ (A B : LocalizedFrame k) i T N s V C c J', IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p → PreservesCoeffs p.τ z) →
  ∃ m : PresentationFamily C.X, (∀ l, (m.p l).T = T) ∧ ∀ z ∈ C.X, ∀ p ∈ m.presentationsAt z, IsBallPresentationAt i A.uniformizerIdeal V ![T] T z p ∧
    ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∃ (σ : Type) (_ : Fintype σ) (x : σ → A.K) (ε : σ → Bool) (τ₀ : SeriesAlgHom k A.K σ)
      (e : Fin p.N ≃ σ), IsLogCoordSystem A.uniformizerIdeal y x ε τ₀ ∧ IsBallTranslation i x ε T p e
def ExistsStableIdealNormEq : Prop := ∀ (A : LocalizedFrame k) (s J : Desingularization.LogRegularModels.IdealSheaf k A.K) (n : ℕ), A.IsStable s → A.IsStable J → IsStrictlyStable A.c A.space J →
  ∃ (D : Desingularization.LogRegularModels.IdealSheaf k A.K) (d : ℕ), A.IsStable D ∧
  ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenterOnBlowup A.F s w → A.idealNorm D w = A.idealNorm s w ^ d * maxDerivNorm A.F s J n w

structure ResidueMapInducedPresentationProperties : Prop where
  ex : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K')
    (p : LocalPresentation k K), IsResidueMap ξ ρ → PreservesCoeffs p.τ ξ → PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ) → p.T ∈ ξ → ∃ p', Induces ξ ρ p p'
  grp : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') p p',
    Function.Surjective ρ → Induces ξ ρ p p' → p.IsGroupLaw → p'.IsGroupLaw
  rep : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') p p' q q'
    (R : Subalgebra k K) (R' : Subalgebra k K'), Function.Surjective ρ → R ≤ ξ → residueImage ρ R ≤ R' → Induces ξ ρ p p' →
    Induces ξ ρ q q' → ((∃ c, IsReparametrization R c ∧ ∀ f, q.τ f = subst c (p.τ f)) →
      ∃ c, IsReparametrization R' c ∧ ∀ f, q'.τ f = subst c (p'.τ f)) ∧ (Commutes R p q → Commutes R' p' q')
  res : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') p p'
    (A : Subalgebra k K) (h : A ≤ ξ), Induces ξ ρ p p' → PreservesCoeffs p.τ A → p.T ∈ A →
    Induces A (ρ.comp (Subalgebra.inclusion h)) p p' ∧ PreservesCoeffs p'.τ (residueImage ρ A)
  coef : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') p p'
    (S : Set K) (f : ξ), Induces ξ ρ p p' → HasCoeffsIn S (p.τ f) → HasCoeffsIn (residueImageSet ρ S) (p'.τ (ρ f))
  tor : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {j}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) (G' : Desingularization.LogRegularModels.TorusGrading k K' j) p p', (∀ l x, x ∈ G'.pc l ↔ ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x) →
    Induces ξ ρ p p' → IsTorusPresentation G p → IsTorusPresentation G' p'
def ExistsRestrictedFrame : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c : ℕ), ξ ∈ A.space → IsResidueMap ξ ρ → Desingularization.SemistableReduction.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ) → IsStablePrincipal A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) →
  ∃ F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j, IsPrincipalUniformizer F' ∧ F'.X = restrictSpace A.space ρ ∧ F'.π = restrictIdeal A.space ρ φ ∧
    ∀ l x, x ∈ F'.G.pc l ↔ ∃ f : ξ, (f : A.K) ∈ A.F.G.pc l ∧ ρ f = x
def RestrictionPreservesUnitCondition : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K')
  (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c : ℕ), ξ ∈ A.space → IsResidueMap ξ ρ → Desingularization.SemistableReduction.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ) → IsStablePrincipal A φ → (1 : A.K) ∈ φ ξ →
  (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) → SncWhereRadiusUnit A →
  ∀ R' ∈ restrictSpace A.space ρ, ∀ R, LiesOverPoint A.space ρ R' R →
    (∀ a : ξ, (a : A.K) ∈ Desingularization.LogRegularModels.monomials A.F.π R → ρ a ≠ 0 → ρ a ∈ Desingularization.LogRegularModels.monomials (restrictIdeal A.space ρ φ) R') ∧
    ∀ m ∈ A.c.M, ∀ q ∈ m.presentationsAt R, ∀ t' q', Induces ξ ρ A.c.tor t' → Induces ξ ρ q q' → Desingularization.LogRegularModels.IsUnitIn R' q'.T →
      IsLogSubmersive (restrictIdeal A.space ρ φ) R' (composeList [t', q'])
end Desingularization.SemistableReduction.BallFamilies
