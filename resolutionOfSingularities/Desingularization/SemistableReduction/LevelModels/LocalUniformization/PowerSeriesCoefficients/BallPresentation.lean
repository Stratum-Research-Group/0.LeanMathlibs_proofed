import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
structure IsLogCoordSystem (π : IdealSheaf vk K) (y : Subalgebra vk.integer K) {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom vk K σ) :
    Prop where
  move : IsDeformationMap τ₀
  tr : IsTranslationBy τ₀ x ε X 1
  sep : IsSeparablyGenerated vk x
  card : Algebra.trdeg k K = (Fintype.card σ : ℕ)
  keeps : MapsCoeffsInto τ₀ y
  scales : ∀ m ∈ monomials π y, ScalesByUnit y τ₀ m
  mem : ∀ a, if ε a then ∃ m ∈ monomials π y, ∃ m' ∈ monomials π y, x a = m / m' else x a ∈ y
def logCoords {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : Fin r ⊕ Fin c ⊕ Fin d → K :=
  Sum.elim (fun i => (e i : K)) (Sum.elim y W)
def logCoordIsMonomial (r c d : ℕ) : Fin r ⊕ Fin c ⊕ Fin d → Bool := Sum.elim (fun _ => true) fun _ => false
def IsBallTranslation (i : K →ₐ[k] K') {σ : Type} (x : σ → K) (ε : σ → Bool) (T : K') (p : LocalPresentation vk K') (e : Fin p.N ≃ σ) : Prop :=
  p.T = T ∧ IsTranslationBy p.τ (fun a => i (x (e a))) (fun a => ε (e a)) X T
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

structure BallPresentationProperties : Prop where
  pt : ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf vk K) (y : Subalgebra vk.integer K) (c : LogCoordinates y (π y)), IsPoint y → π y ⊆ y →
    (∃ f ∈ π y, f ≠ 0) → (∃ τ₀, IsLogCoordSystem π y (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) τ₀) ∧
    ∀ τ₀ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsDeformationMap τ₀ → (IsLogTranslation c 1 τ₀ ↔ IsLogCoordSystem π y (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) τ₀)
  chart : ∀ {K : Type u} [Field K] [Algebra k K] (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) {r c d : ℕ} (e : Fin r → Kˣ) Q
    (y : Fin c → K) (W : Fin d → K) a₀, LogCharts.IsLogChart π A e Q y W a₀ →
    ∃ τ₀ : PowerSeriesHom vk K (Fin r ⊕ Fin c ⊕ Fin d), MapsCoeffsInto τ₀ A ∧ ∀ R ∈ spec A, π R ⊆ R → IsLogCoordSystem π R (logCoords e y W) (logCoordIsMonomial r c d) τ₀
  into : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) (A R z : Subalgebra vk.integer K), IsDeformationMap τ →
    IsPoint z → IsFractionSubalgebra A → (∀ f ∈ A, HasCoeffsIn z (τ f)) → R ∈ spec (GlobalPrincipalization.normalization A) → R ≤ z →
    ∀ f ∈ R, HasCoeffsIn z (τ f)
  ex : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom vk K σ), IsPureTranscendentalGeneratedBy i ![T] → IsDeformationMap τ₀ → IsTranslationBy τ₀ x ε X 1 → IsSeparablyGenerated vk x →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ₀ →
    Algebra.EssFiniteType k K → Algebra.EssFiniteType k K' →
    ∃ (p : LocalPresentation vk K') (e : Fin p.N ≃ σ), IsBallTranslation i x ε T p e ∧ (∀ a, p.ε a = ε (e a)) ∧ p.HasGroupLaw
  sep : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type}
    (x : σ → K), IsPureTranscendentalGeneratedBy i ![T] → IsSeparablyGenerated vk x → IsSeparablyGenerated vk (Sum.elim (fun a => i (x a)) (fun _ : Unit => T))
  coef : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom vk K σ) (p : LocalPresentation vk K') (e : Fin p.N ≃ σ), IsDeformationMap τ₀ → IsTranslationBy τ₀ x ε X 1 →
    IsSeparablyGenerated vk x → IsBallTranslation i x ε T p e → ∀ f d,
      coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f))
  pres_iff : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : IdealSheaf vk K)
    (y : Subalgebra vk.integer K) (p : LocalPresentation vk K'), IsBallPresentation i π y ![T] T p ↔
      ∃ (c : LogCoordinates y (π y)) (e : Fin p.N ≃ _), IsBallTranslation i (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) T p e
  rel : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : IdealSheaf vk K)
    (y : Subalgebra vk.integer K) (z : Subalgebra vk.integer K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) τ₀
    (x' : σ' → K) (ε' : σ' → Bool) τ₀' (p p' : LocalPresentation vk K') e e', IsPureTranscendentalGeneratedBy i ![T] →
    Algebra.EssFiniteType k K → Algebra.EssFiniteType k K' → IsLogCoordSystem π y x ε τ₀ → IsLogCoordSystem π y x' ε' τ₀' →
    IsBallTranslation i x ε T p e → IsBallTranslation i x' ε' T p' e' → y.map (i.restrictScalars vk.integer) ≤ z → T ∈ z →
    ∃ c, IsChangeOfParameters z c ∧ ∀ f, p'.τ f = subst c (p.τ f)
  deg : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra vk.integer K} (c : σ → MvPowerSeries σ' K)
    (F : MvPowerSeries σ K), HasCoeffsInWithoutConstant R c → ∀ d', coeff d' (subst c F) ∈
      span R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d F}
def CubeTorusCompat : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → (∀ f (S : AddSubgroup A.K), HasCoeffsIn S (A.c.tor.τ f) → HasCoeffsIn (i '' S) (B.c.tor.τ (i f))) ∧
  (∀ (R : Subalgebra vk.integer A.K) m, ScalesByUnit R A.c.tor.τ m → ScalesByUnit (R.map (i.restrictScalars vk.integer)) B.c.tor.τ (i m)) ∧
  ∃ s : ι → Fin B.c.tor.N, Function.Injective s ∧ ∀ a, B.c.tor.τ (v a) = C (v a) * (1 + X (s a))
def BallPreservesPoints : Prop := ∀ (A B : LocalizedFrame vk) i T N s V C c J', IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → ∀ u ∈ B.F.tube {z},
    ∀ R₀ ∈ B.variety, Dominates z R₀ → ∀ f ∈ J' R₀, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u (p.τ f) ≤ B.idealNorm J' u) →
  ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → MapsCoeffsInto p.τ z
def ExistsBallFamily : Prop := ∀ (A B : LocalizedFrame vk) i T N s V C c J', IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → MapsCoeffsInto p.τ z) →
  ∃ m : PresentationFamily C.X, (∀ l, (m.p l).T = T) ∧
  (∃ K₀ : Subfield B.K, IsFieldOfDefinition vk K₀ ∧ T ∈ K₀ ∧ (∀ l, ∀ f ∈ K₀, ∀ d, coeff d ((m.p l).τ f) ∈ K₀) ∧
    ∀ l l', ∀ R ∈ spec (m.A l) ∩ spec (m.A l'), ∃ c, IsChangeOfParameters R c ∧ (∀ a d, coeff d (c a) ∈ K₀) ∧
      ∀ f, (m.p l').τ f = subst c ((m.p l).τ f)) ∧
  ∀ z ∈ C.X, ∀ p ∈ m.presentationsAt z, IsBallPresentationAt i A.boundaryIdeal V ![T] T z p ∧
    ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∃ (σ : Type) (_ : Fintype σ) (x : σ → A.K) (ε : σ → Bool) (τ₀ : PowerSeriesHom vk A.K σ)
      (e : Fin p.N ≃ σ), IsLogCoordSystem A.boundaryIdeal y x ε τ₀ ∧ IsBallTranslation i x ε T p e
def ExistsDiffIdealOfStrictlyStable : Prop := ∀ (A : LocalizedFrame vk) (s J : IdealSheaf vk A.K) (n : ℕ), A.IsStableIdeal s → A.IsStableIdeal J → IsStrictlyStable A.c A.variety J →
  ∃ (D : IdealSheaf vk A.K) (d : ℕ), A.IsStableIdeal D ∧
  ∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F s w → A.idealNorm D w = A.idealNorm s w ^ d * maxTaylorCoeffNorm A.F s J n w

structure InducedPresentationProperties : Prop where
  ex : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K')
    (p : LocalPresentation vk K), IsResidueMap ξ ρ →
    Algebra.EssFiniteType k K → Algebra.EssFiniteType k K' → IsPoint ξ →
    MapsCoeffsInto p.τ ξ → MapsCoeffsInto p.τ (nonunitsIn ξ) → p.T ∈ ξ → ∃ p', InducesPresentation ξ ρ p p'
  grp : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') p p',
    Function.Surjective ρ → InducesPresentation ξ ρ p p' → p.HasGroupLaw → p'.HasGroupLaw
  rep : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') p p' q q'
    (R : Subalgebra vk.integer K) (R' : Subalgebra vk.integer K'), Function.Surjective ρ →
    Algebra.EssFiniteType k K → Algebra.EssFiniteType k K' → IsPoint ξ → R ≤ ξ → residueImage ρ R ≤ R' → InducesPresentation ξ ρ p p' →
    InducesPresentation ξ ρ q q' → ((∃ c, IsChangeOfParameters R c ∧ ∀ f, q.τ f = subst c (p.τ f)) →
      ∃ c, IsChangeOfParameters R' c ∧ ∀ f, q'.τ f = subst c (p'.τ f)) ∧ (CommuteUpToSubstitution R p q → CommuteUpToSubstitution R' p' q')
  res : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') p p'
    (A : Subalgebra vk.integer K) (h : A ≤ ξ), InducesPresentation ξ ρ p p' → MapsCoeffsInto p.τ A → p.T ∈ A →
    InducesPresentation A (ρ.comp (Subalgebra.inclusion h)) p p' ∧ MapsCoeffsInto p'.τ (residueImage ρ A)
  coef : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') p p'
    (S : Set K) (f : ξ), InducesPresentation ξ ρ p p' → HasCoeffsIn S (p.τ f) → HasCoeffsIn (residueImageSet ρ S) (p'.τ (ρ f))
  tor : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') {j}
    (G : TorusGrading vk K j) (G' : TorusGrading vk K' j) p p', (∀ l x, x ∈ G'.pc l ↔ ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x) →
    InducesPresentation ξ ρ p p' → IsTorusPresentation G p → IsTorusPresentation G' p'
def ExistsResidueFrame : Prop := ∀ (A : LocalizedFrame vk) (ξ : Subalgebra vk.integer A.K) (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[vk.integer] K')
  (φ : IdealSheaf vk A.K) (r c : ℕ), ξ ∈ A.variety → IsResidueMap ξ ρ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable A.c (closureIdeal ξ) → IsStablePrincipalIdeal A φ → (1 : A.K) ∈ φ ξ →
  φ = A.F.π →
  (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ φ R → ClosureCutOutByCoordinates A.F.π ξ R r c) →
  ∃ F' : EquivariantVarietyWithBoundary vk K' A.j, BoundaryIdealIsPrincipal F' ∧ F'.X = restrictedSpace A.variety ρ ∧ (∀ R ∈ F'.X, F'.π R = restrictIdeal A.variety ρ φ R) ∧
    ∀ l x, x ∈ F'.G.pc l ↔ ∃ f : ξ, (f : A.K) ∈ A.F.G.pc l ∧ ρ f = x
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
