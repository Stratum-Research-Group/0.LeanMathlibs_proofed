import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k]

structure GaussNormProperties : Prop where
  isNonarchimedeanMulSeminorm_toFun_of_hasCenter : ∀ {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K}, w.HasCenter R → IsNonarchimedeanMulSeminorm R w.v
  span_le : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ} {S : Set K} {t : ℝ}, IsNonarchimedeanMulSeminorm R ν → S ⊆ R → 0 ≤ t →
    (∀ s ∈ S, ν s ≤ t) → (∀ f ∈ Desingularization.LogRegularModels.spanIn R S, ν f ≤ t) ∧ ∀ f ∈ Desingularization.LogRegularModels.integralClosureIdeal R S, f ∈ R → ν f ≤ t
  le_gaussNorm : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {F : MvPowerSeries σ K}, IsNonarchimedeanMulSeminorm R ν →
    HasCoeffsIn R F → (∀ d, ν (coeff d F) ≤ gaussNorm ν F) ∧ gaussNorm ν F ≤ 1 ∧ 0 ≤ gaussNorm ν F
  attain : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {F : MvPowerSeries σ K},
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → HasCoeffsIn R F → ∃ d, gaussNorm ν F = ν (coeff d F)
  gs_mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra k K} {ν : K → ℝ} {F G : MvPowerSeries σ K},
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → HasCoeffsIn R F → HasCoeffsIn R G →
    gaussNorm ν (F * G) = gaussNorm ν F * gaussNorm ν G ∧ gaussNorm ν (F + G) ≤ max (gaussNorm ν F) (gaussNorm ν G)
  isSeminorm_gaussNorm_comp : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra k K} {ν : K → ℝ} (τ : SeriesAlgHom k K σ),
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → PreservesCoeffs τ R → IsNonarchimedeanMulSeminorm R fun f => gaussNorm ν (τ f)
  gaussNorm_le_iff_coeffSpan_le : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} (τ : K → MvPowerSeries σ K) {I : Set K} {t : ℝ},
    IsNonarchimedeanMulSeminorm R ν → PreservesCoeffs τ R → I ⊆ R → 0 ≤ t → ((∀ f ∈ I, gaussNorm ν (τ f) ≤ t) ↔ ∀ g ∈ coeffSpan R τ I, ν g ≤ t)
  gaussNorm_compExpansion : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra k K} {ν : K → ℝ} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K), IsNonarchimedeanMulSeminorm R ν → PreservesCoeffs τ₁ R → PreservesCoeffs τ₂ R → ∀ f ∈ R,
    gaussNorm ν (compExpand τ₁ τ₂ f) = gaussNorm (fun g => gaussNorm ν (τ₁ g)) (τ₂ f)
  scales : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {τ : K → MvPowerSeries σ K} {m : K},
    IsNonarchimedeanMulSeminorm R ν → m ∈ R → MapsToUnitMultiple R τ m → gaussNorm ν (τ m) = ν m
  loc_ext : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra k K} {ν ν' : K → ℝ}, ξ ∈ Desingularization.LogRegularModels.spec R → IsNonarchimedeanMulSeminorm ξ ν → IsNonarchimedeanMulSeminorm ξ ν' →
    (∀ f ∈ R, ν f = ν' f) → ∀ f ∈ ξ, ν f = ν' f
  exists_pt : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ}, IsNonarchimedeanMulSeminorm R ν → ∃ η : Desingularization.LogRegularModels.SeminormPoint k K, η.R ∈ Desingularization.LogRegularModels.spec R ∧
    (∀ f ∈ R, η.v f = ν f) ∧ ∃ ξ ∈ Desingularization.LogRegularModels.spec R, η.HasCenter ξ ∧ ∀ f ∈ R, Desingularization.LogRegularModels.IsUnitIn ξ f ↔ ν f = 1
  pt_ext : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {η η' : Desingularization.LogRegularModels.SeminormPoint k K}, η.R ∈ Desingularization.LogRegularModels.spec R → η'.R ∈ Desingularization.LogRegularModels.spec R →
    (∀ f ∈ R, η.v f = η'.v f) → η = η'
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {z ξ : Subalgebra k K} {w η : Desingularization.LogRegularModels.SeminormPoint k K} (τ : K → MvPowerSeries σ K),
    IsNoetherianRing z → PreservesCoeffs τ z → w.HasCenter z → η.HasCenter ξ → ξ ∈ Desingularization.LogRegularModels.spec z → (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w (τ f)) → IsGenericTranslate τ z ξ

structure HasTorusPresentations : Prop where
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), ∃ p, IsTorusPresentation G p
  grp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {p}, IsTorusPresentation G p → p.IsGroupLaw
  scales : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {p}, IsTorusPresentation G p → ∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f →
    MapsToUnitMultiple (⊥ : Subalgebra k K) p.τ f
  keeps : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {p} {A R : Subalgebra k K}, IsTorusPresentation G p → G.IsInvariant A →
    IsLocalizationOf A R → PreservesCoeffs p.τ R
  keeps_sp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {p} {V : Desingularization.LogRegularModels.Model k K}, IsTorusPresentation G p → G.IsCoveredByInvariantCharts V →
    ∀ R ∈ V, PreservesCoeffs p.τ R
  hom_of_keeps : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {p} {A : Subalgebra k K} {I : Set K}, IsTorusPresentation G p →
    G.IsInvariant A → I ⊆ A → Desingularization.LogRegularModels.spanIn A I = I → PreservesCoeffs p.τ I → I = Desingularization.LogRegularModels.spanIn A {f ∈ I | Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f}
  invIdl_iff : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {p} {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}, IsTorusPresentation G p →
    G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsCoherentIdeal V J → (G.IsInvariantIdeal V J ↔ ∀ R ∈ V, PreservesCoeffs p.τ (J R))
  congr : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {p p'}, IsTorusPresentation G p → IsTorusPresentation G p' → p = p'

structure CoeffPreservationProperties : Prop where
  kalg : ∀ {K : Type u} [Field K] [Algebra k K] {p : LocalPresentation k K} {A : Subalgebra k K}, p.IsAlgebraicOn A → PreservesCoeffs p.τ A ∧ p.T ∈ A
  kloc : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {A R : Subalgebra k K}, IsDeformation τ → PreservesCoeffs τ A → IsLocalizationOf A R →
    PreservesCoeffs τ R
  kspan : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {S T : Set K}, PreservesCoeffs τ R →
    (∀ f ∈ S, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R T) (τ f)) → ∀ f ∈ Desingularization.LogRegularModels.spanIn R S, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R T) (τ f)
  kadjoin : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {B : Subalgebra k K} {S : Set K},
    (∀ f ∈ S, HasCoeffsIn B (τ f)) → ∀ f ∈ Algebra.adjoin k S, HasCoeffsIn B (τ f)
  krad : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {I : Set K}, PreservesCoeffs τ R → I ⊆ R →
    (∀ f ∈ I, HasCoeffsIn (Desingularization.LogRegularModels.radical R I) (τ f)) → PreservesCoeffs τ (Desingularization.LogRegularModels.radical R I)
  cic : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {N : Subalgebra k K} {D F : MvPowerSeries σ K}, IsNoetherianRing N →
    IsNormal N → D ≠ 0 → (∀ n : ℕ, HasCoeffsIn N (D * F ^ n)) → HasCoeffsIn N F
  mapsCoeffsInto_normalization : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) {A : Subalgebra k K}, IsDeformation τ → A.FG → SpansFractionField A →
    (∀ f ∈ A, HasCoeffsIn (Desingularization.LogRegularModels.normalization A) (τ f)) → PreservesCoeffs τ (Desingularization.LogRegularModels.normalization A)
  kicl : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {I : Set K}, IsNoetherianRing R →
    IsNormal R → PreservesCoeffs τ R → I ⊆ R → (∀ f ∈ I, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R I) (τ f)) → PreservesCoeffs τ (Desingularization.LogRegularModels.integralClosureIdeal R I)
  preserves_normalizedBlowupChart : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) {A : Subalgebra k K} {S : Set K} {s : K}, IsDeformation τ →
    Desingularization.LogRegularModels.IsAffineChart A → PreservesCoeffs τ A → S.Finite → S ⊆ A → s ∈ S → s ≠ 0 →
    (∀ R ∈ Desingularization.LogRegularModels.spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.spanIn R S)) (τ f)) → PreservesCoeffs τ (normalizedBlowupChart A S s) ∧ MapsToUnitMultiple (normalizedBlowupChart A S s) τ s
  princ : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {g : K}, IsDeformation τ → IsNormal R → g ∈ R → g ≠ 0 →
    HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.spanIn R {g})) (τ g) → MapsToUnitMultiple R τ g
  kmono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {πR : Set K} {m : K}, IsDeformation τ → IsPoint R →
    PreservesCoeffs τ R → πR ⊆ R → (∃ f ∈ πR, f ≠ 0) → (∀ f ∈ πR, HasCoeffsIn (Desingularization.LogRegularModels.radical R πR) (τ f)) → m ∈ R → m ≠ 0 →
    πR ⊆ Desingularization.LogRegularModels.radical R {m} → MapsToUnitMultiple R τ m
  ff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) {z ξ : Subalgebra k K} {I I' : Set K}, IsDeformation τ → IsPoint z →
    PreservesCoeffs τ z → IsGenericTranslate τ z ξ → I ⊆ z → I' ⊆ z → Desingularization.LogRegularModels.spanIn z I = I → Desingularization.LogRegularModels.spanIn z I' = I' → PreservesCoeffs τ I → PreservesCoeffs τ I' →
    Desingularization.LogRegularModels.spanIn ξ I' ⊆ Desingularization.LogRegularModels.spanIn ξ I → I' ⊆ I
  exists_eq_span_singleton_of_isGenericTranslate : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) {z ξ : Subalgebra k K} {I : Set K} {g : K}, IsDeformation τ →
    IsPoint z → PreservesCoeffs τ z → IsGenericTranslate τ z ξ → I ⊆ z → Desingularization.LogRegularModels.spanIn z I = I → PreservesCoeffs τ I → Desingularization.LogRegularModels.spanIn ξ I = Desingularization.LogRegularModels.spanIn ξ {g} →
    ∃ g' ∈ I, I = Desingularization.LogRegularModels.spanIn z {g'}
  exists_isGenericTranslate : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {z : Subalgebra k K}, IsDeformation τ → IsPoint z → PreservesCoeffs τ z →
    ∃ ξ, IsGenericTranslate τ z ξ

def GoodDescendsFromGenericTranslate : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) (z ξ : Subalgebra k K) (π : Desingularization.LogRegularModels.IdealSheaf k K),
  IsDeformation τ → IsPoint z → PreservesCoeffs τ z → IsGenericTranslate τ z ξ → π z ⊆ z → (∃ f ∈ π z, f ≠ 0) → π ξ = Desingularization.LogRegularModels.spanIn ξ (π z) →
  (∀ f ∈ π z, HasCoeffsIn (Desingularization.LogRegularModels.radical z (π z)) (τ f)) →
  (∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ m' ∈ Desingularization.LogRegularModels.monomials π z, Desingularization.LogRegularModels.IsUnitIn ξ (m / m') ∧ (Desingularization.LogRegularModels.IsUnitIn ξ m ↔ Desingularization.LogRegularModels.IsUnitIn z m')) ∧
  (∀ m ∈ Desingularization.LogRegularModels.monomials π z, m ∈ Desingularization.LogRegularModels.monomials π ξ ∧ (Desingularization.LogRegularModels.IsUnitIn ξ m ↔ Desingularization.LogRegularModels.IsUnitIn z m)) ∧
  Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.monomials π ξ ∩ Desingularization.LogRegularModels.nonUnits ξ) ∩ z = Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.monomials π z ∩ Desingularization.LogRegularModels.nonUnits z) ∧
  ∀ c : Desingularization.LogRegularModels.LogCoordinates ξ (π ξ), ∃ c' : Desingularization.LogRegularModels.LogCoordinates z (π z), ∃ h : c'.r = c.r, ∀ a, a ∈ c'.Q ↔ (fun i => a (Fin.cast h.symm i)) ∈ c.Q

def DenominatorsAlongUnitSection : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) (A : Subalgebra k K)
    (B : Subalgebra k (MvPowerSeries σ K)) (t : MvPolynomial σ A →+* B), IsDeformation τ → IsNoetherianRing A → PreservesCoeffs τ A →
  IsStructureMapVia τ A B t → t.Etale → ∀ b ∈ B, ∀ c ∈ B, ∀ x, b ≠ 0 → HasCoeffsIn A x → b * x = c →
  ∃ h ∈ B, constantCoeff h = 1 ∧ h * x ∈ B

def CarrierOfBirationalCharts : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (p : LocalPresentation k K)
    (B₁ B₂ : Subalgebra k (MvPowerSeries (Fin p.N) K)) (s : MvPolynomial (Fin p.N) A →+* B₁)
    (t : MvPolynomial (Fin p.N) A →+* B₂), Desingularization.LogRegularModels.IsAffineChart A → PreservesCoeffs p.τ A → p.T ∈ A →
  IsStructureMapVia (fun f => C f) A B₁ s → IsStructureMapVia p.τ A B₂ t → s.FormallyUnramified → s.FiniteType → t.FormallyUnramified → t.FiniteType →
  (∀ b ∈ B₁, ∃ n ∈ B₂, ∃ d ∈ B₂, d ≠ 0 ∧ d * b = n) → (∀ b ∈ B₂, ∃ n ∈ B₁, ∃ d ∈ B₁, d ≠ 0 ∧ d * b = n) →
  AffineAwayFromUnitSection p.T A B₁ s → AffineAwayFromUnitSection p.T A B₂ t → p.IsAlgebraicOn A

def CarrierBaseChange : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type} (A : Subalgebra k K)
    (A' : Subalgebra k K') (φ : A →ₐ[k] K') (p : LocalPresentation k K) (p' : LocalPresentation k K') (v : ι → K'),
  p.IsAlgebraicOn A → Desingularization.LogRegularModels.IsAffineChart A' → (∀ a, φ a ∈ A') → Induces A φ p p' → (∀ a, p'.τ (v a) = C (v a)) →
  IntermediateField.adjoin k (Set.range φ ∪ Set.range v) = ⊤ → PreservesCoeffs p'.τ A' → p'.IsAlgebraicOn A'

def CarrierOfBall : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} (P A₀ A : Subalgebra k K) (h : P ≤ A₀) (p : LocalPresentation k K)
    (x : Fin p.N → K) (v : ι → K), Desingularization.LogRegularModels.IsAffineChart A → A₀ ≤ A → p.T ∈ A → PreservesCoeffs p.τ A → TranslatesCoords p.τ x p.ε X p.T →
  (∀ b, p.τ (v b) = C (v b)) → IntermediateField.adjoin k ((A₀ : Set K) ∪ Set.range v) = ⊤ →
  (∃ S : Set K, P = Algebra.adjoin k S ∧ ∀ f ∈ S, (∃ i, p.ε i = false ∧ f = x i) ∨
    ∃ a : Fin p.N → ℤ, (∀ i, p.ε i = false → a i = 0) ∧ f = ∏ i, x i ^ a i) → (∀ i, p.ε i = true → x i ≠ 0) →
  (Subalgebra.inclusion h).toRingHom.FormallyUnramified → (Subalgebra.inclusion h).toRingHom.FiniteType → p.IsAlgebraicOn A
end Desingularization.SemistableReduction.BallFamilies
