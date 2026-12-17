import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.KrullAndValuativeTopologyProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]

structure GaussNormProperties : Prop where
  isNonarchimedeanMulSeminorm_of_hasCenter : ∀ {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {R : Subalgebra k K}, w.HasCenterOn R → IsNonarchimedeanMulSeminorm R w.v
  span_le : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ} {S : Set K} {t : ℝ}, IsNonarchimedeanMulSeminorm R ν → S ⊆ R → 0 ≤ t →
    (∀ s ∈ S, ν s ≤ t) → (∀ f ∈ spanIn R S, ν f ≤ t) ∧ ∀ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R S, f ∈ R → ν f ≤ t
  le_gaussNorm : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {F : MvPowerSeries σ K}, IsNonarchimedeanMulSeminorm R ν →
    HasCoeffsIn R F → (∀ d, ν (coeff d F) ≤ gaussNorm ν F) ∧ gaussNorm ν F ≤ 1 ∧ 0 ≤ gaussNorm ν F
  attain : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {F : MvPowerSeries σ K},
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → HasCoeffsIn R F → ∃ d, gaussNorm ν F = ν (coeff d F)
  gs_mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra k K} {ν : K → ℝ} {F G : MvPowerSeries σ K},
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → HasCoeffsIn R F → HasCoeffsIn R G →
    gaussNorm ν (F * G) = gaussNorm ν F * gaussNorm ν G ∧ gaussNorm ν (F + G) ≤ max (gaussNorm ν F) (gaussNorm ν G)
  isNonarchimedeanMulSeminorm_gaussNorm_comp : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra k K} {ν : K → ℝ} (τ : PowerSeriesHom k K σ),
    IsNoetherianRing R → IsNonarchimedeanMulSeminorm R ν → Preserves τ R → IsNonarchimedeanMulSeminorm R fun f => gaussNorm ν (τ f)
  gaussNorm_le_iff_coeffSpan_le : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} (τ : K → MvPowerSeries σ K) {I : Set K} {t : ℝ},
    IsNonarchimedeanMulSeminorm R ν → Preserves τ R → I ⊆ R → 0 ≤ t → ((∀ f ∈ I, gaussNorm ν (τ f) ≤ t) ↔ ∀ g ∈ coeffSpan R τ I, ν g ≤ t)
  gaussNorm_compExpansion : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra k K} {ν : K → ℝ} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K), IsNonarchimedeanMulSeminorm R ν → Preserves τ₁ R → Preserves τ₂ R → ∀ f ∈ R,
    gaussNorm ν (compExpansion τ₁ τ₂ f) = gaussNorm (fun g => gaussNorm ν (τ₁ g)) (τ₂ f)
  scales : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {τ : K → MvPowerSeries σ K} {m : K},
    IsNonarchimedeanMulSeminorm R ν → m ∈ R → IsUnitMultiple R τ m → gaussNorm ν (τ m) = ν m
  loc_ext : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra k K} {ν ν' : K → ℝ}, ξ ∈ spec R → IsNonarchimedeanMulSeminorm ξ ν → IsNonarchimedeanMulSeminorm ξ ν' →
    (∀ f ∈ R, ν f = ν' f) → ∀ f ∈ ξ, ν f = ν' f
  exists_pt : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ}, IsNonarchimedeanMulSeminorm R ν → ∃ η : SeminormPoint k K, η.R ∈ spec R ∧
    (∀ f ∈ R, η.v f = ν f) ∧ ∃ ξ ∈ spec R, η.HasCenterOn ξ ∧ ∀ f ∈ R, IsUnitIn ξ f ↔ ν f = 1
  pt_ext : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {η η' : SeminormPoint k K}, η.R ∈ spec R → η'.R ∈ spec R →
    (∀ f ∈ R, η.v f = η'.v f) → η = η'
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {z ξ : Subalgebra k K} {w η : SeminormPoint k K} (τ : K → MvPowerSeries σ K),
    IsNoetherianRing z → Preserves τ z → w.HasCenterOn z → η.HasCenterOn ξ → ξ ∈ spec z → (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (τ f)) → IsGenericTranslate τ z ξ

structure TorusPresentationProperties : Prop where
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {j} (G : TorusGrading k K j), ∃ p, IsTorusPresentation G p
  grp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {p}, IsTorusPresentation G p → p.IsGroupLaw
  scales : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {p}, IsTorusPresentation G p → ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f →
    IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) p.τ f
  keeps : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {p} {A R : Subalgebra k K}, IsTorusPresentation G p → G.IsGradedSubalgebra A →
    IsLocalizationOf A R → Preserves p.τ R
  keeps_sp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {p} {V : BirationalSpace k K}, IsTorusPresentation G p → G.IsCoveredByGradedCharts V →
    ∀ R ∈ V, Preserves p.τ R
  hom_of_keeps : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {p} {A : Subalgebra k K} {I : Set K}, IsTorusPresentation G p →
    G.IsGradedSubalgebra A → I ⊆ A → spanIn A I = I → Preserves p.τ I → I = spanIn A {f ∈ I | Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f}
  invIdl_iff : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {p} {V : BirationalSpace k K} {J : IdealSheaf k K}, IsTorusPresentation G p →
    G.IsCoveredByGradedCharts V → IsCoherentIdeal V J → (G.IsHomogeneousIdeal V J ↔ ∀ R ∈ V, Preserves p.τ (J R))
  congr : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading k K j} {p p'}, IsTorusPresentation G p → IsTorusPresentation G p' → p = p'

structure PreservationProperties : Prop where
  kalg : ∀ {K : Type u} [Field K] [Algebra k K] {p : LocalPresentation k K} {A : Subalgebra k K}, p.IsAdaptedToChart A → Preserves p.τ A ∧ p.T ∈ A
  kloc : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {A R : Subalgebra k K}, IsConstantCoeffSection τ → Preserves τ A → IsLocalizationOf A R →
    Preserves τ R
  kspan : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {S T : Set K}, Preserves τ R →
    (∀ f ∈ S, HasCoeffsIn (spanIn R T) (τ f)) → ∀ f ∈ spanIn R S, HasCoeffsIn (spanIn R T) (τ f)
  kadjoin : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {B : Subalgebra k K} {S : Set K},
    (∀ c : k, HasCoeffsIn B (τ (algebraMap k K c))) → (∀ f ∈ S, HasCoeffsIn B (τ f)) → ∀ f ∈ Algebra.adjoin k S, HasCoeffsIn B (τ f)
  krad : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {I : Set K}, Preserves τ R → I ⊆ R →
    (∀ f ∈ I, HasCoeffsIn (radicalIn R I) (τ f)) → Preserves τ (radicalIn R I)
  cic : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {N : Subalgebra k K} {D F : MvPowerSeries σ K}, IsNoetherianRing N →
    IsNormal N → D ≠ 0 → (∀ n : ℕ, HasCoeffsIn N (D * F ^ n)) → HasCoeffsIn N F
  mapsCoeffsInto_normalization : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) {A : Subalgebra k K}, IsConstantCoeffSection τ → A.FG → IsFractionSubalgebra A →
    (∀ f ∈ A, HasCoeffsIn (GlobalPresentations.normalization A) (τ f)) → Preserves τ (GlobalPresentations.normalization A)
  kicl : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {I : Set K}, IsNoetherianRing R →
    IsNormal R → Preserves τ R → I ⊆ R → (∀ f ∈ I, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) (τ f)) → Preserves τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I)
  preserves_normalizedBlowupChart : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) {A : Subalgebra k K} {S : Set K} {s : K}, IsConstantCoeffSection τ →
    GlobalPresentations.IsAffineChart A → Preserves τ A → S.Finite → S ⊆ A → s ∈ S → s ≠ 0 →
    (∀ R ∈ spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R S)) (τ f)) → Preserves τ (normalizedBlowupChart A S s) ∧ IsUnitMultiple (normalizedBlowupChart A S s) τ s
  princ : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {g : K}, IsConstantCoeffSection τ → IsNormal R → g ∈ R → g ≠ 0 →
    HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R {g})) (τ g) → IsUnitMultiple R τ g
  kmono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {πR : Set K} {m : K}, IsConstantCoeffSection τ → IsPoint R →
    Preserves τ R → πR ⊆ R → (∃ f ∈ πR, f ≠ 0) → (∀ f ∈ πR, HasCoeffsIn (radicalIn R πR) (τ f)) → m ∈ R → m ≠ 0 →
    πR ⊆ radicalIn R {m} → IsUnitMultiple R τ m
  ff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) {z ξ : Subalgebra k K} {I I' : Set K}, IsConstantCoeffSection τ → IsPoint z →
    Preserves τ z → IsGenericTranslate τ z ξ → I ⊆ z → I' ⊆ z → spanIn z I = I → spanIn z I' = I' → Preserves τ I → Preserves τ I' →
    spanIn ξ I' ⊆ spanIn ξ I → I' ⊆ I
  exists_eq_span_singleton_of_isGenericTranslate : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) {z ξ : Subalgebra k K} {I : Set K} {g : K}, IsConstantCoeffSection τ →
    IsPoint z → Preserves τ z → IsGenericTranslate τ z ξ → I ⊆ z → spanIn z I = I → Preserves τ I → spanIn ξ I = spanIn ξ {g} →
    ∃ g' ∈ I, I = spanIn z {g'}
  exists_isGenericTranslate : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {z : Subalgebra k K}, IsConstantCoeffSection τ → IsPoint z → Preserves τ z →
    ∃ ξ, IsGenericTranslate τ z ξ

def GoodnessDescendsFromGenericTranslate : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) (z ξ : Subalgebra k K) (π : IdealSheaf k K),
  IsConstantCoeffSection τ → IsPoint z → Preserves τ z → IsGenericTranslate τ z ξ → π z ⊆ z → (∃ f ∈ π z, f ≠ 0) → π ξ = spanIn ξ (π z) →
  (∀ f ∈ π z, HasCoeffsIn (radicalIn z (π z)) (τ f)) →
  (∀ m ∈ monomials π ξ, ∃ m' ∈ monomials π z, IsUnitIn ξ (m / m') ∧ (IsUnitIn ξ m ↔ IsUnitIn z m')) ∧
  (∀ m ∈ monomials π z, m ∈ monomials π ξ ∧ (IsUnitIn ξ m ↔ IsUnitIn z m)) ∧
  spanIn ξ (monomials π ξ ∩ nonUnitsIn ξ) ∩ z = spanIn z (monomials π z ∩ nonUnitsIn z) ∧
  ∀ c : LogCoordinates ξ (π ξ), ∃ c' : LogCoordinates z (π z), ∃ h : c'.r = c.r, ∀ a, a ∈ c'.Q ↔ (fun i => a (Fin.cast h.symm i)) ∈ c.Q

def CarrierOfTwoCharts : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (p : LocalPresentation k K)
    (B₁ B₂ : Subalgebra k (MvPowerSeries (Fin p.N) K)) (s : MvPolynomial (Fin p.N) A →+* B₁)
    (t : MvPolynomial (Fin p.N) A →+* B₂), GlobalPresentations.IsAffineChart A → Preserves p.τ A → p.T ∈ A →
  IsStructureMapThrough (fun f => C f) A B₁ s → IsStructureMapThrough p.τ A B₂ t → s.FormallyUnramified → s.FiniteType → t.FormallyUnramified → t.FiniteType →
  (∀ b ∈ B₁, ∃ n ∈ B₂, ∃ d ∈ B₂, d ≠ 0 ∧ d * b = n) → (∀ b ∈ B₂, ∃ n ∈ B₁, ∃ d ∈ B₁, d ≠ 0 ∧ d * b = n) →
  IsLocallyFractionOffUnitSeries p.T A B₁ s → IsLocallyFractionOffUnitSeries p.T A B₂ t → p.IsAdaptedToChart A

def CarrierBaseChange : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type} (A : Subalgebra k K)
    (A' : Subalgebra k K') (φ : A →ₐ[k] K') (p : LocalPresentation k K) (p' : LocalPresentation k K') (v : ι → K'),
  p.IsAdaptedToChart A → GlobalPresentations.IsAffineChart A' → (∀ a, φ a ∈ A') → InducesPresentation A φ p p' → (∀ a, p'.τ (v a) = C (v a)) →
  IntermediateField.adjoin k (Set.range φ ∪ Set.range v) = ⊤ → Preserves p'.τ A' → p'.IsAdaptedToChart A'

def BallCarrier : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} (A₀ A : Subalgebra k K) (p : LocalPresentation k K)
    (x : Fin p.N → K) (v : ι → K), GlobalPresentations.IsAffineChart A → A₀ ≤ A → p.T ∈ A → Preserves p.τ A → Translates p.τ x p.ε X p.T →
  (∀ b, p.τ (v b) = C (v b)) → IntermediateField.adjoin k ((A₀ : Set K) ∪ Set.range v) = ⊤ →
  (∃ S : Set K, IsPGenerating A₀ S ∧ ∀ f ∈ S, (∃ i, p.ε i = false ∧ f = x i) ∨
    ∃ a : Fin p.N → ℤ, (∀ i, p.ε i = false → a i = 0) ∧ f = ∏ i, x i ^ a i) → (∀ i, p.ε i = true → x i ≠ 0) → p.IsAdaptedToChart A
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
