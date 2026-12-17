import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure GaussNormProperties : Prop where
  isBoundedMulSeminorm_toFun_of_hasCenter : ∀ {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint vk K} {R : Subalgebra vk.integer K}, w.HasCenter R → IsBoundedMulSeminorm R w.v
  span_le : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {ν : K → ℝ} {S : Set K} {t : ℝ}, IsBoundedMulSeminorm R ν → S ⊆ R → 0 ≤ t →
    (∀ s ∈ S, ν s ≤ t) → (∀ f ∈ span R S, ν f ≤ t) ∧ ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S, f ∈ R → ν f ≤ t
  le_gaussNorm : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} {F : MvPowerSeries σ K}, IsBoundedMulSeminorm R ν →
    HasCoeffsIn R F → (∀ d, ν (coeff d F) ≤ gaussNorm ν F) ∧ gaussNorm ν F ≤ 1 ∧ 0 ≤ gaussNorm ν F
  attain : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} {F : MvPowerSeries σ K},
    (IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) → HasCoeffsInFieldOfDefinition vk F → IsBoundedMulSeminorm R ν → HasCoeffsIn R F → ∃ d, gaussNorm ν F = ν (coeff d F)
  gs_mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra vk.integer K} {ν : K → ℝ} {F G : MvPowerSeries σ K},
    (IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) → HasCoeffsInFieldOfDefinition vk F → HasCoeffsInFieldOfDefinition vk G → IsBoundedMulSeminorm R ν → HasCoeffsIn R F → HasCoeffsIn R G →
    gaussNorm ν (F * G) = gaussNorm ν F * gaussNorm ν G ∧ gaussNorm ν (F + G) ≤ max (gaussNorm ν F) (gaussNorm ν G)
  gaussNorm_comp_isBoundedMulSeminorm : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra vk.integer K} {ν : K → ℝ} (τ : PowerSeriesHom vk K σ),
    (IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsBoundedMulSeminorm R ν → MapsCoeffsInto τ R → IsBoundedMulSeminorm R fun f => gaussNorm ν (τ f)
  gaussNorm_le_iff_coeffSpan_le : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} (τ : K → MvPowerSeries σ K) {I : Set K} {t : ℝ},
    IsBoundedMulSeminorm R ν → MapsCoeffsInto τ R → I ⊆ R → 0 ≤ t → ((∀ f ∈ I, gaussNorm ν (τ f) ≤ t) ↔ ∀ g ∈ coeffSpan R τ I, ν g ≤ t)
  gaussNorm_compExpansion : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K), IsBoundedMulSeminorm R ν → MapsCoeffsInto τ₁ R → MapsCoeffsInto τ₂ R → ∀ f ∈ R,
    gaussNorm ν (composeExpansions τ₁ τ₂ f) = gaussNorm (fun g => gaussNorm ν (τ₁ g)) (τ₂ f)
  scales : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} {τ : K → MvPowerSeries σ K} {m : K},
    IsBoundedMulSeminorm R ν → m ∈ R → ScalesByUnit R τ m → gaussNorm ν (τ m) = ν m
  loc_ext : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra vk.integer K} {ν ν' : K → ℝ}, ξ ∈ spec R → IsBoundedMulSeminorm ξ ν → IsBoundedMulSeminorm ξ ν' →
    (∀ f ∈ R, ν f = ν' f) → ∀ f ∈ ξ, ν f = ν' f
  exists_pt : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {ν : K → ℝ}, IsBoundedMulSeminorm R ν →
    ((∀ c : k, algebraMap k K c ∈ R → ν (algebraMap k K c) = ((vk c : NNReal) : ℝ)) ∨
      ∀ c : k, c ≠ 0 → algebraMap k K c ∈ R → ν (algebraMap k K c) = 1) → ∃ η : SeminormPoint vk K, η.R ∈ spec R ∧
    (∀ f ∈ R, η.v f = ν f) ∧ ∃ ξ ∈ spec R, η.HasCenter ξ ∧ ∀ f ∈ R, IsUnitIn ξ f ↔ ν f = 1
  pt_ext : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {η η' : SeminormPoint vk K}, η.R ∈ spec R → η'.R ∈ spec R →
    (∀ f ∈ R, η.v f = η'.v f) → η = η'
  gen : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {z ξ : Subalgebra vk.integer K} {w η : SeminormPoint vk K} (τ : PowerSeriesHom vk K σ),
    IsPoint z → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → MapsCoeffsInto τ z → w.HasCenter z → η.HasCenter ξ → ξ ∈ spec z → (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (τ f)) → IsGenericTranslate τ z ξ

structure TorusPresentationProperties : Prop where
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {j} (G : TorusGrading vk K j), Algebra.EssFiniteType k K → ∃ p, IsTorusPresentation G p
  grp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {p}, IsTorusPresentation G p → p.HasGroupLaw
  scales : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {p}, IsTorusPresentation G p → ∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f →
    ScalesByUnit (⊥ : Subalgebra vk.integer K) p.τ f
  keeps : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {p} {A R : Subalgebra vk.integer K}, IsTorusPresentation G p → G.IsHomogeneousSubalgebra A →
    IsLocalizationOf A R → MapsCoeffsInto p.τ R
  keeps_sp : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {p} {V : ModelSpace vk K}, IsTorusPresentation G p → G.IsCoveredByHomogeneousCharts V →
    ∀ R ∈ V, MapsCoeffsInto p.τ R
  hom_of_keeps : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {p} {A : Subalgebra vk.integer K} {I : Set K}, IsTorusPresentation G p →
    G.IsHomogeneousSubalgebra A → I ⊆ A → span A I = I → MapsCoeffsInto p.τ I → I = span A {f ∈ I | Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f}
  invIdl_iff : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {p} {V : ModelSpace vk K} {J : IdealSheaf vk K}, IsTorusPresentation G p →
    G.IsCoveredByHomogeneousCharts V → IsCoherentIdealSheaf V J → (G.IsHomogeneousIdeal V J ↔ ∀ R ∈ V, MapsCoeffsInto p.τ (J R))
  congr : ∀ {K : Type u} [Field K] [Algebra k K] {j} {G : TorusGrading vk K j} {p p'}, IsTorusPresentation G p → IsTorusPresentation G p' → p = p'

structure CoeffPreservationProperties : Prop where
  kalg : ∀ {K : Type u} [Field K] [Algebra k K] {p : LocalPresentation vk K} {A : Subalgebra vk.integer K}, p.IsAlgebraicOn A → MapsCoeffsInto p.τ A ∧ p.T ∈ A
  kloc : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {A R : Subalgebra vk.integer K}, IsDeformationMap τ → MapsCoeffsInto τ A → IsLocalizationOf A R →
    MapsCoeffsInto τ R
  kspan : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {S T : Set K}, MapsCoeffsInto τ R →
    (∀ f ∈ S, HasCoeffsIn (span R T) (τ f)) → ∀ f ∈ span R S, HasCoeffsIn (span R T) (τ f)
  kadjoin : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {B : Subalgebra vk.integer K} {S : Set K},
    (∀ f ∈ S, HasCoeffsIn B (τ f)) → ∀ f ∈ Algebra.adjoin vk.integer S, HasCoeffsIn B (τ f)
  krad : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {I : Set K}, MapsCoeffsInto τ R → I ⊆ R →
    (∀ f ∈ I, HasCoeffsIn (radical R I) (τ f)) → MapsCoeffsInto τ (radical R I)
  cic : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {N : Subalgebra vk.integer K} {D F : MvPowerSeries σ K},
    (∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A N) →
    IsNormal N → D ≠ 0 → (∀ n : ℕ, HasCoeffsIn N (D * F ^ n)) → HasCoeffsIn N F
  mapsCoeffsInto_normalization : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K}, IsDeformationMap τ → A.FG → IsFractionSubalgebra A →
    (∀ f ∈ A, HasCoeffsIn (GlobalPrincipalization.normalization A) (τ f)) → MapsCoeffsInto τ (GlobalPrincipalization.normalization A)
  kicl : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {I : Set K},
    (IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ →
    IsNormal R → MapsCoeffsInto τ R → I ⊆ R → (∃ S : Set K, S.Finite ∧ span R S = span R I) →
    (∀ f ∈ I, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) (τ f)) → MapsCoeffsInto τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I)
  preserves_normalizedBlowupChart : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K} {S : Set K} {s : K}, IsDeformationMap τ →
    GlobalPrincipalization.IsAffineChart A → MapsCoeffsInto τ A → S.Finite → S ⊆ A → s ∈ S → s ≠ 0 →
    (∀ R ∈ spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (span R S)) (τ f)) → MapsCoeffsInto τ (normalizedBlowupChart A S s) ∧ ScalesByUnit (normalizedBlowupChart A S s) τ s
  princ : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {g : K}, IsDeformationMap τ → IsNormal R → g ∈ R → g ≠ 0 →
    HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (span R {g})) (τ g) → ScalesByUnit R τ g
  kmono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {m m' : K}, IsDeformationMap τ →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsPoint R → MapsCoeffsInto τ R → m ∈ R → m' ∈ R → m * m' ≠ 0 → ScalesByUnit R τ (m * m') → ScalesByUnit R τ m
  ff : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {z ξ : Subalgebra vk.integer K} {I I' : Set K}, IsDeformationMap τ → IsPoint z →
    MapsCoeffsInto τ z → IsGenericTranslate τ z ξ →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ → (∃ S : Set K, S.Finite ∧ I' = span z S) → I ⊆ z → I' ⊆ z → span z I = I → span z I' = I' → MapsCoeffsInto τ I → MapsCoeffsInto τ I' →
    span ξ I' ⊆ span ξ I → I' ⊆ I
  exists_eq_span_singleton_of_isGenericTranslate : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {z ξ : Subalgebra vk.integer K} {I : Set K} {g : K}, IsDeformationMap τ →
    IsPoint z → MapsCoeffsInto τ z → IsGenericTranslate τ z ξ →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ → (∃ S : Set K, S.Finite ∧ I = span z S) → I ⊆ z → span z I = I → MapsCoeffsInto τ I → span ξ I = span ξ {g} →
    ∃ g' ∈ I, I = span z {g'}
  exists_isGenericTranslate : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {z : Subalgebra vk.integer K}, IsDeformationMap τ →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsPoint z → MapsCoeffsInto τ z →
    ∃ ξ, IsGenericTranslate τ z ξ

def GoodnessDescendsFromGenericTranslate : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) (z ξ : Subalgebra vk.integer K) (π : IdealSheaf vk K),
  IsDeformationMap τ →
  MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsPoint z → MapsCoeffsInto τ z → IsGenericTranslate τ z ξ → π z ⊆ z → (∃ f ∈ π z, f ≠ 0) → π ξ = span ξ (π z) →
  (∀ f ∈ π z, HasCoeffsIn (radical z (π z)) (τ f)) →
  algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ nonunitsIn z → IsPrincipalAt π z → MapsCoeffsInto τ (π z) →
  algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ radical ξ (π ξ) →
  (∀ m ∈ monomials π ξ, ∃ m' ∈ monomials π z, IsUnitIn ξ (m / m') ∧ (IsUnitIn ξ m ↔ IsUnitIn z m')) ∧
  (∀ m ∈ monomials π z, m ∈ monomials π ξ ∧ (IsUnitIn ξ m ↔ IsUnitIn z m)) ∧
  span ξ (monomials π ξ ∩ nonunitsIn ξ) ∩ z = span z (monomials π z ∩ nonunitsIn z) ∧
  ∀ c : LogCoordinates ξ (π ξ), ∃ c' : LogCoordinates z (π z), ∃ h : c'.r = c.r,
    (∀ q : k × (Fin c'.r → ℤ), q ∈ c'.monoid ↔ (q.1, fun i => q.2 (Fin.cast h.symm i)) ∈ c.monoid) ∧
    ∀ i, IsUnitIn ξ ((c'.e i : K) / c.e (Fin.cast h i))

def DenominatorsAlongUnitSection : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) (A : Subalgebra vk.integer K)
    (B : Subalgebra vk.integer (MvPowerSeries σ K)) (t : MvPolynomial σ A →+* B), IsDeformationMap τ →
  MapsFieldOfDefinitionToPowerSeries vk ⇑τ → GlobalPrincipalization.IsAffineChart A → MapsCoeffsInto τ A →
  IsStructureMapThrough τ A B t → t.Etale → ∀ b ∈ B, ∀ c ∈ B, ∀ x, b ≠ 0 → HasCoeffsIn A x → HasCoeffsInFieldOfDefinition vk x → b * x = c →
  ∃ h ∈ B, constantCoeff h = 1 ∧ h * x ∈ B

def CarrierOfBirationalCharts : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (A : Subalgebra vk.integer K) (p : LocalPresentation vk K)
    (B₁ B₂ : Subalgebra vk.integer (MvPowerSeries (Fin p.N) K)) (s : MvPolynomial (Fin p.N) A →+* B₁)
    (t : MvPolynomial (Fin p.N) A →+* B₂), GlobalPrincipalization.IsAffineChart A → MapsCoeffsInto p.τ A → p.T ∈ A →
  IsStructureMapThrough (fun f => C f) A B₁ s → IsStructureMapThrough p.τ A B₂ t → s.FormallyUnramified → s.FiniteType → t.FormallyUnramified → t.FiniteType →
  (∀ b ∈ B₁, ∃ n ∈ B₂, ∃ d ∈ B₂, d ≠ 0 ∧ d * b = n) → (∀ b ∈ B₂, ∃ n ∈ B₁, ∃ d ∈ B₁, d ≠ 0 ∧ d * b = n) →
  IsAffineAwayFromSeries p.T A B₁ s → IsAffineAwayFromSeries p.T A B₂ t → p.IsAlgebraicOn A

def CarrierBaseChange : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type} (A : Subalgebra vk.integer K)
    (A' : Subalgebra vk.integer K') (φ : A →ₐ[vk.integer] K') (p : LocalPresentation vk K) (p' : LocalPresentation vk K') (v : ι → K'),
  p.IsAlgebraicOn A → GlobalPrincipalization.IsAffineChart A' → (∀ a, φ a ∈ A') → InducesPresentation A φ p p' → (∀ a, p'.τ (v a) = C (v a)) →
  IntermediateField.adjoin k (Set.range φ ∪ Set.range v) = ⊤ → MapsCoeffsInto p'.τ A' → p'.IsAlgebraicOn A'

def CarrierOfBall : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} (P A₀ A : Subalgebra vk.integer K) (h : P ≤ A₀) (p : LocalPresentation vk K)
    (x : Fin p.N → K) (v : ι → K), GlobalPrincipalization.IsAffineChart A → A₀ ≤ A → p.T ∈ A → MapsCoeffsInto p.τ A → IsTranslationBy p.τ x p.ε X p.T →
  (∀ b, p.τ (v b) = C (v b)) → IntermediateField.adjoin k ((A₀ : Set K) ∪ Set.range v) = ⊤ →
  (∃ S : Set K, P = Algebra.adjoin vk.integer S ∧ ∀ f ∈ S, (∃ i, p.ε i = false ∧ f = x i) ∨
    ∃ (c : k) (a : Fin p.N → ℤ), c ≠ 0 ∧ (∀ i, p.ε i = false → a i = 0) ∧ f = algebraMap k K c * ∏ i, x i ^ a i) → (∀ i, p.ε i = true → x i ≠ 0) →
  (Subalgebra.inclusion h).toRingHom.FormallyUnramified → (Subalgebra.inclusion h).toRingHom.FiniteType → p.IsAlgebraicOn A

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
