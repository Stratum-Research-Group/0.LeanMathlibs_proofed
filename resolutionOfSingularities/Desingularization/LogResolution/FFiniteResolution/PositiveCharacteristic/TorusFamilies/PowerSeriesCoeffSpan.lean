import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.BallPresentationsAndTorsors
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}
abbrev PowerSeriesHom (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : Type) := K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K
def IsConstantCoeffSection (τ : K → MvPowerSeries σ K) : Prop := ∀ f, constantCoeff (τ f) = f
def Preserves (τ : K → MvPowerSeries σ K) (S : Set K) : Prop := ∀ f ∈ S, HasCoeffsIn S (τ f)
def coeffSet (τ : K → MvPowerSeries σ K) (I : Set K) : Set K := {g | ∃ f ∈ I, ∃ d, g = coeff d (τ f)}
def coeffSpan (R : Subalgebra k K) (τ : K → MvPowerSeries σ K) (I : Set K) : Set K := spanIn R (coeffSet τ I)
def HasZeroConstantCoeffIn (S : Set K) (c : σ → MvPowerSeries σ' K) : Prop := ∀ i, HasCoeffsIn S (c i) ∧ constantCoeff (c i) = 0
def IsUnitMultiple (S : Set K) (τ : K → MvPowerSeries σ K) (m : K) : Prop :=
  ∃ u, HasCoeffsIn S u ∧ constantCoeff u = 1 ∧ τ m = C m * u
def SeriesCommute (R : Subalgebra k K) (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) : Prop :=
  ∃ g : σ' → MvPowerSeries (σ ⊕ σ') K,
    (∀ i, HasCoeffsIn R (g i) ∧ ∀ d : (σ ⊕ σ') →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i))) ∧
    (∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) ∧
    ∀ f, (fun d => compExpansion τ₂ τ₁ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (compExpansion τ₁ τ₂ f)
def GeneratesOverPthPowers (k : Type u) [Field k] [Algebra k K] {ι : Type} (x : ι → K) : Prop :=
  IsPGenerating (⊤ : Subalgebra k K) (Set.range x)
def Translates (q : K → MvPowerSeries σ K) (x : σ → K) (ε : σ → Bool) (g : σ → MvPowerSeries σ K) (T : K) : Prop :=
  ∀ i, q (x i) = if ε i then C (x i) * (1 + C T * g i) else C (x i) + C T * g i
structure IsNonarchimedeanMulSeminorm (R : Subalgebra k K) (ν : K → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ν x
  zero : ν 0 = 0
  one : ν 1 = 1
  mul : ∀ x ∈ R, ∀ y ∈ R, ν (x * y) = ν x * ν y
  add : ∀ x ∈ R, ∀ y ∈ R, ν (x + y) ≤ max (ν x) (ν y)
  le_one : ∀ x ∈ R, ν x ≤ 1
noncomputable def gaussNorm (ν : K → ℝ) (F : MvPowerSeries σ K) : ℝ := ⨆ d, ν (coeff d F)
def IsGenericTranslate (τ : K → MvPowerSeries σ K) (z ξ : Subalgebra k K) : Prop :=
  ξ ∈ spec z ∧ ∀ f ∈ z, IsUnitIn ξ f ↔ ∃ d, IsUnitIn z (coeff d (τ f))
noncomputable def coeffLinearExtension (τ : K → MvPowerSeries σ K) (F : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun d => by classical exact ∑ e ∈ Finset.HasAntidiagonal.antidiagonal d, coeff e.1 (τ (coeff e.2 F))
def IsStructureMapThrough (τ : K → MvPowerSeries σ K) (A : Subalgebra k K) (B : Subalgebra k (MvPowerSeries σ K))
    (t : MvPolynomial σ A →+* B) : Prop :=
  (∀ b ∈ B, HasCoeffsIn A b) ∧ (∀ i, (t (MvPolynomial.X i) : MvPowerSeries σ K) = X i) ∧
  ∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries σ K) = τ a
def IsLocallyFractionOffUnitSeries (T : K) (A : Subalgebra k K) (B : Subalgebra k (MvPowerSeries σ K)) (t : MvPolynomial σ A →+* B) : Prop :=
  ∃ h : B, constantCoeff (h : MvPowerSeries σ K) = 1 ∧ ∀ q : Ideal B, q.IsPrime → h ∉ q →
    (∀ b : B, (b : MvPowerSeries σ K) = C T → b ∈ q) → ∀ b : B, ∃ n d, t d ∉ q ∧ t d * b - t n ∈ q
end
variable (k : Type u) [Field k]

structure PowerSeriesMapProperties : Prop where
  exists_powerSeriesHom_compose : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} (τ₁ : PowerSeriesHom k K σ) (τ₂ : PowerSeriesHom k K σ'),
    ∃ τ : PowerSeriesHom k K (σ ⊕ σ'), ∀ f, τ f = compExpansion τ₁ τ₂ f
  dbl_move : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K},
    IsConstantCoeffSection τ₁ → IsConstantCoeffSection τ₂ → IsConstantCoeffSection (compExpansion τ₁ τ₂)
  dbl_keeps : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K} {S : Set K},
    Preserves τ₁ S → Preserves τ₂ S → Preserves (compExpansion τ₁ τ₂) S
  word_hom : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)),
    ∃ τ : PowerSeriesHom k K (wordExpansion l).σ, (∀ f, τ f = (wordExpansion l).τ f) ∧ IsConstantCoeffSection τ
  word_keeps : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)) {S : Set K}, (0 : K) ∈ S → (∀ p ∈ l, Preserves p.τ S) →
    Preserves (wordExpansion l).τ S
  word_scales : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)) {R : Subalgebra k K} {m : K}, (∀ p ∈ l, Preserves p.τ R) →
    (∀ p ∈ l, IsUnitMultiple R p.τ m) → IsUnitMultiple R (wordExpansion l).τ m
  coefIn_mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {S : Set K} {F G : MvPowerSeries σ K},
    HasCoeffsIn R F → HasCoeffsIn (spanIn R S) G → HasCoeffsIn (spanIn R S) (F * G)
  coefIn_inv : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {F : MvPowerSeries σ K},
    HasCoeffsIn R F → IsUnitIn R (constantCoeff F) → HasCoeffsIn R F⁻¹ ∧ F * F⁻¹ = 1
  coefIn_subst : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} {S : Set K}
    {c : σ → MvPowerSeries σ' K} {F : MvPowerSeries σ K}, HasZeroConstantCoeffIn R c → HasCoeffsIn (spanIn R S) F →
    HasCoeffsIn (spanIn R S) (subst c F)
  subst_lin : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] {c : σ → MvPowerSeries σ' K} (F : MvPowerSeries σ K) (j : σ'),
    (∀ i, constantCoeff (c i) = 0) → constantCoeff (subst c F) = constantCoeff F ∧
    coeff (Finsupp.single j 1) (subst c F) = ∑ i, coeff (Finsupp.single i 1) F * coeff (Finsupp.single j 1) (c i)
  subset_coeffSpan : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I : Set K}, IsConstantCoeffSection τ →
    I ⊆ coeffSpan R τ I
  coeffSpan_mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I J : Set K}, I ⊆ J →
    coeffSpan R τ I ⊆ coeffSpan R τ J
  coeffSpan_spanIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R R' : Subalgebra k K} (τ : PowerSeriesHom k K σ) {S : Set K}, Preserves τ R' → R ≤ R' →
    coeffSpan R' τ (spanIn R' S) = coeffSpan R' τ S ∧ spanIn R' (coeffSpan R τ S) = coeffSpan R' τ S
  DD_dbl : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ) (τ₂ : K → MvPowerSeries σ' K)
    {I : Set K}, Preserves τ₁ R → coeffSpan R (compExpansion τ₁ τ₂) I = coeffSpan R τ₁ (coeffSpan R τ₂ I)
  coeffSpan_subst_subset : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} {τ : K → MvPowerSeries σ K}
    {τ' : K → MvPowerSeries σ' K} {c : σ → MvPowerSeries σ' K} {I : Set K}, HasZeroConstantCoeffIn R c →
    (∀ f, τ' f = subst c (τ f)) → coeffSpan R τ' I ⊆ coeffSpan R τ I
  coeffSpan_coeffSpan_comm : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] [Finite σ'] {R : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ)
    (τ₂ : PowerSeriesHom k K σ') {I : Set K}, Preserves τ₁ R → Preserves τ₂ R → SeriesCommute R τ₁ τ₂ →
    coeffSpan R τ₂ (coeffSpan R τ₁ I) ⊆ coeffSpan R τ₁ (coeffSpan R τ₂ I)
  coeffSpan_coeffSpan_subset_of_isGroupLaw : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (p : LocalPresentation k K) {I : Set K}, Preserves p.τ R → p.T ∈ R → p.IsGroupLaw →
    coeffSpan R p.τ (coeffSpan R p.τ I) ⊆ coeffSpan R p.τ I
  coeffSpan_expansionOfList : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l : List (LocalPresentation k K)) {I : Set K},
    (∀ p ∈ l, Preserves p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw) → ∀ {b : ℕ}, IsAdmissibleWord R b l → ∀ p ∈ l,
    coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ I) ⊆ coeffSpan R (wordExpansion l).τ I ∧ coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ I) ⊆ coeffSpan R (wordExpansion l).τ I
  coeffSpan_expansionOfList_congr : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l l' : List (LocalPresentation k K)),
    List.Forall₂ (fun p p' : LocalPresentation k K => Preserves p.τ R ∧ Preserves p'.τ R ∧ ∀ I, coeffSpan R p'.τ I ⊆ coeffSpan R p.τ I) l l' →
    ∀ I, coeffSpan R (wordExpansion l').τ I ⊆ coeffSpan R (wordExpansion l).τ I

structure PowerSeriesHomExtensionLaws : Prop where
  uniq : ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {σ ι : Type} (x : ι → K) (φ ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ L),
    GeneratesOverPthPowers k x → (∀ f, constantCoeff (φ f) = constantCoeff (ψ f)) → (∀ i, φ (x i) = ψ (x i)) → φ = ψ
  ext : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type} (i : K →ₐ[k] K') (v : ι → K')
    (ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K'), AlgebraicIndependent i.fieldRange v →
    IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ → (∀ f, constantCoeff (ψ f) = i f) →
    (∀ a, constantCoeff (w a) = v a) → ∃ τ : PowerSeriesHom k K' σ, IsConstantCoeffSection τ ∧ (∀ f, τ (i f) = ψ f) ∧ ∀ a, τ (v a) = w a
  hom_ext : ∀ {K L : Type u} [Field K] [Algebra k K] [CommRing L] [IsDomain L] [Algebra k L] (S : Set K) (φ ψ : K →ₐ[k] L),
    IntermediateField.adjoin k S = ⊤ → (∀ f ∈ S, φ f = ψ f) → φ = ψ
  inv : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Finite σ'] {R : Subalgebra k K}
    (c : σ → MvPowerSeries σ' K) (a : σ → σ'), HasZeroConstantCoeffIn R c →
    IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i))) →
    ∃ c' : σ' → MvPowerSeries σ K, HasZeroConstantCoeffIn R c' ∧ ∀ F : MvPowerSeries σ K, subst c' (subst c F) = F
  indep : ∀ {L : Type u} [Field L] {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Finite σ']
    (F : σ → MvPowerSeries σ' L) (a : σ → σ'),
    Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F i)) ≠ 0 → AlgebraicIndependent L F
  til : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ), IsConstantCoeffSection τ →
    ∃ θ : MvPowerSeries σ K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries σ K, (∀ F, θ F = coeffLinearExtension τ F) ∧ (∀ i, θ (X i) = X i) ∧
      (∀ f, θ (C f) = τ f) ∧ (∀ F, constantCoeff (θ F) = constantCoeff F) ∧
      ∀ S : AddSubgroup K, Preserves τ S → ∀ F, HasCoeffsIn S (θ F) ↔ HasCoeffsIn S F
  fac : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' ι : Type} [Finite σ] (q : PowerSeriesHom k K σ) (τ : PowerSeriesHom k K σ') (x : σ → K) (ε : σ → Bool)
    (v : ι → K) (T : K) (g : σ → MvPowerSeries σ' K), IsConstantCoeffSection q → IsConstantCoeffSection τ → GeneratesOverPthPowers k (Sum.elim x v) →
    Translates q x ε X T → (∀ b, q (v b) = C (v b) ∧ τ (v b) = C (v b)) → (∀ i, constantCoeff (g i) = 0) →
    (∀ i, τ (x i) = if ε i then C (x i) * (1 + C T * g i) else C (x i) + C T * g i) → ∀ f, τ f = subst g (q f)
  grp : ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} (p : LocalPresentation k K) (x : Fin p.N → K) (v : ι → K),
    GeneratesOverPthPowers k (Sum.elim x v) → Translates p.τ x p.ε X p.T → (∀ b, p.τ (v b) = C (v b)) → p.IsGroupLaw
  hom_extF : ∀ {K L : Type u} [Field K] [Algebra k K] [CommRing L] [IsDomain L] [Algebra (⊥ : Subfield k) L] (S : Set K)
    (φ ψ : K →ₐ[(⊥ : Subfield k)] L), IntermediateField.adjoin k S = ⊤ →
    (∀ c : k, φ (algebraMap k K c) = ψ (algebraMap k K c)) → (∀ f ∈ S, φ f = ψ f) → φ = ψ

def CommutesWithBall : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' ι : Type} [Finite σ] [Finite σ'] (R₀ R : Subalgebra k K)
    (τ : PowerSeriesHom k K σ) (q : PowerSeriesHom k K σ') (x : σ' → K) (ε : σ' → Bool) (v : ι → K) (T : K),
  IsConstantCoeffSection τ → IsConstantCoeffSection q → R₀ ≤ R → GeneratesOverPthPowers k (Sum.elim x v) → Translates q x ε X T → (∀ b, q (v b) = C (v b)) → T ∈ R → T ≠ 0 →
  (∀ f ∈ R₀, ∀ d, d ≠ 0 → ∃ g ∈ R, coeff d (q f) = T * g) →
  (∀ i, if ε i then IsUnitMultiple R₀ τ (x i) else HasCoeffsIn R₀ (τ (x i))) →
  (∀ b, IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) τ (v b)) → IsUnitMultiple R τ T → SeriesCommute R τ q
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
