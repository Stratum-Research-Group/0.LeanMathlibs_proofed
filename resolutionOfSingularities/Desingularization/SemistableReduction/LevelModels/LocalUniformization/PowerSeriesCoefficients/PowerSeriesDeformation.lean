import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.TorificationAndBallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}
abbrev PowerSeriesHom {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K] (σ : Type) := K →ₐ[k] MvPowerSeries σ K
def IsDeformationMap (τ : K → MvPowerSeries σ K) : Prop := ∀ f, constantCoeff (τ f) = f
def MapsCoeffsInto (τ : K → MvPowerSeries σ K) (S : Set K) : Prop := ∀ f ∈ S, HasCoeffsIn S (τ f)
def coeffSet (τ : K → MvPowerSeries σ K) (I : Set K) : Set K := {g | ∃ f ∈ I, ∃ d, g = coeff d (τ f)}
def coeffSpan (R : Subalgebra vk.integer K) (τ : K → MvPowerSeries σ K) (I : Set K) : Set K := span R (coeffSet τ I)
def HasCoeffsInWithoutConstant (S : Set K) (c : σ → MvPowerSeries σ' K) : Prop := ∀ i, HasCoeffsIn S (c i) ∧ constantCoeff (c i) = 0
def ScalesByUnit (S : Set K) (τ : K → MvPowerSeries σ K) (m : K) : Prop :=
  ∃ u, HasCoeffsIn S u ∧ constantCoeff u = 1 ∧ τ m = C m * u
def CommutesUpToSubstitution (R : Subalgebra vk.integer K) (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) : Prop :=
  ∃ g : σ' → MvPowerSeries (σ ⊕ σ') K,
    (∀ i, HasCoeffsIn R (g i) ∧ ∀ d : (σ ⊕ σ') →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i))) ∧
    (∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) ∧
    ∀ f, (fun d => composeExpansions τ₂ τ₁ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (composeExpansions τ₁ τ₂ f)
def CommutesUpToSubstitutionOver (K₀ : Subfield K) (R : Subalgebra vk.integer K) (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) : Prop :=
  ∃ g : σ' → MvPowerSeries (σ ⊕ σ') K,
    (∀ i, (∀ d, coeff d (g i) ∈ K₀) ∧ HasCoeffsIn R (g i) ∧ ∀ d : (σ ⊕ σ') →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i))) ∧
    (∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) ∧
    ∀ f, (fun d => composeExpansions τ₂ τ₁ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (composeExpansions τ₁ τ₂ f)
def IsSeparablyGenerated {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] {ι : Type} (x : ι → K) : Prop :=
  ∀ f : K, IsSeparable (IntermediateField.adjoin k (Set.range x)) f
def IsTranslationBy (q : K → MvPowerSeries σ K) (x : σ → K) (ε : σ → Bool) (g : σ → MvPowerSeries σ K) (T : K) : Prop :=
  ∀ i, q (x i) = if ε i then C (x i) * (1 + C T * g i) else C (x i) + C T * g i
structure IsBoundedMulSeminorm (R : Subalgebra vk.integer K) (ν : K → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ν x
  zero : ν 0 = 0
  one : ν 1 = 1
  mul : ∀ x ∈ R, ∀ y ∈ R, ν (x * y) = ν x * ν y
  add : ∀ x ∈ R, ∀ y ∈ R, ν (x + y) ≤ max (ν x) (ν y)
  le_one : ∀ x ∈ R, ν x ≤ 1
noncomputable def gaussNorm (ν : K → ℝ) (F : MvPowerSeries σ K) : ℝ := ⨆ d, ν (coeff d F)
def IsGenericTranslate (τ : K → MvPowerSeries σ K) (z ξ : Subalgebra vk.integer K) : Prop :=
  ξ ∈ spec z ∧ ∀ f ∈ z, IsUnitIn ξ f ↔ ∃ d, IsUnitIn z (coeff d (τ f))
noncomputable def linearExtension (τ : K → MvPowerSeries σ K) (F : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun d => by classical exact ∑ e ∈ Finset.HasAntidiagonal.antidiagonal d, coeff e.1 (τ (coeff e.2 F))
def IsStructureMapThrough (τ : K → MvPowerSeries σ K) (A : Subalgebra vk.integer K) (B : Subalgebra vk.integer (MvPowerSeries σ K))
    (t : MvPolynomial σ A →+* B) : Prop :=
  (∀ b ∈ B, HasCoeffsIn A b) ∧ (∀ i, (t (MvPolynomial.X i) : MvPowerSeries σ K) = X i) ∧
  ∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries σ K) = τ a
def IsAffineAwayFromSeries (T : K) (A : Subalgebra vk.integer K) (B : Subalgebra vk.integer (MvPowerSeries σ K)) (t : MvPolynomial σ A →+* B) : Prop :=
  ∃ h : B, constantCoeff (h : MvPowerSeries σ K) = 1 ∧ ∀ q : Ideal B, q.IsPrime → h ∉ q →
    (∀ b : B, (b : MvPowerSeries σ K) = C T → b ∈ q) → ∀ b : B, ∃ n d, t d ∉ q ∧ t d * b - t n ∈ q
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure CoeffSpanProperties : Prop where
  exists_powerSeriesHom_compose : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} (τ₁ : PowerSeriesHom vk K σ) (τ₂ : PowerSeriesHom vk K σ'),
    ∃ τ : PowerSeriesHom vk K (σ ⊕ σ'), ∀ f, τ f = composeExpansions τ₁ τ₂ f
  dbl_move : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K},
    IsDeformationMap τ₁ → IsDeformationMap τ₂ → IsDeformationMap (composeExpansions τ₁ τ₂)
  dbl_keeps : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {τ₁ : K → MvPowerSeries σ K} {τ₂ : K → MvPowerSeries σ' K} {S : Set K},
    MapsCoeffsInto τ₁ S → MapsCoeffsInto τ₂ S → MapsCoeffsInto (composeExpansions τ₁ τ₂) S
  word_hom : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation vk K)),
    ∃ τ : PowerSeriesHom vk K (expansionOfList l).σ, (∀ f, τ f = (expansionOfList l).τ f) ∧ IsDeformationMap τ
  word_keeps : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation vk K)) {S : Set K}, (0 : K) ∈ S → (∀ p ∈ l, MapsCoeffsInto p.τ S) →
    MapsCoeffsInto (expansionOfList l).τ S
  word_scales : ∀ {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation vk K)) {R : Subalgebra vk.integer K} {m : K}, (∀ p ∈ l, MapsCoeffsInto p.τ R) →
    (∀ p ∈ l, ScalesByUnit R p.τ m) → ScalesByUnit R (expansionOfList l).τ m
  coefIn_mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {S : Set K} {F G : MvPowerSeries σ K},
    HasCoeffsIn R F → HasCoeffsIn (span R S) G → HasCoeffsIn (span R S) (F * G)
  coefIn_inv : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {F : MvPowerSeries σ K},
    HasCoeffsIn R F → IsUnitIn R (constantCoeff F) → HasCoeffsIn R F⁻¹ ∧ F * F⁻¹ = 1
  coefIn_subst : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra vk.integer K} {S : Set K}
    {c : σ → MvPowerSeries σ' K} {F : MvPowerSeries σ K}, HasCoeffsInWithoutConstant R c → HasCoeffsIn (span R S) F →
    HasCoeffsIn (span R S) (subst c F)
  subst_lin : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] {c : σ → MvPowerSeries σ' K} (F : MvPowerSeries σ K) (j : σ'),
    (∀ i, constantCoeff (c i) = 0) → constantCoeff (subst c F) = constantCoeff F ∧
    coeff (Finsupp.single j 1) (subst c F) = ∑ i, coeff (Finsupp.single i 1) F * coeff (Finsupp.single j 1) (c i)
  subset_coeffSpan : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {I : Set K}, IsDeformationMap τ →
    I ⊆ coeffSpan R τ I
  coeffSpan_mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {I J : Set K}, I ⊆ J →
    coeffSpan R τ I ⊆ coeffSpan R τ J
  coeffSpan_spanIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R R' : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) {S : Set K}, MapsCoeffsInto τ R' → R ≤ R' →
    coeffSpan R' τ (span R' S) = coeffSpan R' τ S ∧ span R' (coeffSpan R τ S) = coeffSpan R' τ S
  DD_dbl : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra vk.integer K} (τ₁ : PowerSeriesHom vk K σ) (τ₂ : K → MvPowerSeries σ' K)
    {I : Set K}, MapsCoeffsInto τ₁ R → coeffSpan R (composeExpansions τ₁ τ₂) I = coeffSpan R τ₁ (coeffSpan R τ₂ I)
  coeffSpan_subst_subset : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K}
    {τ' : K → MvPowerSeries σ' K} {c : σ → MvPowerSeries σ' K} {I : Set K}, HasCoeffsInWithoutConstant R c →
    (∀ f, τ' f = subst c (τ f)) → coeffSpan R τ' I ⊆ coeffSpan R τ I
  coeffSpan_coeffSpan_comm : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] [Finite σ'] {R : Subalgebra vk.integer K} (τ₁ : PowerSeriesHom vk K σ)
    (τ₂ : PowerSeriesHom vk K σ') {I : Set K}, MapsCoeffsInto τ₁ R → MapsCoeffsInto τ₂ R → CommutesUpToSubstitution R τ₁ τ₂ →
    coeffSpan R τ₂ (coeffSpan R τ₁ I) ⊆ coeffSpan R τ₁ (coeffSpan R τ₂ I)
  coeffSpan_coeffSpan_subset_of_isGroupLaw : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} (p : LocalPresentation vk K) {I : Set K}, MapsCoeffsInto p.τ R → p.T ∈ R → p.HasGroupLaw →
    coeffSpan R p.τ (coeffSpan R p.τ I) ⊆ coeffSpan R p.τ I
  coeffSpan_expansionOfList : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} (l : List (LocalPresentation vk K)) {I : Set K},
    (∀ p ∈ l, MapsCoeffsInto p.τ R ∧ p.T ∈ R ∧ p.HasGroupLaw) → l.Pairwise (CommuteUpToSubstitution R) → ∀ p ∈ l,
    coeffSpan R p.τ (coeffSpan R (expansionOfList l).τ I) ⊆ coeffSpan R (expansionOfList l).τ I ∧ coeffSpan R (expansionOfList l).τ (coeffSpan R p.τ I) ⊆ coeffSpan R (expansionOfList l).τ I
  coeffSpan_expansionOfList_congr : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} (l l' : List (LocalPresentation vk K)),
    List.Forall₂ (fun p p' : LocalPresentation vk K => MapsCoeffsInto p.τ R ∧ MapsCoeffsInto p'.τ R ∧ ∀ I, coeffSpan R p'.τ I ⊆ coeffSpan R p.τ I) l l' →
    ∀ I, coeffSpan R (expansionOfList l').τ I ⊆ coeffSpan R (expansionOfList l).τ I

structure PowerSeriesExtensionProperties : Prop where
  uniq : ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {σ ι : Type} (x : ι → K) (φ ψ : K →ₐ[k] MvPowerSeries σ L),
    IsSeparablyGenerated vk x → (∀ f, constantCoeff (φ f) = constantCoeff (ψ f)) → (∀ i, φ (x i) = ψ (x i)) → φ = ψ
  ext : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type} (i : K →ₐ[k] K') (v : ι → K')
    (ψ : K →ₐ[k] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K'), AlgebraicIndependent i.fieldRange v →
    IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ → (∀ f, constantCoeff (ψ f) = i f) →
    (∀ a, constantCoeff (w a) = v a) → ∃ τ : PowerSeriesHom vk K' σ, IsDeformationMap τ ∧ (∀ f, τ (i f) = ψ f) ∧ ∀ a, τ (v a) = w a
  hom_ext : ∀ {K L : Type u} [Field K] [Algebra k K] [CommRing L] [IsDomain L] [Algebra k L] (S : Set K) (φ ψ : K →ₐ[k] L),
    IntermediateField.adjoin k S = ⊤ → (∀ f ∈ S, φ f = ψ f) → φ = ψ
  inv : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Finite σ'] {R : Subalgebra vk.integer K}
    (c : σ → MvPowerSeries σ' K) (a : σ → σ'), HasCoeffsInWithoutConstant R c →
    IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i))) →
    ∃ c' : σ' → MvPowerSeries σ K, HasCoeffsInWithoutConstant R c' ∧ ∀ F : MvPowerSeries σ K, subst c' (subst c F) = F
  indep : ∀ {L : Type u} [Field L] {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Finite σ']
    (F : σ → MvPowerSeries σ' L) (a : σ → σ'),
    Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F i)) ≠ 0 → AlgebraicIndependent L F
  til : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ), IsDeformationMap τ →
    ∃ θ : MvPowerSeries σ K ≃ₐ[k] MvPowerSeries σ K, (∀ F, θ F = linearExtension τ F) ∧ (∀ i, θ (X i) = X i) ∧
      (∀ f, θ (C f) = τ f) ∧ (∀ F, constantCoeff (θ F) = constantCoeff F) ∧
      ∀ S : AddSubgroup K, MapsCoeffsInto τ S → ∀ F, HasCoeffsIn S (θ F) ↔ HasCoeffsIn S F
  fac : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' ι : Type} [Finite σ] (q : PowerSeriesHom vk K σ) (τ : PowerSeriesHom vk K σ') (x : σ → K) (ε : σ → Bool)
    (v : ι → K) (T : K) (g : σ → MvPowerSeries σ' K), IsDeformationMap q → IsDeformationMap τ → IsSeparablyGenerated vk (Sum.elim x v) →
    IsTranslationBy q x ε X T → (∀ b, q (v b) = C (v b) ∧ τ (v b) = C (v b)) → (∀ i, constantCoeff (g i) = 0) →
    (∀ i, τ (x i) = if ε i then C (x i) * (1 + C T * g i) else C (x i) + C T * g i) → ∀ f, τ f = subst g (q f)
  grp : ∀ {K : Type u} [Field K] [Algebra k K] {ι : Type} (p : LocalPresentation vk K) (x : Fin p.N → K) (v : ι → K),
    IsSeparablyGenerated vk (Sum.elim x v) → IsTranslationBy p.τ x p.ε X p.T → (∀ b, p.τ (v b) = C (v b)) → p.HasGroupLaw

def MoveCommutesWithBall : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' ι : Type} [Finite σ] [Finite σ'] (R₀ R : Subalgebra vk.integer K)
    (τ : PowerSeriesHom vk K σ) (q : PowerSeriesHom vk K σ') (x : σ' → K) (ε : σ' → Bool) (v : ι → K) (T : K),
  IsDeformationMap τ → IsDeformationMap q → R₀ ≤ R → IsSeparablyGenerated vk (Sum.elim x v) → IsTranslationBy q x ε X T → (∀ b, q (v b) = C (v b)) → T ∈ R → T ≠ 0 →
  (∀ f ∈ R₀, ∀ d, d ≠ 0 → ∃ g ∈ R, coeff d (q f) = T * g) →
  (∀ i, if ε i then ScalesByUnit R₀ τ (x i) else HasCoeffsIn R₀ (τ (x i))) →
  (∀ b, ScalesByUnit (⊥ : Subalgebra vk.integer K) τ (v b)) → ScalesByUnit R τ T → CommutesUpToSubstitution R τ q ∧
  ∀ K₀ : Subfield K, (∀ f ∈ K₀, ∀ d, coeff d (τ f) ∈ K₀) → (∀ f ∈ K₀, ∀ d, coeff d (q f) ∈ K₀) → (∀ i, x i ∈ K₀) →
    (∀ i, ε i = true → x i ≠ 0) → T ∈ K₀ → CommutesUpToSubstitutionOver K₀ R τ q
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
