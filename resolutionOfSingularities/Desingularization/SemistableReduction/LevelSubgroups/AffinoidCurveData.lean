import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ArcSettings
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.LargeResidueFieldStabilization

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P]

def IsBoundedCloseToInclusion (K' : Subfield P) (C : Subring P) (x : C →+* P) : Prop :=
  (∀ y : C, ‖x y‖ ≤ ‖(y : P)‖) ∧
    ∃ c : ℝ, c < 1 ∧ ∀ y : C, (y : P) ∈ K' → ‖x y - y‖ ≤ c * ‖(y : P)‖

def IsAffinoidPresentation (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) : Prop :=
  (∀ ν, a ν ∈ C ∧ ‖a ν‖ ≤ 1) ∧ IsClosed (C : Set P) ∧ K'.toSubring ≤ C ∧
  ∀ y ∈ C, ∃ c : MvPowerSeries (Fin r) P, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, coeff I c ∈ K' ∧ ‖coeff I c‖ ≤ ‖y‖) ∧
    Desingularization.NonarchimedeanAnalysis.evalTsum a c = y

structure IsLiftOfGaAction (K' : Subfield P) (C : Subring P) (D : ℕ → C → C) : Prop where
  le : ∀ m (x : C), ‖(x : P)‖ ≤ 1 → ‖(D m x : P)‖ ≤ 1 ∧ (‖(x : P)‖ < 1 → ‖(D m x : P)‖ < 1)
  zero : ∀ x, D 0 x = x
  fin : ∀ x : C, ‖(x : P)‖ ≤ 1 → ∃ M, ∀ m, M < m → ‖(D m x : P)‖ < 1
  add : ∀ m (x y : C), ‖(x : P)‖ ≤ 1 → ‖(y : P)‖ ≤ 1 → ‖((D m (x + y) - D m x - D m y : C) : P)‖ < 1
  mul : ∀ m (x y : C), ‖(x : P)‖ ≤ 1 → ‖(y : P)‖ ≤ 1 →
    ‖((D m (x * y) - ∑ i ∈ Finset.range (m + 1), D i x * D (m - i) y : C) : P)‖ < 1
  iter : ∀ l m (x : C), ‖(x : P)‖ ≤ 1 →
    ‖((D l (D m x) - ((l + m).choose l : C) * D (l + m) x : C) : P)‖ < 1
  base : ∀ m (x : C), 0 < m → (x : P) ∈ K' → ‖(x : P)‖ ≤ 1 → ‖(D m x : P)‖ < 1
  ne : ∃ (m : ℕ) (x : C), 0 < m ∧ ‖(x : P)‖ ≤ 1 ∧ ‖(D m x : P)‖ = 1

def HasResidueFlowAt {C : Subring P} (D : ℕ → C → C) (t : P) (x : C →+* P) : Prop :=
  ∀ y : C, ‖(y : P)‖ ≤ 1 → ∃ M₀, ∀ M, M₀ ≤ M →
    ‖x y - ∑ m ∈ Finset.range M, (D m y : P) * t ^ m‖ < 1

def IsOrthonormalPBasis (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) : Prop :=
  (∀ i, z i ∈ A ∧ ‖z i‖ ≤ 1) ∧
  (∀ y ∈ A, ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, basisMonomial z I * c I ^ p) ∧
  ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) → ∀ J, ‖c J‖ ^ p ≤ ‖∑ I, basisMonomial z I * c I ^ p‖

def IsRestrictedGaussNormLE (N : Subfield P) (c : ℝ) (f : PowerSeries P) : Prop :=
  (∀ m, PowerSeries.coeff m f ∈ N ∧ ‖PowerSeries.coeff m f‖ ≤ c) ∧
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m f‖) Filter.atTop (nhds 0)

def IsPerfectFullValueGroup (p : ℕ) (P₀ : Subfield P) : Prop :=
  (∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) ∧ ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P₀, ‖x‖ = r

def IsRestrictedSeriesLift (K' N : Subfield P) (C : Subring P) (D : ℕ → C → C) (φ : C →+* PowerSeries P) : Prop :=
  (∀ y : C, IsRestrictedGaussNormLE N ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) ∧
  (∀ y : C, ‖(y : P)‖ ≤ 1 → ∀ m, ‖PowerSeries.coeff m (φ y) - D m y‖ < 1) ∧
  ∃ c : ℝ, c < 1 ∧ ∀ y : C, (y : P) ∈ K' → ∀ m, 0 < m → ‖PowerSeries.coeff m (φ y)‖ ≤ c * ‖(y : P)‖
end

def NullArcsHaveConstantResidue {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] (η : K →ₐ[k] P)
    (Kb : Set P) (C : Subring P) : Prop :=
  ∀ φ : C →+* PowerSeries P, (∀ y : C, IsRestrictedGaussNormLE ⊤ ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) →
    (∃ c : ℝ, c < 1 ∧ ∀ y : C, (y : P) ∈ Kb → ∀ m, 0 < m → ‖PowerSeries.coeff m (φ y)‖ ≤ c * ‖(y : P)‖) →
    (∃ c : ℝ, c < 1 ∧ ∀ y : C, (y : P) ∈ Set.range η → ∀ m, 0 < m →
      ‖PowerSeries.coeff m (φ y)‖ ≤ c * ‖(y : P)‖) →
    ∀ y : C, ‖(y : P)‖ ≤ 1 → ∀ m, 0 < m → ‖PowerSeries.coeff m (φ y)‖ < 1

def HasGaussPoints (k : Type u) [Field k] {P : Type u} [NormedField P] [Algebra k P] (N : Set P) : Prop :=
  ∀ S : Set P, Cardinal.mk S ≤ Cardinal.mk N + Cardinal.aleph0 → HasUncountableResidueTranscendence (k := k) S ∧
    ∃ z : P, ‖z‖ = 1 ∧ ∀ G : Polynomial P, (∀ i, G.coeff i ∈ IntermediateField.adjoin k S) →
      ∀ i, ‖G.coeff i‖ ≤ ‖G.eval z‖

structure ValuedCurveSetting (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (p : ℕ)
    [Fact p.Prime] where
  P : Type u
  [nf : NormedField P]
  [um : IsUltrametricDist P]
  [alg : Algebra k P]
  [chp : CharP P p]
  big : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P
  η : K →ₐ[k] P
  iso : ∀ g, ‖η g‖ = v g
  P₀ : Subfield P
  K' : Subfield P
  N : Subfield P
  coordRing : Subring P
  scal : IsPerfectFullValueGroup p P₀
  P₀_k : ∀ c : k, algebraMap k P c ∈ P₀
  le₁ : P₀ ≤ K'
  le₂ : coordRing ≤ N.toSubring
  hL : ∀ g, η g ∈ coordRing
  closedN : IsClosed (N : Set P)
  closedK : IsClosed (K' : Set P)
  tens : ∀ D, HasTensorNorm (iterateFrobeniusImage p D η.fieldRange.toSubfield) η.fieldRange.toSubfield (iterateFrobeniusImage p D N)
  j : ℕ
  u : Fin j → K'
  opb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u
  bigN : HasGaussPoints k (N : Set P)
  small : CardLtResidueField (N : Set P)
  univ : ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ c : k, algebraMap k P c ∈ M) → (∀ g, ‖x g‖ = ‖(g : P)‖) →
    (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z
  r : ℕ
  gen : Fin r → P
  aff : IsAffinoidPresentation K' coordRing gen
  const : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ K', ‖η g ^ p ^ e - c‖ < ‖η g‖ ^ p ^ e
  D : ℕ → coordRing → coordRing
  ga : IsLiftOfGaAction K' coordRing D
  lam : P
  lam_mem : lam ∈ P₀ ∧ lam ≠ 0
  act : ∀ h : P ≃ₐ[k] P, IsIsometryFixing (η.fieldRange : Set P) h → ∀ t : P, ‖t‖ ≤ 1 →
    ∀ x : coordRing →+* P, IsBoundedCloseToInclusion K' coordRing x → HasResidueFlowAt D t x → ∃ x' : coordRing →+* P, IsBoundedCloseToInclusion K' coordRing x' ∧
      (∀ g, x' ⟨η g, hL g⟩ = h (x ⟨η g, hL g⟩)) ∧ HasResidueFlowAt D (h (lam * t) / lam) x'
  nn : NullArcsHaveConstantResidue η (K' : Set P) coordRing

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsTeichmullerLift : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [CharP P p] (P₀ N : Subfield P)
    (A : Subring P) (s : ℕ) (z : Fin s → P) (zs : Fin s → PowerSeries P) (φ₁ : P → PowerSeries P) (ε : ℝ),
    IsPerfectFullValueGroup p P₀ → P₀.toSubring ≤ A → A ≤ N.toSubring → IsClosed (N : Set P) → IsOrthonormalPBasis p A z → ε < 1 → 0 ≤ ε →
    (∀ y ∈ A, ‖y‖ ≤ 1 → IsRestrictedGaussNormLE N 1 (φ₁ y) ∧ ‖PowerSeries.coeff 0 (φ₁ y) - y‖ ≤ ε) →
    (∀ y ∈ A, ∀ y' ∈ A, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 →
      IsRestrictedGaussNormLE N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧ IsRestrictedGaussNormLE N ε (φ₁ (y * y') - φ₁ y * φ₁ y')) →
    (∀ c ∈ P₀, ‖c‖ ≤ 1 → IsRestrictedGaussNormLE N ε (φ₁ c - PowerSeries.C c)) →
    (∀ i, IsRestrictedGaussNormLE N 1 (zs i) ∧ PowerSeries.coeff 0 (zs i) = z i ∧ IsRestrictedGaussNormLE N ε (φ₁ (z i) - zs i)) →
    ∃ φ : A →+* PowerSeries P, (∀ y : A, IsRestrictedGaussNormLE N ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) ∧
      ∀ y : A, ‖(y : P)‖ ≤ 1 → IsRestrictedGaussNormLE N ε (φ y - φ₁ y)

def ExistsApproximateHomLift : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (K' N : Subfield P)
    (C : Subring P) (r : ℕ) (a : Fin r → P) (D : ℕ → C → C), IsClosed (K' : Set P) → IsClosed (N : Set P) →
    (∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ K', ‖x‖ = ρ) → C ≤ N.toSubring → IsAffinoidPresentation K' C a → IsLiftOfGaAction K' C D →
    ∃ (φ₁ : P → PowerSeries P) (ε : ℝ), ε < 1 ∧ 0 ≤ ε ∧
      (∀ y : C, ‖(y : P)‖ ≤ 1 → IsRestrictedGaussNormLE N 1 (φ₁ y) ∧ PowerSeries.coeff 0 (φ₁ y) = y ∧
        ∀ m, ‖PowerSeries.coeff m (φ₁ y) - D m y‖ < 1) ∧
      (∀ y ∈ C, ∀ y' ∈ C, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 →
        IsRestrictedGaussNormLE N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧ IsRestrictedGaussNormLE N ε (φ₁ (y * y') - φ₁ y * φ₁ y')) ∧
      ∀ c ∈ K', ‖c‖ ≤ 1 → IsRestrictedGaussNormLE N ε (φ₁ c - PowerSeries.C c)

def ExistsPBasisLocalizationOfGaAction : Prop :=
  ∀ (κ R : Type u) [Field κ] [CharP κ p] [CommRing R] [IsDomain R] [Algebra κ R] [Algebra.FiniteType κ R]
    (j : ℕ) (u : Fin j → κ), (∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, basisMonomial u I * c I ^ p) →
    ∀ γ : R →ₐ[κ] Polynomial R, (∀ g, (γ g).coeff 0 = g) →
    (∀ g l m, (γ ((γ g).coeff m)).coeff l = ((l + m).choose l : R) * (γ g).coeff (l + m)) →
    ∃ (f : R) (s : ℕ) (z : Fin s → R), f ≠ 0 ∧ γ f = Polynomial.C f ∧
      (∀ c : (Fin s → Fin p) → R, ∑ I, (∏ i, z i ^ (I i : ℕ)) * c I ^ p = 0 → c = 0) ∧
      ∀ y : R, ∃ (e : ℕ) (c : (Fin s → Fin p) → R),
        f ^ (p * e) * y = ∑ I, (∏ i, z i ^ (I i : ℕ)) * c I ^ p

def ExistsOrthonormalPBasisOfLocalization : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [CharP P p] (P₀ K' : Subfield P)
    (C : Subring P) (r : ℕ) (a : Fin r → P) (j : ℕ) (u : Fin j → K') (D : ℕ → C → C),
    IsPerfectFullValueGroup p P₀ → P₀ ≤ K' → IsClosed (K' : Set P) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u → IsAffinoidPresentation K' C a → IsLiftOfGaAction K' C D →
    ∃ (f : C) (A : Subring P) (s : ℕ) (z : Fin s → P), ‖(f : P)‖ = 1 ∧ (∀ m, 0 < m → ‖(D m f : P)‖ < 1) ∧
      (A : Set P) = closure {y | ∃ (x : C) (e : ℕ), y = x / (f : P) ^ e} ∧ (∀ i, z i ∈ C) ∧ IsOrthonormalPBasis p A z

def ExistsRestrictedSeriesLift : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P] [CharP P p] (P₀ K' N : Subfield P)
    (C : Subring P) (r : ℕ) (a : Fin r → P) (j : ℕ) (u : Fin j → K') (D : ℕ → C → C),
    IsPerfectFullValueGroup p P₀ → P₀ ≤ K' → IsClosed (K' : Set P) → IsClosed (N : Set P) → C ≤ N.toSubring → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    IsAffinoidPresentation K' C a → IsLiftOfGaAction K' C D → ∃ φ : C →+* PowerSeries P, IsRestrictedSeriesLift K' N C D φ

def PreArcExistsOfBoundedDerivations : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Desingularization.IsRankOneFunctionFieldValuation k v → HasBoundedDerivations k v →
    Nonempty (ValuedCurveSetting k K v p) → PreArcWithLargeResidueField k p v

end Desingularization.SemistableReduction.AnalyticFrames
