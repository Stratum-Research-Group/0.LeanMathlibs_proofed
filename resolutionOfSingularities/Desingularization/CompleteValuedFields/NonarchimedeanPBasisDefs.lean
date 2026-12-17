import Desingularization.LocalUniformization.ResolutionAndUniformization
import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis

structure IsLargeValuedField (k P : Type u) [Field k] [NormedField P] [Algebra k P] : Prop where
  ac : IsAlgClosed P
  sph : Desingularization.AbsorbingWords.SphericallyComplete P
  onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r
  triv : ∀ c : k, c ≠ 0 → ‖algebraMap k P c‖ = 1
  unc : ∃ S : Set P, ¬ S.Countable ∧
    ∀ G : MvPolynomial S k, G ≠ 0 → ‖MvPolynomial.aeval (Subtype.val : S → P) G‖ = 1

section
variable {σ : Type} {E : Type u} [NormedField E]

noncomputable def supNorm (f : MvPowerSeries σ E) : ℝ := ⨆ I, ‖coeff I f‖
def HasBoundedCoeffs (f : MvPowerSeries σ E) : Prop := ∃ C : ℝ, ∀ I, ‖coeff I f‖ ≤ C
def IsRestricted (f : MvPowerSeries σ E) : Prop := ∀ ε : ℝ, 0 < ε → {I | ε ≤ ‖coeff I f‖}.Finite
def VarsSubset {R : Type u} [CommRing R] (S : Set σ) (f : MvPowerSeries σ R) : Prop :=
  ∀ I, coeff I f ≠ 0 → ∀ m ∈ I.support, m ∈ S
noncomputable def evalTsum (a : σ → E) (f : MvPowerSeries σ E) : E :=
  ∑' I : σ →₀ ℕ, coeff I f * I.prod fun m e => a m ^ e
noncomputable def formalPartialDeriv {R : Type u} [CommRing R] (m : σ) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun I => ((I m + 1 : ℕ) : R) * coeff (I + Finsupp.single m 1) f

def IsOrthonormalPBasis (p : ℕ) [Fintype σ] [DecidableEq σ] (u : σ → E) : Prop :=
  (∀ x : E, ∃ a : (σ → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) ∧
  ∀ (a : (σ → Fin p) → E) (J : σ → Fin p),
    ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p‖ ∧ ∀ m, ‖u m‖ ≤ 1

abbrev NormResidueField (E : Type u) [NormedField E] [IsUltrametricDist E] : Type u :=
  IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring

def IsReduction [IsUltrametricDist E] (x : MvPowerSeries σ E) (G : MvPolynomial σ (NormResidueField E)) : Prop :=
  ∀ I, ∃ a : (NormedField.valuation (K := E)).valuationSubring,
    (a : E) = coeff I x ∧ IsLocalRing.residue _ a = G.coeff I
end

section
variable {k P : Type u} [Field k] [NormedField P] [Algebra k P] {F : Type u} [Field F] [Algebra k F]
def DistLE (Q Q' : F → P) (c : ℝ) : Prop := ∀ h : F, ‖Q' h - Q h‖ ≤ c * ‖Q h‖
def DistLtOne (Q Q' : F → P) : Prop := ∃ c : ℝ, c < 1 ∧ DistLE Q Q' c
def TrivialOnGraded (g : P ≃ₐ[k] P) : Prop := ∀ a : P, a ≠ 0 → ‖g a - a‖ < ‖a‖

structure IsVirtualCoordinates (p : ℕ) {σ : Type} (η : F →ₐ[k] P) (Φ : F →ₐ[k] MvPowerSeries σ P) : Prop where
  const : ∀ h, constantCoeff (Φ h) = η h
  contr : ∀ h I, ‖coeff I (Φ h)‖ ≤ ‖η h‖
  gen : ∀ (N : ℕ) (m : σ) (c : ℝ), 1 < c → ∃ (r : ℕ) (h : Fin r → F) (a : Fin r → P),
    (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧ ∀ I : σ →₀ ℕ, (∀ m', I m' < p ^ N) →
      coeff I (∑ s, a s • Φ (h s)) = coeff I (X m : MvPowerSeries σ P)
end

abbrev FinBelow (n j : ℕ) : Type := {m : Fin n // (m : ℕ) < j}
abbrev FrameIndex (n j : ℕ) : Type := {m : Fin n // j ≤ (m : ℕ)}

structure AnalyticFrame (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (p : ℕ)
    {n : ℕ} (t : Fin n → K) (j : ℕ) where
  P : Type u
  [instNormedFieldAmbient : NormedField P]
  [um : IsUltrametricDist P]
  [instAlgebra : Algebra k P]
  big : IsLargeValuedField k P
  ι : K →ₐ[k] P
  iso : ∀ g, ‖ι g‖ = v g
  F : IntermediateField k P
  y : Fin n → F
  e : Fin n → ℕ
  root : ∀ m, (y m : P) ^ p ^ e m = ι (t m)
  F_eq : F = ι.fieldRange ⊔ IntermediateField.adjoin k (Set.range fun m => (y m : P))
  q : ℕ
  q_pow : ∃ a, q = p ^ a
  q_mem : ∀ h : F, (h : P) ^ q ∈ ι.fieldRange
  Φ : F →ₐ[k] MvPowerSeries (Fin n) P
  vc : IsVirtualCoordinates p F.val Φ
  tri : ∀ m, VarsSubset {m' : Fin n | (m' : ℕ) < j ∨ m' ≤ m} (Φ (y m))
  O : Subalgebra P (MvPowerSeries (Fin n) P)
  O_eq : ∀ f, f ∈ O ↔ HasBoundedCoeffs f ∧ VarsSubset {m' : Fin n | (m' : ℕ) < j} f
  E : Type u
  [instNormedFieldImmediateExtension : NormedField E]
  [umE : IsUltrametricDist E]
  ψ : O →+* E
  ψ_iso : ∀ f : O, ‖ψ f‖ = supNorm (f : MvPowerSeries (Fin n) P)
  sphE : Desingularization.AbsorbingWords.SphericallyComplete E
  immE : ∀ x : E, x ≠ 0 → ∃ a b : O, ‖x - ψ a / ψ b‖ < ‖x‖
  u : FinBelow n j → O
  u_eq : ∀ m, (u m : MvPowerSeries (Fin n) P) = X m.1
  opb : IsOrthonormalPBasis p fun m => ψ (u m)
  fr : FrameIndex n j → MvPowerSeries (Fin n) P
  fr_mem : ∀ l, fr l ∈ Submodule.span O (Set.range Φ)
  fr_zero : ∀ l, ‖constantCoeff (fr l)‖ < 1
  fr_orth : ∀ G : MvPolynomial (FrameIndex n j) O, ∀ I,
    supNorm ((G.coeff I : O) : MvPowerSeries (Fin n) P) ≤ supNorm (MvPolynomial.aeval fr G) ∧
    ∀ l, HasBoundedCoeffs (fr l) ∧ supNorm (fr l) ≤ 1
  ex : F →ₐ[k] MvPowerSeries (FrameIndex n j) O
  ex_sum : ∀ h (ε : ℝ), 0 < ε → ∃ G : MvPolynomial (FrameIndex n j) O,
    (∀ I, supNorm ((G.coeff I - coeff I (ex h) : O) : MvPowerSeries (Fin n) P) ≤ ε) ∧
    ∀ J, ‖coeff J (Φ h - MvPolynomial.aeval fr G)‖ ≤ ε
  fat : ∀ h, ∃ r C : ℝ, 1 < r ∧ ∀ I : FrameIndex n j →₀ ℕ, ‖ψ (coeff I (ex h))‖ * r ^ I.degree ≤ C
  cls : ∀ h : F, h ≠ 0 → ∀ I, I ≠ 0 → ‖ψ (coeff I (ex h))‖ < ‖(h : P)‖
  flag : ∀ l : FrameIndex n j, ∃ (d : ℕ) (x : Fin d → MvPowerSeries (FrameIndex n j) E),
    (∀ s, x s ∈ Submodule.span E ((fun h => MvPowerSeries.map ψ (ex h)) ''
      {h : F | (h : P) ∈ IntermediateField.adjoin k ((fun m => (y m : P)) '' {m | m ≤ l.1})})) ∧
    ∃ s₀, supNorm (∑ s, x s * X l ^ (s : ℕ)) < supNorm (x s₀)
  scale : ∀ l : FrameIndex n j, ∃ c : P, c ≠ 0 ∧ ∀ f : {m : FrameIndex n j // m ≤ l} → FrameIndex n j, StrictMono f →
    ∀ I, ‖ψ (coeff I (Matrix.det (Matrix.of fun a b : {m : FrameIndex n j // m ≤ l} =>
        formalPartialDeriv (f b) (ex (y a.1.1)))) - (if I = 0 ∧ f = Subtype.val then algebraMap P O c else 0))‖ < ‖c‖

namespace AnalyticFrame
attribute [instance] instNormedFieldAmbient um instAlgebra instNormedFieldImmediateExtension umE
end AnalyticFrame

def IsGradedPBasis {K : Type u} [Field K] (v : Valuation K ℝ≥0) (p : ℕ) {n : ℕ} (t : Fin n → K) (s : ℕ) :
    Prop :=
  (∀ (a : (FinBelow n s → Fin p) → K) J, v ((∏ m, t m.1 ^ (J m : ℕ)) * a J ^ p) ≤
    v (∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a I ^ p)) ∧ (∀ m : FinBelow n s, t m.1 ≠ 0) ∧
  ∀ g : K, g ≠ 0 → ∃ a : (FinBelow n s → Fin p) → K, v (g - ∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a I ^ p) < v g

end Desingularization.NonarchimedeanAnalysis
