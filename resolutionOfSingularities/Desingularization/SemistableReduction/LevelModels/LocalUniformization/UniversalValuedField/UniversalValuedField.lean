import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.ResolutionAndLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HomogeneousMatroidAction
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AnalyticFrames

structure IsUniversalValuedField (k P : Type u) [Field k] [NormedField P] [Algebra k P] : Prop where
  ac : IsAlgClosed P
  sph : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete P
  onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r
  unc : ∃ S : Set P, ¬ S.Countable ∧ (∀ s ∈ S, ‖s‖ = 1) ∧
    ∀ (G : MvPolynomial S k) (d : S →₀ ℕ),
      ‖algebraMap k P (G.coeff d)‖ ≤ ‖MvPolynomial.aeval (Subtype.val : S → P) G‖

section
variable {σ : Type} {E : Type u} [NormedField E]

noncomputable def supNorm (f : MvPowerSeries σ E) : ℝ := ⨆ I, ‖coeff I f‖

def IsBoundedCoeffs (f : MvPowerSeries σ E) : Prop := ∃ C : ℝ, ∀ I, ‖coeff I f‖ ≤ C

def VarsSubset {R : Type u} [CommRing R] (S : Set σ) (f : MvPowerSeries σ R) : Prop :=
  ∀ I, coeff I f ≠ 0 → ∀ m ∈ I.support, m ∈ S

noncomputable def evalAt (a : σ → E) (f : MvPowerSeries σ E) : E :=
  ∑' I : σ →₀ ℕ, coeff I f * I.prod fun m e => a m ^ e

noncomputable def partialDeriv {R : Type u} [CommRing R] (m : σ) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun I => ((I m + 1 : ℕ) : R) * coeff (I + Finsupp.single m 1) f

def IsOrthonormalPBasis (p : ℕ) [Fintype σ] [DecidableEq σ] (u : σ → E) : Prop :=
  (∀ x : E, ∃ a : (σ → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) ∧
  ∀ (a : (σ → Fin p) → E) (J : σ → Fin p),
    ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p‖ ∧ ∀ m, ‖u m‖ ≤ 1
end

section
variable {k P : Type u} [Field k] [NormedField P] [Algebra k P] {F : Type u} [Field F] [Algebra k F]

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
  [instAlgebraUniversalField : Algebra k P]
  big : IsUniversalValuedField k P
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
  O_eq : ∀ f, f ∈ O ↔ IsBoundedCoeffs f ∧ VarsSubset {m' : Fin n | (m' : ℕ) < j} f
  E : Type u
  [instNormedFieldImmediateExt : NormedField E]
  [umE : IsUltrametricDist E]
  ψ : O →+* E
  ψ_iso : ∀ f : O, ‖ψ f‖ = supNorm (f : MvPowerSeries (Fin n) P)
  sphE : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete E
  immE : ∀ x : E, x ≠ 0 → ∃ a b : O, ‖x - ψ a / ψ b‖ < ‖x‖
  u : FinBelow n j → O
  u_eq : ∀ m, (u m : MvPowerSeries (Fin n) P) = X m.1
  opb : IsOrthonormalPBasis p fun m => ψ (u m)
  fr : FrameIndex n j → MvPowerSeries (Fin n) P
  fr_mem : ∀ l, fr l ∈ Submodule.span O (Set.range Φ)
  fr_zero : ∀ l, ‖constantCoeff (fr l)‖ < 1
  fr_orth : ∀ G : MvPolynomial (FrameIndex n j) O, ∀ I,
    supNorm ((G.coeff I : O) : MvPowerSeries (Fin n) P) ≤ supNorm (MvPolynomial.aeval fr G) ∧
    ∀ l, IsBoundedCoeffs (fr l) ∧ supNorm (fr l) ≤ 1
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
        partialDeriv (f b) (ex (y a.1.1)))) - (if I = 0 ∧ f = Subtype.val then algebraMap P O c else 0))‖ < ‖c‖

namespace AnalyticFrame
attribute [instance] instNormedFieldAmbient um instAlgebraUniversalField instNormedFieldImmediateExt umE
end AnalyticFrame

end Desingularization.SemistableReduction.TerminalPresentations.AnalyticFrames
