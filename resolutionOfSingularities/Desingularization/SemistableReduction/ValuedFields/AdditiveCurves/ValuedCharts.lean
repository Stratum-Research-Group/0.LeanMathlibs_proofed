import Desingularization.SemistableReduction.ValuedFields.SemistableModel.ResolutionProblems
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GeometricClosureSystem
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

structure LargeAction (k P : Type u) [Field k] [NormedField P] [Algebra k P] : Prop where
  ac : IsAlgClosed P
  sph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P
  onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r
  unc : ∃ S : Set P, ¬ S.Countable ∧ (∀ s ∈ S, ‖s‖ = 1) ∧
    ∀ (G : MvPolynomial S k) (d : S →₀ ℕ),
      ‖algebraMap k P (G.coeff d)‖ ≤ ‖MvPolynomial.aeval (Subtype.val : S → P) G‖

section
variable {σ : Type} {E : Type u} [NormedField E]

noncomputable def supNorm (f : MvPowerSeries σ E) : ℝ := ⨆ I, ‖coeff I f‖
def IsBounded (f : MvPowerSeries σ E) : Prop := ∃ C : ℝ, ∀ I, ‖coeff I f‖ ≤ C
def IsRestricted (f : MvPowerSeries σ E) : Prop := ∀ ε : ℝ, 0 < ε → {I | ε ≤ ‖coeff I f‖}.Finite
def SupportedIn {R : Type u} [CommRing R] (S : Set σ) (f : MvPowerSeries σ R) : Prop :=
  ∀ I, coeff I f ≠ 0 → ∀ m ∈ I.support, m ∈ S
noncomputable def evalAt (a : σ → E) (f : MvPowerSeries σ E) : E :=
  ∑' I : σ →₀ ℕ, coeff I f * I.prod fun m e => a m ^ e
noncomputable def pairing {R : Type u} [CommRing R] (m : σ) (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun I => ((I m + 1 : ℕ) : R) * coeff (I + Finsupp.single m 1) f

def IsOrthogonalBasis (p : ℕ) [Fintype σ] [DecidableEq σ] (u : σ → E) : Prop :=
  (∀ x : E, ∃ a : (σ → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) ∧
  ∀ (a : (σ → Fin p) → E) (J : σ → Fin p),
    ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p‖ ∧ ∀ m, ‖u m‖ ≤ 1

abbrev residue (E : Type u) [NormedField E] [IsUltrametricDist E] : Type u :=
  IsLocalRing.ResidueField (NormedField.valuation (K := E)).valuationSubring

def reduction [IsUltrametricDist E] (x : MvPowerSeries σ E) (G : MvPolynomial σ (residue E)) : Prop :=
  ∀ I, ∃ a : (NormedField.valuation (K := E)).valuationSubring,
    (a : E) = coeff I x ∧ IsLocalRing.residue _ a = G.coeff I
end

section
variable {k P : Type u} [Field k] [NormedField P] [Algebra k P] {F : Type u} [Field F] [Algebra k F]
def IsDegreeLe (Q Q' : F → P) (c : ℝ) : Prop := ∀ h : F, ‖Q' h - Q h‖ ≤ c * ‖Q h‖
def IsNear (Q Q' : F → P) : Prop := ∃ c : ℝ, c < 1 ∧ IsDegreeLe Q Q' c
def MemValueGroup (g : P ≃ₐ[k] P) : Prop := ∀ a : P, a ≠ 0 → ‖g a - a‖ < ‖a‖

structure IsValuationCompatible (p : ℕ) {σ : Type} (η : F →ₐ[k] P) (Φ : F →ₐ[k] MvPowerSeries σ P) : Prop where
  const : ∀ h, constantCoeff (Φ h) = η h
  contr : ∀ h I, ‖coeff I (Φ h)‖ ≤ ‖η h‖
  gen : ∀ (N : ℕ) (m : σ) (c : ℝ), 1 < c → ∃ (r : ℕ) (h : Fin r → F) (a : Fin r → P),
    (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧ ∀ I : σ →₀ ℕ, (∀ m', I m' < p ^ N) →
      coeff I (∑ s, a s • Φ (h s)) = coeff I (X m : MvPowerSeries σ P)
end

abbrev basisSet (n j : ℕ) : Type := {m : Fin n // (m : ℕ) < j}
abbrev valuationVector (n j : ℕ) : Type := {m : Fin n // j ≤ (m : ℕ)}

structure ValuedChart (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (p : ℕ)
    {n : ℕ} (t : Fin n → K) (j : ℕ) where
  P : Type u
  [instIsNormal : NormedField P]
  [um : IsUltrametricDist P]
  [instAlgebra : Algebra k P]
  big : LargeAction k P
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
  vc : IsValuationCompatible p F.val Φ
  tri : ∀ m, SupportedIn {m' : Fin n | (m' : ℕ) < j ∨ m' ≤ m} (Φ (y m))
  O : Subalgebra P (MvPowerSeries (Fin n) P)
  O_eq : ∀ f, f ∈ O ↔ IsBounded f ∧ SupportedIn {m' : Fin n | (m' : ℕ) < j} f
  E : Type u
  [instIsNormalExceptionalSet : NormedField E]
  [umE : IsUltrametricDist E]
  ψ : O →+* E
  ψ_iso : ∀ f : O, ‖ψ f‖ = supNorm (f : MvPowerSeries (Fin n) P)
  sphE : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete E
  immE : ∀ x : E, x ≠ 0 → ∃ a b : O, ‖x - ψ a / ψ b‖ < ‖x‖
  u : basisSet n j → O
  u_eq : ∀ m, (u m : MvPowerSeries (Fin n) P) = X m.1
  opb : IsOrthogonalBasis p fun m => ψ (u m)
  fr : valuationVector n j → MvPowerSeries (Fin n) P
  fr_mem : ∀ l, fr l ∈ Submodule.span O (Set.range Φ)
  fr_zero : ∀ l, ‖constantCoeff (fr l)‖ < 1
  fr_orth : ∀ G : MvPolynomial (valuationVector n j) O, ∀ I,
    supNorm ((G.coeff I : O) : MvPowerSeries (Fin n) P) ≤ supNorm (MvPolynomial.aeval fr G) ∧
    ∀ l, IsBounded (fr l) ∧ supNorm (fr l) ≤ 1
  ex : F →ₐ[k] MvPowerSeries (valuationVector n j) O
  ex_sum : ∀ h (ε : ℝ), 0 < ε → ∃ G : MvPolynomial (valuationVector n j) O,
    (∀ I, supNorm ((G.coeff I - coeff I (ex h) : O) : MvPowerSeries (Fin n) P) ≤ ε) ∧
    ∀ J, ‖coeff J (Φ h - MvPolynomial.aeval fr G)‖ ≤ ε
  fat : ∀ h, ∃ r C : ℝ, 1 < r ∧ ∀ I : valuationVector n j →₀ ℕ, ‖ψ (coeff I (ex h))‖ * r ^ I.degree ≤ C
  cls : ∀ h : F, h ≠ 0 → ∀ I, I ≠ 0 → ‖ψ (coeff I (ex h))‖ < ‖(h : P)‖
  flag : ∀ l : valuationVector n j, ∃ (d : ℕ) (x : Fin d → MvPowerSeries (valuationVector n j) E),
    (∀ s, x s ∈ Submodule.span E ((fun h => MvPowerSeries.map ψ (ex h)) ''
      {h : F | (h : P) ∈ IntermediateField.adjoin k ((fun m => (y m : P)) '' {m | m ≤ l.1})})) ∧
    ∃ s₀, supNorm (∑ s, x s * X l ^ (s : ℕ)) < supNorm (x s₀)
  scale : ∀ l : valuationVector n j, ∃ c : P, c ≠ 0 ∧ ∀ f : {m : valuationVector n j // m ≤ l} → valuationVector n j, StrictMono f →
    ∀ I, ‖ψ (coeff I (Matrix.det (Matrix.of fun a b : {m : valuationVector n j // m ≤ l} =>
        pairing (f b) (ex (y a.1.1)))) - (if I = 0 ∧ f = Subtype.val then algebraMap P O c else 0))‖ < ‖c‖

namespace ValuedChart
attribute [instance] instIsNormal um instAlgebra instIsNormalExceptionalSet umE
end ValuedChart

def gradedBasis {K : Type u} [Field K] (v : Valuation K ℝ≥0) (p : ℕ) {n : ℕ} (t : Fin n → K) (s : ℕ) :
    Prop :=
  (∀ (a : (basisSet n s → Fin p) → K) J, v ((∏ m, t m.1 ^ (J m : ℕ)) * a J ^ p) ≤
    v (∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a I ^ p)) ∧ (∀ m : basisSet n s, t m.1 ≠ 0) ∧
  ∀ g : K, g ≠ 0 → ∃ a : (basisSet n s → Fin p) → K, v (g - ∑ I, (∏ m, t m.1 ^ (I m : ℕ)) * a I ^ p) < v g

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
