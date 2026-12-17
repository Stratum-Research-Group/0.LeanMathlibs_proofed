import Mathlib
import Foliation.CodimOne.ClosedForms.NormalFormStatements

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms

noncomputable section

section Objects

variable (K : Type u) [Field K] (σ : Type v)

def IsAdicClosed {M : Type w} [AddCommGroup M] [Module (MvPowerSeries σ K) M] [Module K M]
    [IsScalarTower K (MvPowerSeries σ K) M] (W : Submodule K M) : Prop :=
  ∀ f : M, (∀ n : ℕ, ∃ g ∈ W,
    f - g ∈ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n • ⊤ : Submodule (MvPowerSeries σ K) M)) → f ∈ W

def InducesOnQuotient {M : Type w} [AddCommGroup M] [Module (MvPowerSeries σ K) M] [Module K M]
    [IsScalarTower K (MvPowerSeries σ K) M] (P : Submodule (MvPowerSeries σ K) M) (T : M → M)
    (τ : Module.End K (M ⧸ P)) : Prop :=
  ∀ m : M, τ (Submodule.Quotient.mk m) = Submodule.Quotient.mk (T m)

end Objects

def IsJordanSemisimplePart {K : Type u} [Field K] {V : Type w} [AddCommGroup V] [Module K V] (T S : Module.End K V) : Prop :=
  Module.End.IsSemisimple S ∧ IsNilpotent (T - S) ∧ Commute T S

section JordanR

variable (K : Type u) [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

def IsAdicJordanDecomposition (X S N : MvPowerSeries σ K →ₗ[K] MvPowerSeries σ K) : Prop :=
  X = S + N ∧ ∀ n : ℕ, ∃ τX τS τN : Module.End K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n),
    InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) X τX ∧
    InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) S τS ∧
    InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) N τN ∧
    τX = τS + τN ∧ Module.End.IsSemisimple τS ∧ IsNilpotent τN ∧ Commute τS τN

def IsSemisimplePartDerivation (X S : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : Prop :=
  IsAdicJordanDecomposition K X.toLinearMap S.toLinearMap (X - S).toLinearMap

def IsAdicSemisimple (S : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : Prop :=
  (∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), S f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) ∧
    ∀ n : ℕ, ∃ τ : Module.End K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n),
      InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) S τ ∧ Module.End.IsSemisimple τ

def IsTangentBasis (B : Finset σ) (L : CoeffFieldLogForms K B) {ι : Type*} [Fintype ι]
    (b : ι → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : Prop :=
  (∀ j, b j ∈ tangentDerivationSet K B L) ∧ ∀ D ∈ tangentDerivationSet K B L, ∃! c : ι → MvPowerSeries σ K, D = ∑ j, c j • b j

def IsTorusData (B : Finset σ) (L : CoeffFieldLogForms K B)
    (S : Fin (Fintype.card σ - 1) → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (z : σ → MvPowerSeries σ K)
    (Z : Fin (Fintype.card σ - 1) → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (w : Fin (Fintype.card σ - 1) → σ → K) : Prop :=

  (∀ i j, ⁅S i, S j⁆ = 0) ∧ LinearIndependent K S ∧ IsFormalCoordinateSystem z ∧
  (∀ j i, S j (z i) = algebraMap K (MvPowerSeries σ K) (w j i) * z i) ∧
  (∀ b ∈ B, ∃ e : MvPowerSeries σ K, IsUnit e ∧ z b = e * X b) ∧

  IsTangentBasis K B L Z ∧

  (∀ i j, ⁅S i, Z j⁆ = 0) ∧ (∀ i, ∀ D ∈ tangentDerivationSet K B L, ⁅S i, D⁆ ∈ tangentDerivationSet K B L) ∧

  (∀ i j, ⁅S i, Z j - S j⁆ = 0) ∧ (∀ j, IsNilpotent (linearPartMatrix K (Z j - S j))) ∧ (∀ j, IsSemisimplePartDerivation K (Z j) (S j))

def weightOfExponent {m : ℕ} (w : Fin m → σ → K) (a : σ → ℤ) : Fin m → K := fun j => ∑ i, (a i : K) * w j i

def weightKernel {m : ℕ} (w : Fin m → σ → K) : Set (σ → ℤ) := {a | weightOfExponent K w a = 0}

def WeightKernelTrivial {m : ℕ} (w : Fin m → σ → K) : Prop := weightKernel K w = {0}

def IsPrimitiveIntVector (v : σ → ℤ) : Prop := ∀ d : ℤ, (∀ i, d ∣ v i) → IsUnit d

def WeightKernelSpannedBy {m : ℕ} (w : Fin m → σ → K) (v : σ → ℤ) : Prop :=
  v ≠ 0 ∧ IsPrimitiveIntVector v ∧ weightKernel K w = Set.range fun n : ℤ => n • v

def IsOneSigned (v : σ → ℤ) : Prop := (∀ i, 0 ≤ v i) ∨ ∀ i, v i ≤ 0

def coordMonomial (z : σ → MvPowerSeries σ K) (v : σ → ℕ) : MvPowerSeries σ K := ∏ i, z i ^ v i

def coordLaurentMonomial (z : σ → MvPowerSeries σ K) (v : σ → ℤ) : FormalMeromorphic K σ :=
  ∏ i, algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (z i) ^ v i

end JordanR

def KrullClosedAndArtinRees : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] (ι : Type w) [Fintype ι]
    (N : Submodule (MvPowerSeries σ K) (ι → MvPowerSeries σ K)),
    IsAdicClosed K σ (N.restrictScalars K) ∧
    ∃ c : ℕ, ∀ n ≥ c, N ⊓ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n • ⊤) ≤
      IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ (n - c) • N

def JordanChevalleyDecomposition : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (V : Type w) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V],
    (∀ T : Module.End K V, ∃! S : Module.End K V, IsJordanSemisimplePart T S) ∧
    (∀ T S : Module.End K V, IsJordanSemisimplePart T S → ∃ p : Polynomial K, p.coeff 0 = 0 ∧ S = Polynomial.aeval T p) ∧
    (∀ (T S : Module.End K V) (W : Submodule K V) (hT : ∀ v ∈ W, T v ∈ W), IsJordanSemisimplePart T S →
      ∃ hS : ∀ v ∈ W, S v ∈ W, IsJordanSemisimplePart (T.restrict hT) (S.restrict hS) ∧
        IsJordanSemisimplePart (W.mapQ W T hT) (W.mapQ W S hS)) ∧
    (∀ T T' S S' : Module.End K V, Commute T T' → IsJordanSemisimplePart T S → IsJordanSemisimplePart T' S' → IsJordanSemisimplePart (T + T') (S + S')) ∧
    ∀ (A : Type w) [CommRing A] [Algebra K A] [FiniteDimensional K A] (D : Derivation K A A) (S : Module.End K A),
      IsJordanSemisimplePart D.toLinearMap S → ∃ D' : Derivation K A A, D'.toLinearMap = S

def InverseLimitSurjective : Prop :=
  ∀ (K : Type u) [Field K] (V : ℕ → Type w) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, FiniteDimensional K (V n)] (f : ∀ n, V (n + 1) →ₗ[K] V n), (∀ n, Function.Surjective (f n)) →
    ∀ (n : ℕ) (v : V n), ∃ x : ∀ m, V m, (∀ m, f m (x (m + 1)) = x m) ∧ x n = v

def WeakJacobianCriterion : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] (P : Ideal (MvPowerSeries σ K)),
    P.IsPrime → ∀ g ∈ P, (∀ i, MvPowerSeries.pderiv (R := K) i g ∈ P) → ∃ s ∉ P, s * g ∈ P ^ 2

def NotDvdAllPartialDerivatives : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] (f : MvPowerSeries σ K), f ≠ 0 → ¬ IsUnit f →
    ∃ i, ¬ f ∣ MvPowerSeries.pderiv (R := K) i f

def FormalImplicitFunction : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (F : MvPowerSeries (Fin 2) K), constantCoeff F = 0 →
    constantCoeff (MvPowerSeries.pderiv (R := K) 0 F) ≠ 0 →
    ∃! s : PowerSeries K, PowerSeries.constantCoeff s = 0 ∧
      MvPowerSeries.subst (![s, PowerSeries.X] : Fin 2 → MvPowerSeries Unit K) F = 0

def AdicJordanDecompositionOfDerivation : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)),
    (∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), X₀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) →

    ((∃ S N : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
        IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap ∧ ⁅S, N⁆ = 0) ∧
      ∀ S N S' N' : MvPowerSeries σ K →ₗ[K] MvPowerSeries σ K,
        IsAdicJordanDecomposition K X₀.toLinearMap S N → IsAdicJordanDecomposition K X₀.toLinearMap S' N' → S = S' ∧ N = N') ∧
    (∀ S N : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
      IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap →

      (∀ W : Submodule K (MvPowerSeries σ K), IsAdicClosed K σ W → (∀ f ∈ W, X₀ f ∈ W) → ∀ f ∈ W, S f ∈ W) ∧

      (∀ n : ℕ, ∀ Y ∈ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n • ⊤ :
          Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))),
        ⁅X₀, Y⁆ ∈ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n • ⊤ :
          Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)))) ∧
      (∀ n : ℕ, ∃ τX τS τN : Module.End K (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) ⧸
          (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n • ⊤ :
            Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)))),
        InducesOnQuotient K σ _ (fun Y => ⁅X₀, Y⁆) τX ∧ InducesOnQuotient K σ _ (fun Y => ⁅S, Y⁆) τS ∧
        InducesOnQuotient K σ _ (fun Y => ⁅N, Y⁆) τN ∧
        τX = τS + τN ∧ Module.End.IsSemisimple τS ∧ IsNilpotent τN ∧ Commute τS τN) ∧
      (∀ W : Submodule K (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)), IsAdicClosed K σ W →
        (∀ Y ∈ W, ⁅X₀, Y⁆ ∈ W) → ∀ Y ∈ W, ⁅S, Y⁆ ∈ W)) ∧

    (∀ (ι : Type w) [Fintype ι] (S : ι → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (B : Finset σ),
      (∀ j, IsAdicSemisimple K (S j)) → (∀ i j, ⁅S i, S j⁆ = 0) →
      ∃ (z : σ → MvPowerSeries σ K) (w : ι → σ → K), IsFormalCoordinateSystem z ∧
        (∀ j i, S j (z i) = algebraMap K (MvPowerSeries σ K) (w j i) * z i) ∧
        ((∀ j, ∀ b ∈ B, S j (X b) ∈ Ideal.span {(X b : MvPowerSeries σ K)}) →
          ∀ b ∈ B, z b ∈ Ideal.span {(X b : MvPowerSeries σ K)})) ∧

    (IsNilpotent (linearPartMatrix K X₀) → ∀ (n : ℕ)
      (τ : Module.End K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n)),
      InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) X₀ τ → IsNilpotent τ)

def ExistsTorusData : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L → IsSimpleAlongBoundary L → TangentMapsToMaximalIdeal K B L →
    (∃ b : Fin (Fintype.card σ - 1) → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), IsTangentBasis K B L b) ∧
    ∀ b : Fin (Fintype.card σ - 1) → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), IsTangentBasis K B L b →
      ∃ S z Z w, IsTorusData K B L S z Z w ∧
        ∃ cm : Fin (Fintype.card σ - 1) → Fin (Fintype.card σ - 1) → MvPowerSeries σ K,
          (∀ j k, cm j k ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) ∧ ∀ j, Z j = b j + ∑ k, cm j k • b k

def ClosedStableSubspacesTorusStable : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B) S z Z w, IsFoliationGenerator K B L → TangentMapsToMaximalIdeal K B L → IsTorusData K B L S z Z w →
    (∀ W : Submodule K (MvPowerSeries σ K), IsAdicClosed K σ W → (∀ D ∈ tangentDerivationSet K B L, ∀ f ∈ W, D f ∈ W) →
      ∀ j, ∀ f ∈ W, S j f ∈ W) ∧
    (∀ f : MvPowerSeries σ K, IsInvariantPrime K B L f → ∀ j, S j f ∈ Ideal.span {f}) ∧
    ∀ (ι : Type w) [Fintype ι] (W : Submodule K (ι → MvPowerSeries σ K)), IsAdicClosed K σ W →
      (∀ D ∈ tangentDerivationSet K B L, ∀ g ∈ W, (fun k => D (g k)) ∈ W) → ∀ j, ∀ g ∈ W, (fun k => S j (g k)) ∈ W

def ClosedFormFromTorus : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B) S z Z w, IsFoliationGenerator K B L → IsSimpleAlongBoundary L → TangentMapsToMaximalIdeal K B L → IsTorusData K B L S z Z w →

    ((∀ j, S j ∈ tangentDerivationSet K B L) →
      ∃ lam : σ → K, lam ≠ 0 ∧ (∀ mu : σ → K, (∀ j, ∑ i, mu i * w j i = 0) ↔ ∃ a : K, mu = a • lam) ∧
        let η : FrameForm σ (FormalMeromorphic K σ) 1 := ∑ i, algebraMap K (FormalMeromorphic K σ) (lam i) •
          logDifferential (meromorphicLogFrameDerivation K B) (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (z i))
        IsClosedForm (meromorphicLogFrameDerivation K B) η ∧
        ∀ (s : σ → K) (S' : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)), ∑ i, s i * lam i = 1 →
          (∀ i, S' (z i) = algebraMap K (MvPowerSeries σ K) (s i) * z i) →
          ∃ h : S' ∈ coeffFieldLogDerivations K B, L ⟨S', h⟩ ≠ 0 ∧
            η = (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (L ⟨S', h⟩))⁻¹ •
              mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) (logFrameCoeffs K B L)) ∧

    (∀ j, S j ∈ coeffFieldLogDerivations K B) ∧
    ((¬ ∀ j, S j ∈ tangentDerivationSet K B L) → ∃ j, ∃ h : S j ∈ coeffFieldLogDerivations K B, L ⟨S j, h⟩ ≠ 0) ∧
    ∀ j (h : S j ∈ coeffFieldLogDerivations K B), L ⟨S j, h⟩ ≠ 0 →
      IsClosedForm (meromorphicLogFrameDerivation K B) (mapCoeffs (fun a : MvPowerSeries σ K =>
        algebraMap _ (FormalMeromorphic K σ) a / algebraMap _ (FormalMeromorphic K σ) (L ⟨S j, h⟩)) (logFrameCoeffs K B L))

def WeightKernelRankAtMostOne : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B) S z Z w, IsFoliationGenerator K B L → IsSimpleAlongBoundary L → TangentMapsToMaximalIdeal K B L → IsTorusData K B L S z Z w →
    ∃ lam : σ → K, lam ≠ 0 ∧ (∀ mu : σ → K, (∀ j, ∑ i, mu i * w j i = 0) ↔ ∃ a : K, mu = a • lam) ∧
      (∀ a : σ → ℤ, a ∈ weightKernel K w ↔ ∃ c : K, (fun i => (a i : K)) = c • lam) ∧
      (WeightKernelTrivial K w ∨ ∃ v : σ → ℤ, WeightKernelSpannedBy K w v)

def InvariantPrimesAreWeightVectors : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B) S z Z w, IsFoliationGenerator K B L → IsSimpleAlongBoundary L → TangentMapsToMaximalIdeal K B L → IsTorusData K B L S z Z w →

    (∀ j i, ∃ g : MvPowerSeries σ K,
      (∀ a : σ →₀ ℕ, coeff a g ≠ 0 → (fun i' => (a i' : ℤ)) - Pi.single i 1 ∈ weightKernel K w) ∧
      (Z j - S j) (z i) = MvPowerSeries.subst z g) ∧

    (∀ f, IsInvariantPrime K B L f → ∃ (g : MvPowerSeries σ K) (a₀ : σ → ℤ),
      Associated f (MvPowerSeries.subst z g) ∧ ∀ a : σ →₀ ℕ, coeff a g ≠ 0 → (fun i' => (a i' : ℤ)) - a₀ ∈ weightKernel K w) ∧

    ((WeightKernelTrivial K w ∨ ∃ v : σ → ℕ, WeightKernelSpannedBy K w fun i => (v i : ℤ)) →
      ∀ f, IsInvariantPrime K B L f → ∃ i, Associated f (z i)) ∧

    ∀ v : σ → ℤ, WeightKernelSpannedBy K w v → ¬ IsOneSigned v →
      (∀ g : MvPowerSeries σ K, (∀ j, S j g = 0) → ∃ c : K, g = C c) ∧
      ∀ f, IsInvariantPrime K B L f → (∃ i, Associated f (z i)) ∨
        ∃ cc : K, cc ≠ 0 ∧ Associated f (coordMonomial K z (fun i => (v i).toNat) - C cc * coordMonomial K z (fun i => (-v i).toNat))

section StdNormal

variable (K : Type u) [Field K] (β : Type v) [Fintype β] [DecidableEq β] (c : ℕ)

abbrev CoordChange : Type _ := MvPowerSeries (β ⊕ Fin c) K ≃ₐ[K] MvPowerSeries (β ⊕ Fin c) K

variable {K β c}

def unitVecSubExponent (y : Fin c) (mu : β → ℕ) : β ⊕ Fin c → ℤ :=
  Sum.elim (fun b => -(mu b : ℤ)) (fun t => if t = y then 1 else 0)

def boundaryMonomial (z : β ⊕ Fin c → MvPowerSeries (β ⊕ Fin c) K) (mu : β → ℕ) : MvPowerSeries (β ⊕ Fin c) K :=
  ∏ b, z (Sum.inl b) ^ mu b

end StdNormal

def SumDlogFormOfTrivialKernel : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (β : Type v) [Fintype β] [DecidableEq β] (c : ℕ)
    (L : CoeffFieldLogForms K (standardBoundary β c)) S z Z w, IsFoliationGenerator K (standardBoundary β c) L → IsSimpleAlongBoundary L → TangentMapsToMaximalIdeal K (standardBoundary β c) L → c ≤ 1 →
    IsTorusData K (standardBoundary β c) L S z Z w → WeightKernelTrivial K w →
    (∀ j, Z j = S j) ∧ (∀ j, S j ∈ tangentDerivationSet K (standardBoundary β c) L) ∧
    (∃ (φ : CoordChange K β c) (lam : β ⊕ Fin c → K), (∀ i, φ (X i) = z i) ∧ HasSumDlogNormalForm K L φ lam) ∧
    (∀ f, IsInvariantPrime K (standardBoundary β c) L f → ∃ i, Associated f (z i)) ∧
    ∀ f g, IsInvariantPrime K (standardBoundary β c) L f → ¬ IsBoundaryComponent K (standardBoundary β c) f → IsInvariantPrime K (standardBoundary β c) L g →
      ¬ IsBoundaryComponent K (standardBoundary β c) g → Associated f g

def NormalFormOfOneSignedKernel : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (β : Type v) [Fintype β] [DecidableEq β] (c : ℕ)
    (L : CoeffFieldLogForms K (standardBoundary β c)) S z Z w, IsFoliationGenerator K (standardBoundary β c) L → IsSimpleAlongBoundary L → TangentMapsToMaximalIdeal K (standardBoundary β c) L → c ≤ 1 →
    IsTorusData K (standardBoundary β c) L S z Z w →
    ∀ v : β ⊕ Fin c → ℕ, WeightKernelSpannedBy K w (fun i => (v i : ℤ)) →

    (∀ j i, ∃ G : PowerSeries K, PowerSeries.constantCoeff G = 0 ∧
      (Z j - S j) (z i) = z i * PowerSeries.subst (coordMonomial K z v) G) ∧

    (∀ f, IsInvariantPrime K (standardBoundary β c) L f → ∃ i, Associated f (z i)) ∧

    (∃ (lam : β ⊕ Fin c → K) (m : ℕ) (p : PowerSeries K),
      let ψ : FormalMeromorphic K (β ⊕ Fin c) :=
        algebraMap (MvPowerSeries (β ⊕ Fin c) K) (FormalMeromorphic K (β ⊕ Fin c)) (PowerSeries.subst (coordMonomial K z v) p) /
          algebraMap (MvPowerSeries (β ⊕ Fin c) K) (FormalMeromorphic K (β ⊕ Fin c)) (coordMonomial K z v) ^ m
      let η : FrameForm (β ⊕ Fin c) (FormalMeromorphic K (β ⊕ Fin c)) 1 :=
        (∑ i, algebraMap K (FormalMeromorphic K (β ⊕ Fin c)) (lam i) •
          logDifferential (meromorphicLogFrameDerivation K (standardBoundary β c)) (algebraMap (MvPowerSeries (β ⊕ Fin c) K) (FormalMeromorphic K (β ⊕ Fin c)) (z i))) +
          differential (meromorphicLogFrameDerivation K (standardBoundary β c)) ψ
      IsClosedForm (meromorphicLogFrameDerivation K (standardBoundary β c)) η ∧ ∃ g : FormalMeromorphic K (β ⊕ Fin c), g ≠ 0 ∧
        η = g • mapCoeffs (algebraMap (MvPowerSeries (β ⊕ Fin c) K) (FormalMeromorphic K (β ⊕ Fin c))) (logFrameCoeffs K (standardBoundary β c) L)) ∧

    ∃ (φ : CoordChange K β c) (i₀ : β ⊕ Fin c) (q : PowerSeries K), PowerSeries.constantCoeff q = 1 ∧
      φ (X i₀) = z i₀ * PowerSeries.subst (coordMonomial K z v) q ∧ (∀ i, i ≠ i₀ → φ (X i) = z i) ∧
      ((∃ lam, HasSumDlogNormalForm K L φ lam) ∨ ∃ n lam, HasDInvMonomialNormalForm K L φ n lam)

def NormalFormOfMixedKernel : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (β : Type v) [Fintype β] [DecidableEq β] (c : ℕ)
    (L : CoeffFieldLogForms K (standardBoundary β c)) S z Z w, IsFoliationGenerator K (standardBoundary β c) L → IsSimpleAlongBoundary L → TangentMapsToMaximalIdeal K (standardBoundary β c) L → c ≤ 1 →
    IsTorusData K (standardBoundary β c) L S z Z w →
    ∀ v : β ⊕ Fin c → ℤ, WeightKernelSpannedBy K w v → ¬ IsOneSigned v →

    (∀ j (b : β), (Z j - S j) (z (Sum.inl b)) = 0) ∧

    ((c = 0 ∨ ∀ j (t : Fin c), (Z j - S j) (z (Sum.inr t)) = 0) →
      (∃ (φ : CoordChange K β c) (lam : β ⊕ Fin c → K), (∀ i, φ (X i) = z i) ∧ HasSumDlogNormalForm K L φ lam ∧
        ∃ a : K, a ≠ 0 ∧ lam = a • fun i => (v i : K)) ∧
      coordLaurentMonomial K z v ∈ firstIntegrals L ∧ coordLaurentMonomial K z v ∉ Set.range (algebraMap K (FormalMeromorphic K (β ⊕ Fin c)))) ∧

    (¬ (c = 0 ∨ ∀ j (t : Fin c), (Z j - S j) (z (Sum.inr t)) = 0) →
      c = 1 ∧ ∃ (y : Fin c) (mu : β → ℕ), mu ≠ 0 ∧ (v = unitVecSubExponent y mu ∨ v = -unitVecSubExponent y mu) ∧
        (∃ cj : Fin (Fintype.card (β ⊕ Fin c) - 1) → K, cj ≠ 0 ∧ ∀ j i,
          (Z j - S j) (z i) = if i = Sum.inr y then algebraMap K _ (cj j) * boundaryMonomial z mu else 0) ∧
        (∀ f, IsInvariantPrime K (standardBoundary β c) L f → IsBoundaryComponent K (standardBoundary β c) f) ∧
        ∃ (φ : CoordChange K β c) (lam : β → K), (∀ i, φ (X i) = z i) ∧ HasDRatioNormalForm K L φ y mu lam)

def NormalFormWithTwoFreeVariables : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (β : Type v) [Fintype β] [DecidableEq β] (c : ℕ)
    (L : CoeffFieldLogForms K (standardBoundary β c)) S z Z w, IsFoliationGenerator K (standardBoundary β c) L → IsSimpleAlongBoundary L → TangentMapsToMaximalIdeal K (standardBoundary β c) L → c = 2 →
    IsTorusData K (standardBoundary β c) L S z Z w →
    ∃ (u u' : Fin c) (ev : K), u ≠ u' ∧ ev ≠ 0 ∧

      (∃ α : Fin (Fintype.card (β ⊕ Fin c) - 1) → K,
        ∀ i, ∑ j, α j * w j i = if i = Sum.inr u then ev else 0) ∧

      (∀ a ∈ weightKernel K w, a (Sum.inr u) = 0) ∧ IsInvariantPrime K (standardBoundary β c) L (z (Sum.inr u)) ∧
      (∀ f, IsInvariantPrime K (standardBoundary β c) L f → Associated f (z (Sum.inr u)) ∨
        ∃ g : MvPowerSeries (β ⊕ Fin c) K, (∀ a : β ⊕ Fin c →₀ ℕ, coeff a g ≠ 0 → a (Sum.inr u) = 0) ∧
          Associated f (MvPowerSeries.subst z g)) ∧

      (∀ g : MvPowerSeries (β ⊕ Fin c) K, (∀ a : β ⊕ Fin c →₀ ℕ, coeff a g ≠ 0 → a (Sum.inr u) = 0) →
        IsInvariantPrime K (standardBoundary β c) L (MvPowerSeries.subst z g) → IsBoundaryComponent K (standardBoundary β c) (MvPowerSeries.subst z g)) ∧

      ∃ mu : β → ℕ, mu ≠ 0 ∧ (WeightKernelSpannedBy K w (unitVecSubExponent u' mu) ∨ WeightKernelSpannedBy K w (-unitVecSubExponent u' mu)) ∧
        (∃ cj : Fin (Fintype.card (β ⊕ Fin c) - 1) → K, cj ≠ 0 ∧ ∀ j i,
          (Z j - S j) (z i) = if i = Sum.inr u' then algebraMap K _ (cj j) * boundaryMonomial z mu else 0) ∧
        ∃ (φ : CoordChange K β c) (lam : β → K) (lamu : K), (∀ i, φ (X i) = z i) ∧ HasDRatioDlogNormalForm K L φ u u' mu lam lamu

end
end Foliation.CodimOne.ClosedForms
