import Mathlib
import Foliation.CodimOne.PowerSeries.LogFormsAndFrames
import Foliation.Statement.SimpleSingularities

universe u v w u'

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

def MvPowerSeriesIsRegularLocal : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ],
    IsRegularLocalRing (MvPowerSeries σ K) ∧ ringKrullDim (MvPowerSeries σ K) = Fintype.card σ

def MvPowerSeriesIsUFD : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ], UniqueFactorizationMonoid (MvPowerSeries σ K)

def DerivationsFreeOnPartials : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)),
    ∃! c : σ → MvPowerSeries σ K, D = ∑ j, c j • MvPowerSeries.pderiv (R := K) j

def DerivationMapsPowSuccToPow : Prop :=
  ∀ (k : Type u) [CommRing k] (O : Type v) [CommRing O] [Algebra k O] (D : Derivation k O O) (I : Ideal O)
    (n : ℕ) (f : O), f ∈ I ^ (n + 1) → D f ∈ I ^ n

def FracDerivationExtendsUniquely : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type v) [CommRing A] [IsDomain A] [Algebra k A] (D : Derivation k A A),
    (∀ a : A, fractionRingDerivation D (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (D a)) ∧
    (∀ D' : Derivation k (FractionRing A) (FractionRing A),
      (∀ a : A, D' (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (D a)) → D' = fractionRingDerivation D) ∧
    ∀ E : Derivation k A A, fractionRingDerivation ⁅D, E⁆ = ⁅fractionRingDerivation D, fractionRingDerivation E⁆

def LogFrameCommutes : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [DecidableEq σ] (B : Finset σ) (i j : σ),
    ⁅logFrameDerivation K B i, logFrameDerivation K B j⁆ = 0 ∧ ⁅meromorphicLogFrameDerivation K B i, meromorphicLogFrameDerivation K B j⁆ = 0

def LogFrameDualBasis : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ) (j : σ),
    coeffFieldLogFrameComponents K B (logFrameDerivation K B j) = Pi.single j 1 ∧
    (j ∈ B → logDifferential (meromorphicLogFrameDerivation K B) (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X j)) = ofCoeffs (Pi.single j 1)) ∧
    (j ∉ B → differential (meromorphicLogFrameDerivation K B) (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X j)) = ofCoeffs (Pi.single j 1))

def CoordSystemIffJacobianInvertible : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (z' : σ → MvPowerSeries σ K),
    IsFormalCoordinateSystem z' ↔ (∀ j, constantCoeff (z' j) = 0) ∧
      IsUnit (Matrix.of fun i j => constantCoeff (MvPowerSeries.pderiv (R := K) j (z' i))).det

def CoordSubstIsAutomorphism : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] (z' : σ → MvPowerSeries σ K), IsFormalCoordinateSystem z' →
    ∃ e : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K,
      (∀ f, e f = MvPowerSeries.subst z' f) ∧ ∀ j, e (X j) = z' j

def AlgHomIsSubstOfImages : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) (τ : Type w) [Fintype σ]
    (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K),
    (∀ i, constantCoeff (φ (X i)) = 0) ∧ ∀ f, φ f = MvPowerSeries.subst (fun i => φ (X i)) f

def PartialDerivChainRule : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) (τ : Type w) [Fintype σ] (a : σ → MvPowerSeries τ K),
    (∀ i, constantCoeff (a i) = 0) → ∀ (f : MvPowerSeries σ K) (j : τ),
      MvPowerSeries.pderiv (R := K) j (MvPowerSeries.subst a f) = ∑ i, MvPowerSeries.subst a (MvPowerSeries.pderiv (R := K) i f) * MvPowerSeries.pderiv (R := K) j (a i)

def CoordSystemDualDerivations : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (z' : σ → MvPowerSeries σ K),
    IsFormalCoordinateSystem z' →
    ∃ δ : σ → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
      (∀ i j, δ i (z' j) = if i = j then 1 else 0) ∧
      ∀ D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), D = ∑ j, D (z' j) • δ j

def MvPowerSeriesSumVariablesSplit : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) (τ : Type w) [Fintype σ] [Fintype τ],
    ∃ e : MvPowerSeries (σ ⊕ τ) K ≃ₐ[K] MvPowerSeries τ (MvPowerSeries σ K),
      (∀ f, e f = splitVariables f) ∧ (∀ s, e (X (Sum.inl s)) = MvPowerSeries.C (X s)) ∧
      (∀ t, e (X (Sum.inr t)) = X t) ∧
      ∀ t f, e (MvPowerSeries.pderiv (R := K) (Sum.inr t) f) = MvPowerSeries.pderiv (R := MvPowerSeries σ K) t (e f)

def FormOperationsPreserveAlternating : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A] (σ : Type w) [Fintype σ] [DecidableEq σ]
    (δ : σ → Derivation k A A),
    (∀ (p : ℕ) (ω : FrameForm σ A p), IsAlternating ω → IsAlternating (exteriorDeriv δ ω)) ∧
    (∀ (p q : ℕ) (ω : FrameForm σ A p) (η : FrameForm σ A q), IsAlternating ω → IsAlternating η → IsAlternating (wedge ω η)) ∧
    (∀ (p : ℕ) (v : σ → A) (ω : FrameForm σ A (p + 1)), IsAlternating ω → IsAlternating (interiorProduct v ω)) ∧
    ∀ (τ : Type w) (A' : Type v) [CommRing A'] (f : A →+* A') (M : σ → τ → A') (p : ℕ) (ω : FrameForm σ A p),
      IsAlternating ω → IsAlternating (pullbackByMatrix f M ω)

def ExteriorDerivSqEqZero : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A] (σ : Type w) [Fintype σ] [DecidableEq σ]
    (δ : σ → Derivation k A A), (∀ i j, ⁅δ i, δ j⁆ = 0) →
    ∀ (p : ℕ) (ω : FrameForm σ A p), exteriorDeriv δ (exteriorDeriv δ ω) = 0

def ExteriorDerivLeibniz : Prop :=
  ∀ (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A] (σ : Type w) [Fintype σ] [DecidableEq σ]
    (δ : σ → Derivation k A A),
    (∀ (p : ℕ) (a : A) (ω : FrameForm σ A p),
      exteriorDeriv δ (a • ω) = castForm (by omega) (wedge (differential δ a) ω) + a • exteriorDeriv δ ω) ∧
    ∀ (p q : ℕ) (ω : FrameForm σ A p) (η : FrameForm σ A q), IsAlternating ω → IsAlternating η →
      exteriorDeriv δ (wedge ω η) = castForm (by omega) (wedge (exteriorDeriv δ ω) η) +
        (-1 : A) ^ p • castForm (by omega) (wedge ω (exteriorDeriv δ η))

def DlogMulEqAdd : Prop :=
  ∀ (k : Type u) [CommRing k] (F : Type v) [Field F] [Algebra k F] (σ : Type w) [Fintype σ] [DecidableEq σ]
    (δ : σ → Derivation k F F) (f g : F), f ≠ 0 → g ≠ 0 →
    logDifferential δ (f * g) = logDifferential δ f + logDifferential δ g ∧ logDifferential δ f = f⁻¹ • differential δ f

def CoeffFamilyAlternatingMapEquiv : Prop :=
  ∀ (A : Type u) [CommRing A] (σ : Type v) [Fintype σ] [DecidableEq σ] (p : ℕ),
    (∀ (ω : FrameForm σ A p) (J : Fin p → σ), evalForm ω (fun i => Pi.single (J i) 1) = ω J) ∧
    (∀ ω : FrameForm σ A p, IsAlternating ω → ∃ Φ : (σ → A) [⋀^Fin p]→ₗ[A] A, ∀ v, Φ v = evalForm ω v) ∧
    ∀ Φ : (σ → A) [⋀^Fin p]→ₗ[A] A,
      IsAlternating (fun J : Fin p → σ => Φ fun i => Pi.single (J i) 1) ∧
        ∀ v, evalForm (fun J : Fin p → σ => Φ fun i => Pi.single (J i) 1) v = Φ v

def LogDerivationsLieClosed : Prop :=
  ∀ (k : Type u) [Field k] (O : Type v) [CommRing O] [Algebra k O] (ι : Type w) (x : ι → O)
    (V V' : Derivation k O O), V ∈ logDerivations k O x → V' ∈ logDerivations k O x → ⁅V, V'⁆ ∈ logDerivations k O x

def LogDerivationsFreeOnFrame : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ),
    (∀ j, logFrameDerivation K B j ∈ coeffFieldLogDerivations K B) ∧
    (∀ D ∈ coeffFieldLogDerivations K B, ∃! c : σ → MvPowerSeries σ K, D = ∑ j, c j • logFrameDerivation K B j) ∧
    ∀ D ∈ coeffFieldLogDerivations K B, ∀ j,
      coeffFieldLogFrameComponents K B D j ∈ Set.range (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ))

def LogFormsEqCoeffFamilies : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ),
    (∀ L : CoeffFieldLogForms K B, ∃! ω : FrameForm σ (MvPowerSeries σ K) 1, ∀ D : coeffFieldLogDerivations K B,
      algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (L D) =
        pairing (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω) (coeffFieldLogFrameComponents K B D.1)) ∧
    ∀ ω : FrameForm σ (MvPowerSeries σ K) 1, ∃ L : CoeffFieldLogForms K B, ∀ D : coeffFieldLogDerivations K B,
      algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (L D) =
        pairing (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω) (coeffFieldLogFrameComponents K B D.1)

def LogFormIffValuesOnLogDerivations : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ) (p : ℕ)
    (ω : FrameForm σ (FormalMeromorphic K σ) p), IsAlternating ω →
    ((∃ ω' : FrameForm σ (MvPowerSeries σ K) p, ω = mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω') ↔
      ∀ D : Fin p → coeffFieldLogDerivations K B, evalForm ω (fun i => coeffFieldLogFrameComponents K B (D i).1) ∈
        Set.range (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)))

def FormInvariantsFromCoeffFamily : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (ω : FrameForm σ (MvPowerSeries σ K) 1) (L : CoeffFieldLogForms K B),
    (∀ D : coeffFieldLogDerivations K B, algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (L D) =
        pairing (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω) (coeffFieldLogFrameComponents K B D.1)) →
    valueIdeal L = coeffIdeal ω ∧ differentialValueIdeal L = coeffIdeal (exteriorDeriv (logFrameDerivation K B) ω) ∧
    (∀ f : MvPowerSeries σ K, IsInvariantElement L f ↔
      ∀ c : σ → MvPowerSeries σ K, pairing ω c = 0 → (∑ j, c j • logFrameDerivation K B j) f ∈ Ideal.span {f}) ∧
    firstIntegrals L =
      {a | wedge (differential (meromorphicLogFrameDerivation K B) a) (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω) = 0}

def CartanFormulas : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ) (ω : FrameForm σ (FormalMeromorphic K σ) 1)
    (D E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)),
    evalForm (exteriorDeriv (meromorphicLogFrameDerivation K B) ω) ![coeffFieldLogFrameComponents K B D, coeffFieldLogFrameComponents K B E] =
        fractionRingDerivation D (pairing ω (coeffFieldLogFrameComponents K B E)) - fractionRingDerivation E (pairing ω (coeffFieldLogFrameComponents K B D)) - pairing ω (coeffFieldLogFrameComponents K B ⁅D, E⁆) ∧
    pairing (lieDerivative (meromorphicLogFrameDerivation K B) (coeffFieldLogFrameComponents K B D) ω) (coeffFieldLogFrameComponents K B E) =
           fractionRingDerivation D (pairing ω (coeffFieldLogFrameComponents K B E)) - pairing ω (coeffFieldLogFrameComponents K B ⁅D, E⁆) ∧
    ∀ a : FormalMeromorphic K σ, pairing (differential (meromorphicLogFrameDerivation K B) a) (coeffFieldLogFrameComponents K B D) = fractionRingDerivation D a

def IntegrableIffCartanIdentity : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ) (ω : FrameForm σ (FormalMeromorphic K σ) 1),
    IsIntegrableForm (meromorphicLogFrameDerivation K B) ω ↔
      ∀ D E G : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
        let ev := fun H : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) => pairing ω (coeffFieldLogFrameComponents K B H)
        let dω := fun H H' : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) =>
          fractionRingDerivation H (ev H') - fractionRingDerivation H' (ev H) - ev ⁅H, H'⁆
        ev D * dω E G - ev E * dω D G + ev G * dω D E = 0

def LogFrameDzFrameChange : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ) (p q : ℕ)
    (ω : FrameForm σ (FormalMeromorphic K σ) p) (η : FrameForm σ (FormalMeromorphic K σ) q),
    coordFrameToLogFrame K B (logFrameToCoordFrame K B ω) = ω ∧ logFrameToCoordFrame K B (coordFrameToLogFrame K B ω) = ω ∧
    (IsAlternating ω → exteriorDeriv (meromorphicLogFrameDerivation K ∅) (logFrameToCoordFrame K B ω) = logFrameToCoordFrame K B (exteriorDeriv (meromorphicLogFrameDerivation K B) ω)) ∧
    wedge (logFrameToCoordFrame K B ω) (logFrameToCoordFrame K B η) = logFrameToCoordFrame K B (wedge ω η)

def PullbackCommutesWithDeriv : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) (τ : Type w) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (B : Finset σ) (B' : Finset τ) (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K),
    (∀ i ∈ B, φ (X i) ≠ 0) →
    (∀ f : MvPowerSeries σ K, coeffFieldPullback K B B' φ (differential (logFrameDerivation K B) f) =
      differential (meromorphicLogFrameDerivation K B') (algebraMap (MvPowerSeries τ K) (FormalMeromorphic K τ) (φ f))) ∧
    (∀ (p : ℕ) (ω : FrameForm σ (MvPowerSeries σ K) p), IsAlternating ω →
      exteriorDeriv (meromorphicLogFrameDerivation K B') (coeffFieldPullback K B B' φ ω) = coeffFieldPullback K B B' φ (exteriorDeriv (logFrameDerivation K B) ω)) ∧
    ∀ (p q : ℕ) (ω : FrameForm σ (MvPowerSeries σ K) p) (η : FrameForm σ (MvPowerSeries σ K) q),
      coeffFieldPullback K B B' φ (wedge ω η) = wedge (coeffFieldPullback K B B' φ ω) (coeffFieldPullback K B B' φ η)

def PullbackPreservesLogForms : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) (τ : Type w) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (B : Finset σ) (B' : Finset τ) (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K),
    (∀ i ∈ B, ∃ (e : MvPowerSeries τ K) (n : τ →₀ ℕ), IsUnit e ∧ (∀ j ∈ n.support, j ∈ B') ∧
      φ (X i) = e * monomial n 1) →
    ∀ (p : ℕ) (ω : FrameForm σ (MvPowerSeries σ K) p), ∃ ω' : FrameForm τ (MvPowerSeries τ K) p,
      coeffFieldPullback K B B' φ ω = mapCoeffs (algebraMap (MvPowerSeries τ K) (FormalMeromorphic K τ)) ω'

def MeromorphicPullbackCommutesWithDeriv : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) (τ : Type w) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (B : Finset σ) (B' : Finset τ) (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K) (hφ : Function.Injective φ),
    (∀ a : MvPowerSeries σ K, coeffFieldMeromorphicMap K φ hφ (algebraMap _ (FormalMeromorphic K σ) a) = algebraMap _ (FormalMeromorphic K τ) (φ a)) ∧
    (∀ (p : ℕ) (ω : FrameForm σ (MvPowerSeries σ K) p),
      coeffFieldMeromorphicPullback K B B' φ hφ (mapCoeffs (algebraMap _ (FormalMeromorphic K σ)) ω) = coeffFieldPullback K B B' φ ω) ∧
    (∀ (p : ℕ) (ω : FrameForm σ (FormalMeromorphic K σ) p), IsAlternating ω →
      exteriorDeriv (meromorphicLogFrameDerivation K B') (coeffFieldMeromorphicPullback K B B' φ hφ ω) =
        coeffFieldMeromorphicPullback K B B' φ hφ (exteriorDeriv (meromorphicLogFrameDerivation K B) ω)) ∧
    ∀ (p q : ℕ) (ω : FrameForm σ (FormalMeromorphic K σ) p) (η : FrameForm σ (FormalMeromorphic K σ) q),
      coeffFieldMeromorphicPullback K B B' φ hφ (wedge ω η) =
        wedge (coeffFieldMeromorphicPullback K B B' φ hφ ω) (coeffFieldMeromorphicPullback K B B' φ hφ η)

def PullbackFunctorial : Prop :=
  ∀ (K : Type u) [Field K] (σ τ ρ : Type v) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype ρ] [DecidableEq ρ] (B : Finset σ) (B' : Finset τ) (B'' : Finset ρ)
    (φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K) (ψ : MvPowerSeries τ K →ₐ[K] MvPowerSeries ρ K)
    (hψ : Function.Injective ψ) (p : ℕ) (ω : FrameForm σ (MvPowerSeries σ K) p),
    coeffFieldPullback K B B'' (ψ.comp φ) ω = coeffFieldMeromorphicPullback K B' B'' ψ hψ (coeffFieldPullback K B B' φ ω) ∧
    coeffFieldPullback K B B (AlgHom.id K (MvPowerSeries σ K)) ω = mapCoeffs (algebraMap _ (FormalMeromorphic K σ)) ω

def KaehlerFormPullbackCoeffs : Prop :=
  ∀ (k : Type u) [Field k] (K' : Type v) [Field K'] [Algebra k K'] (A : Type v) [CommRing A] [Algebra A K']
    [IsFractionRing A K'] (σ : Type w) [Fintype σ] [DecidableEq σ] (ι : A →+* MvPowerSeries σ k)
    (ιK : K' →+* FormalMeromorphic k σ) (hk : ∀ c : k, ιK (algebraMap k K' c) = algebraMap k (FormalMeromorphic k σ) c),
    (∀ a : A, ιK (algebraMap A K' a) = algebraMap _ (FormalMeromorphic k σ) (ι a)) →
    (∀ (a : K') (j : σ),
      formalKaehlerPullback ιK hk (KaehlerDifferential.D k K' a) (fun _ => j) = meromorphicLogFrameDerivation k ∅ j (ιK a)) ∧
    letI : Algebra K' (FormalMeromorphic k σ) := ιK.toAlgebra
    ∀ φ : σ → (Ω[K'⁄k] →ₗ[K'] FormalMeromorphic k σ),
      (∀ (j : σ) (a : A), φ j (KaehlerDifferential.D k K' (algebraMap A K' a)) =
        algebraMap _ (FormalMeromorphic k σ) (MvPowerSeries.pderiv (R := k) j (ι a))) →
      ∀ (j : σ) (ω : Ω[K'⁄k]), φ j ω = formalKaehlerPullback ιK hk ω (fun _ => j)

def IntegrableFormPullbackIntegrable : Prop :=
  ∀ (k : Type u) [Field k] (K' : Type v) [Field K'] [Algebra k K'] (σ : Type w) [Fintype σ] [DecidableEq σ]
    (ιK : K' →+* FormalMeromorphic k σ) (hk : ∀ c : k, ιK (algebraMap k K' c) = algebraMap k (FormalMeromorphic k σ) c)
    (ω₀ : Ω[K'⁄k]), Statement.IsIntegrableForm ω₀ → IsIntegrableForm (meromorphicLogFrameDerivation k ∅) (formalKaehlerPullback ιK hk ω₀)

def MeromorphicConstantsAndExactDlogUnits : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ],
    (∀ a : FormalMeromorphic K σ, differential (meromorphicLogFrameDerivation K ∅) a = 0 ↔ a ∈ Set.range (algebraMap K (FormalMeromorphic K σ))) ∧
    (∀ a : FormalMeromorphic K σ, IsAlgebraic K a → a ∈ Set.range (algebraMap K (FormalMeromorphic K σ))) ∧
    ∀ e : (MvPowerSeries σ K)ˣ, ∃ g : MvPowerSeries σ K,
      mapCoeffs (algebraMap _ (FormalMeromorphic K σ)) (differential (logFrameDerivation K ∅) g) =
        logDifferential (meromorphicLogFrameDerivation K ∅) (algebraMap _ (FormalMeromorphic K σ) (e : MvPowerSeries σ K))

def DlogPrimesIndependentModExact : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (n : ℕ)
    (f : Fin n → MvPowerSeries σ K) (lam : Fin n → K) (ψ : FormalMeromorphic K σ),
    (∀ i, Prime (f i)) → (∀ i j, i ≠ j → ¬ Associated (f i) (f j)) →
    ∑ i, algebraMap K (FormalMeromorphic K σ) (lam i) • logDifferential (meromorphicLogFrameDerivation K ∅) (algebraMap _ (FormalMeromorphic K σ) (f i)) =
      differential (meromorphicLogFrameDerivation K ∅) ψ →
    ∀ i, lam i = 0

def SaturatedFormGenerator : Prop :=
  ∀ (k : Type u) [Field k] (O : Type v) [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O] [Algebra k O]
    (ι : Type w) (x : ι → O) [Module.Free O (logDerivations k O x)] [Module.Finite O (logDerivations k O x)]
    (K : Type u') [Field K] [Algebra k K] (ιK : K →+* FractionRing O)
    (hk : ∀ c : k, ιK (algebraMap k K c) = algebraMap k (FractionRing O) c) (ω₀ : Ω[K⁄k]),
    (∃ V : logDerivations k O x, kaehlerFormApply ιK hk ω₀ V.1 ≠ 0) →
    (∃ ω : LogForms k O x, IsSaturatedGenerator ιK hk ω₀ ω) ∧
    (∀ ω ω' : LogForms k O x, IsSaturatedGenerator ιK hk ω₀ ω → IsSaturatedGenerator ιK hk ω₀ ω' →
      ∃ e : Oˣ, ω' = (e : O) • ω) ∧
    ∀ ω : LogForms k O x, IsSaturatedGenerator ιK hk ω₀ ω → ∀ g : O, (∀ V, g ∣ ω V) → IsUnit g

def SaturatedFormAlgebraicBaseChange : Prop :=
  ∀ (k : Type u) [Field k] (O : Type v) [CommRing O] [IsDomain O] [Algebra k O] (ι : Type w) (x : ι → O)
    (K K' : Type u') [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    (ιK : K →+* FractionRing O) (hk : ∀ c : k, ιK (algebraMap k K c) = algebraMap k (FractionRing O) c)
    (ιK' : K' →+* FractionRing O) (hk' : ∀ c : k, ιK' (algebraMap k K' c) = algebraMap k (FractionRing O) c),
    (∀ a : K, ιK' (algebraMap K K' a) = ιK a) → ∀ ω₀ : Ω[K⁄k],
    (∀ V : Derivation k O O, kaehlerFormApply ιK' hk' (KaehlerDifferential.map k k K K' ω₀) V = kaehlerFormApply ιK hk ω₀ V) ∧
    ∀ ω : LogForms k O x,
      (IsSaturatedGenerator ιK' hk' (KaehlerDifferential.map k k K K' ω₀) ω ↔ IsSaturatedGenerator ιK hk ω₀ ω)

def FormClassesUnitMultipleInvariant : Prop :=
  ∀ (k : Type u) [Field k] (O : Type v) [CommRing O] [IsLocalRing O] [Algebra k O] (ι : Type w) [Fintype ι]
    (x : ι → O) (ω : LogForms k O x) (e : Oˣ),
    valueIdeal ((e : O) • ω) = valueIdeal ω ∧
    valueIdeal ((e : O) • ω) ⊔ differentialValueIdeal ((e : O) • ω) = valueIdeal ω ⊔ differentialValueIdeal ω ∧
    (IsNonvanishing ((e : O) • ω) ↔ IsNonvanishing ω) ∧ (IsSingularUnitDifferential ((e : O) • ω) ↔ IsSingularUnitDifferential ω) ∧ (IsSimpleAlongBoundary ((e : O) • ω) ↔ IsSimpleAlongBoundary ω)

def FormClassesFlatBaseChange : Prop :=
  ∀ (k : Type u) [Field k] (O : Type v) (O' : Type w) [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    [Algebra k O] [Algebra k O'] [Algebra O O'] [IsScalarTower k O O'] [IsLocalHom (algebraMap O O')]
    [Module.FaithfullyFlat O O'] (ι : Type u') [Fintype ι] (x : ι → O) (x' : ι → O') (un : ι → O'ˣ),
    (∀ i, x' i = (un i : O') * algebraMap O O' (x i)) →
    ∀ (ω : LogForms k O x) (ω' : LogForms k O' x'),
    (∀ V : logDerivations k O x, ∃ W : logDerivations k O' x', IsDerivationExtension (algebraMap O O') V.1 W.1) →
    Submodule.span O' {W : logDerivations k O' x' | ∃ V : logDerivations k O x, IsDerivationExtension (algebraMap O O') V.1 W.1} = ⊤ →
    (∀ (V : logDerivations k O x) (W : logDerivations k O' x'), IsDerivationExtension (algebraMap O O') V.1 W.1 →
      ω' W = algebraMap O O' (ω V)) →
    valueIdeal ω' = (valueIdeal ω).map (algebraMap O O') ∧ differentialValueIdeal ω' = (differentialValueIdeal ω).map (algebraMap O O') ∧
    (IsNonvanishing ω' ↔ IsNonvanishing ω) ∧ (IsSingularUnitDifferential ω' ↔ IsSingularUnitDifferential ω) ∧ (IsSimpleAlongBoundary ω' ↔ IsSimpleAlongBoundary ω)

def CoeffwiseDerivationProperties : Prop :=
  (∀ (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A] (σ : Type w) (D : Derivation k A A),
    (∀ (f : MvPowerSeries σ A) (n : σ →₀ ℕ), coeff n (coeffwiseDerivation D f) = D (coeff n f)) ∧
    (∀ i : σ, coeffwiseDerivation D (X i : MvPowerSeries σ A) = 0) ∧
    (∀ a : A, coeffwiseDerivation D (MvPowerSeries.C a : MvPowerSeries σ A) = MvPowerSeries.C (D a)) ∧
    ∀ E : Derivation k A A, coeffwiseDerivation (σ := σ) ⁅D, E⁆ = ⁅coeffwiseDerivation (σ := σ) D, coeffwiseDerivation (σ := σ) E⁆) ∧
  ∀ (k : Type u) [Field k] (K : Type v) [Field K] [Algebra k K] (σ : Type w) [DecidableEq σ] (B : Finset σ)
    (D : Derivation k K K) (j : σ),
    ⁅coeffwiseDerivation (σ := σ) D, (logFrameDerivation K B j).restrictScalars k⁆ = 0 ∧
    ⁅fractionRingDerivation (coeffwiseDerivation (σ := σ) D), (meromorphicLogFrameDerivation K B j).restrictScalars k⁆ = 0

def TranscendenceBasisDualDerivations : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (K : Type v) [Field K] [Algebra k K] (τ : Type w) [Fintype τ],
    (∀ t : τ → K, IsTranscendenceBasis k t → ∃ cf : TranscendenceFrame k K τ, cf.transcendenceBasis = t) ∧
    ∀ cf : TranscendenceFrame k K τ,
      (∀ s r, ⁅cf.dualDerivation s, cf.dualDerivation r⁆ = 0) ∧ ∀ E : Derivation k K K, E = ∑ s, E (cf.transcendenceBasis s) • cf.dualDerivation s

def AbsoluteLogFrameCommutes : Prop :=
  ∀ (k : Type u) [Field k] (K : Type v) [Field K] [Algebra k K] (σ τ : Type w) [DecidableEq σ] (B : Finset σ)
    (cf : TranscendenceFrame k K τ), (∀ s r, ⁅cf.dualDerivation s, cf.dualDerivation r⁆ = 0) → ∀ a b : σ ⊕ τ,
    ⁅baseFieldLogFrame k K B cf a, baseFieldLogFrame k K B cf b⁆ = 0 ∧ ⁅baseFieldMeromorphicLogFrame k K B cf a, baseFieldMeromorphicLogFrame k K B cf b⁆ = 0

def AbsoluteLogFrameDualBasis : Prop :=
  ∀ (k : Type u) [Field k] (K : Type v) [Field K] [Algebra k K] (σ τ : Type w) [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (B : Finset σ) (cf : TranscendenceFrame k K τ),
    (∀ a, baseFieldLogFrameComponents k K B cf (baseFieldLogFrame k K B cf a) = Pi.single a 1) ∧
    (∀ j ∈ B, logDifferential (baseFieldMeromorphicLogFrame k K B cf) (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X j)) =
      ofCoeffs (Pi.single (Sum.inl j) 1)) ∧
    (∀ j ∉ B, differential (baseFieldMeromorphicLogFrame k K B cf) (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X j)) =
      ofCoeffs (Pi.single (Sum.inl j) 1)) ∧
    ∀ s, differential (baseFieldMeromorphicLogFrame k K B cf)
        (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (algebraMap K (MvPowerSeries σ K) (cf.transcendenceBasis s))) =
      ofCoeffs (Pi.single (Sum.inr s) 1)

def AbsoluteDerivationsFree : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (K : Type v) [Field K] [Algebra k K] (σ τ : Type w) [Fintype σ]
    [DecidableEq σ] [Fintype τ] (cf : TranscendenceFrame k K τ) (E : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)),
    ∃! c : σ ⊕ τ → MvPowerSeries σ K, E = ∑ a, c a • baseFieldLogFrame k K ∅ cf a

def AbsoluteLogDerivationsFreeOnFrame : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (K : Type v) [Field K] [Algebra k K] (σ τ : Type w) [Fintype σ]
    [DecidableEq σ] [Fintype τ] (B : Finset σ) (cf : TranscendenceFrame k K τ),
    (∀ a, baseFieldLogFrame k K B cf a ∈ baseFieldLogDerivations k K B) ∧
    (∀ D ∈ baseFieldLogDerivations k K B, ∃! c : σ ⊕ τ → MvPowerSeries σ K, D = ∑ a, c a • baseFieldLogFrame k K B cf a) ∧
    ∀ D ∈ baseFieldLogDerivations k K B, ∀ a,
      baseFieldLogFrameComponents k K B cf D a ∈ Set.range (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ))

def AbsoluteLogFormsEqCoeffFamilies : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (K : Type v) [Field K] [Algebra k K] (σ τ : Type w) [Fintype σ]
    [DecidableEq σ] [Fintype τ] (B : Finset σ) (cf : TranscendenceFrame k K τ),
    (∀ L : BaseFieldLogForms k K B, ∃! ω : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) 1, ∀ D : baseFieldLogDerivations k K B,
      algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (L D) =
        pairing (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω) (baseFieldLogFrameComponents k K B cf D.1)) ∧
    ∀ ω : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) 1, ∃ L : BaseFieldLogForms k K B, ∀ D : baseFieldLogDerivations k K B,
      algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (L D) =
        pairing (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω) (baseFieldLogFrameComponents k K B cf D.1)

def AbsoluteFormInvariantsFromCoeffFamily : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (K : Type v) [Field K] [Algebra k K] (σ τ : Type w) [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] (B : Finset σ) (cf : TranscendenceFrame k K τ)
    (ω : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) 1) (L : BaseFieldLogForms k K B),
    (∀ D : baseFieldLogDerivations k K B, algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (L D) =
        pairing (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω) (baseFieldLogFrameComponents k K B cf D.1)) →
    valueIdeal L = coeffIdeal ω ∧ differentialValueIdeal L = coeffIdeal (exteriorDeriv (baseFieldLogFrame k K B cf) ω) ∧
    (∀ f : MvPowerSeries σ K, IsInvariantElement L f ↔
      ∀ c : σ ⊕ τ → MvPowerSeries σ K, pairing ω c = 0 → (∑ a, c a • baseFieldLogFrame k K B cf a) f ∈ Ideal.span {f}) ∧
    firstIntegrals L =
      {a | wedge (differential (baseFieldMeromorphicLogFrame k K B cf) a) (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω) = 0}

def AbsoluteCartanFormulas : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (K : Type v) [Field K] [Algebra k K] (σ τ : Type w) [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] (B : Finset σ) (cf : TranscendenceFrame k K τ)
    (ω : FrameForm (σ ⊕ τ) (FormalMeromorphic K σ) 1) (D E : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)),
    evalForm (exteriorDeriv (baseFieldMeromorphicLogFrame k K B cf) ω) ![baseFieldLogFrameComponents k K B cf D, baseFieldLogFrameComponents k K B cf E] =
        fractionRingDerivation D (pairing ω (baseFieldLogFrameComponents k K B cf E)) - fractionRingDerivation E (pairing ω (baseFieldLogFrameComponents k K B cf D)) -
          pairing ω (baseFieldLogFrameComponents k K B cf ⁅D, E⁆) ∧
    pairing (lieDerivative (baseFieldMeromorphicLogFrame k K B cf) (baseFieldLogFrameComponents k K B cf D) ω) (baseFieldLogFrameComponents k K B cf E) =
           fractionRingDerivation D (pairing ω (baseFieldLogFrameComponents k K B cf E)) - pairing ω (baseFieldLogFrameComponents k K B cf ⁅D, E⁆) ∧
    ∀ a : FormalMeromorphic K σ, pairing (differential (baseFieldMeromorphicLogFrame k K B cf) a) (baseFieldLogFrameComponents k K B cf D) = fractionRingDerivation D a

def AbsolutePullbackCommutesWithDeriv : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (K K' : Type v) [Field K] [Field K'] [Algebra k K] [Algebra k K']
    (σ τ σ' τ' : Type w) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype σ'] [DecidableEq σ']
    [Fintype τ'] [DecidableEq τ'] (B : Finset σ) (cf : TranscendenceFrame k K τ) (B' : Finset σ') (cf' : TranscendenceFrame k K' τ')
    (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ' K'),
    (∀ i, constantCoeff (φ (X i)) = 0) → (∀ i ∈ B, φ (X i) ≠ 0) →
    (∀ f : MvPowerSeries σ K, baseFieldPullback k K B cf B' cf' φ (differential (baseFieldLogFrame k K B cf) f) =
      differential (baseFieldMeromorphicLogFrame k K' B' cf') (algebraMap (MvPowerSeries σ' K') (FormalMeromorphic K' σ') (φ f))) ∧
    (∀ (p : ℕ) (ω : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) p), IsAlternating ω →
      exteriorDeriv (baseFieldMeromorphicLogFrame k K' B' cf') (baseFieldPullback k K B cf B' cf' φ ω) =
        baseFieldPullback k K B cf B' cf' φ (exteriorDeriv (baseFieldLogFrame k K B cf) ω)) ∧
    ∀ (p q : ℕ) (ω : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) p) (η : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) q),
      baseFieldPullback k K B cf B' cf' φ (wedge ω η) =
        wedge (baseFieldPullback k K B cf B' cf' φ ω) (baseFieldPullback k K B cf B' cf' φ η)

def AbsolutePullbackPreservesLogForms : Prop :=
  ∀ (k : Type u) [Field k] (K K' : Type v) [Field K] [Field K'] [Algebra k K] [Algebra k K']
    (σ τ σ' τ' : Type w) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype σ'] [DecidableEq σ']
    [Fintype τ'] [DecidableEq τ'] (B : Finset σ) (cf : TranscendenceFrame k K τ) (B' : Finset σ') (cf' : TranscendenceFrame k K' τ')
    (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ' K'),
    (∀ i ∈ B, ∃ (e : MvPowerSeries σ' K') (n : σ' →₀ ℕ), IsUnit e ∧ (∀ j ∈ n.support, j ∈ B') ∧
      φ (X i) = e * monomial n 1) →
    ∀ (p : ℕ) (ω : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) p), ∃ ω' : FrameForm (σ' ⊕ τ') (MvPowerSeries σ' K') p,
      baseFieldPullback k K B cf B' cf' φ ω = mapCoeffs (algebraMap (MvPowerSeries σ' K') (FormalMeromorphic K' σ')) ω'

def AbsoluteMeromorphicPullbackCommutesWithDeriv : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (K K' : Type v) [Field K] [Field K'] [Algebra k K] [Algebra k K']
    (σ τ σ' τ' : Type w) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype σ'] [DecidableEq σ']
    [Fintype τ'] [DecidableEq τ'] (B : Finset σ) (cf : TranscendenceFrame k K τ) (B' : Finset σ') (cf' : TranscendenceFrame k K' τ')
    (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ' K') (hφ : Function.Injective φ),
    (∀ i, constantCoeff (φ (X i)) = 0) →
    (∀ a : MvPowerSeries σ K, baseFieldMeromorphicMap k K φ hφ (algebraMap _ (FormalMeromorphic K σ) a) = algebraMap _ (FormalMeromorphic K' σ') (φ a)) ∧
    (∀ (p : ℕ) (ω : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) p),
      baseFieldMeromorphicPullback k K B cf B' cf' φ hφ (mapCoeffs (algebraMap _ (FormalMeromorphic K σ)) ω) = baseFieldPullback k K B cf B' cf' φ ω) ∧
    (∀ (p : ℕ) (ω : FrameForm (σ ⊕ τ) (FormalMeromorphic K σ) p), IsAlternating ω →
      exteriorDeriv (baseFieldMeromorphicLogFrame k K' B' cf') (baseFieldMeromorphicPullback k K B cf B' cf' φ hφ ω) =
        baseFieldMeromorphicPullback k K B cf B' cf' φ hφ (exteriorDeriv (baseFieldMeromorphicLogFrame k K B cf) ω)) ∧
    ∀ (p q : ℕ) (ω : FrameForm (σ ⊕ τ) (FormalMeromorphic K σ) p) (η : FrameForm (σ ⊕ τ) (FormalMeromorphic K σ) q),
      baseFieldMeromorphicPullback k K B cf B' cf' φ hφ (wedge ω η) =
        wedge (baseFieldMeromorphicPullback k K B cf B' cf' φ hφ ω) (baseFieldMeromorphicPullback k K B cf B' cf' φ hφ η)

def AbsolutePullbackFunctorial : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (K K' K'' : Type v) [Field K] [Field K'] [Field K''] [Algebra k K]
    [Algebra k K'] [Algebra k K''] (σ τ σ' τ' σ'' τ'' : Type w) [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] [Fintype σ'] [DecidableEq σ'] [Fintype τ'] [DecidableEq τ'] [Fintype σ''] [DecidableEq σ'']
    [Fintype τ''] [DecidableEq τ''] (B : Finset σ) (cf : TranscendenceFrame k K τ) (B' : Finset σ') (cf' : TranscendenceFrame k K' τ')
    (B'' : Finset σ'') (cf'' : TranscendenceFrame k K'' τ'')
    (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ' K') (ψ : MvPowerSeries σ' K' →ₐ[k] MvPowerSeries σ'' K'')
    (hψ : Function.Injective ψ),
    (∀ i, constantCoeff (φ (X i)) = 0) → (∀ i, constantCoeff (ψ (X i)) = 0) →
    ∀ (p : ℕ) (ω : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) p),
      baseFieldPullback k K B cf B'' cf'' (ψ.comp φ) ω =
          baseFieldMeromorphicPullback k K' B' cf' B'' cf'' ψ hψ (baseFieldPullback k K B cf B' cf' φ ω) ∧
        baseFieldPullback k K B cf B cf (AlgHom.id k (MvPowerSeries σ K)) ω = mapCoeffs (algebraMap _ (FormalMeromorphic K σ)) ω

def LogFormIntegrableIffCoeffFamily : Prop :=
  ∀ (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ) (ω : FrameForm σ (MvPowerSeries σ K) 1)
    (L : CoeffFieldLogForms K B),
    (∀ D : coeffFieldLogDerivations K B, algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (L D) =
        pairing (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω) (coeffFieldLogFrameComponents K B D.1)) →
    (IsIntegrableIntrinsic L ↔ IsIntegrableForm (logFrameDerivation K B) ω) ∧
    (OmegaNoCommonFactor L ↔ ∀ g : MvPowerSeries σ K, (∀ j, g ∣ coeffs ω j) → IsUnit g)

def AbsoluteLogFormIntegrableIffCoeffFamily : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (K : Type v) [Field K] [Algebra k K] (σ τ : Type w) [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] (B : Finset σ) (cf : TranscendenceFrame k K τ)
    (ω : FrameForm (σ ⊕ τ) (MvPowerSeries σ K) 1) (L : BaseFieldLogForms k K B),
    (∀ D : baseFieldLogDerivations k K B, algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (L D) =
        pairing (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) ω) (baseFieldLogFrameComponents k K B cf D.1)) →
    (IsIntegrableIntrinsic L ↔ IsIntegrableForm (baseFieldLogFrame k K B cf) ω) ∧
    (OmegaNoCommonFactor L ↔ ∀ g : MvPowerSeries σ K, (∀ a, g ∣ coeffs ω a) → IsUnit g)

def CoeffwiseLieDerivative : Prop :=
  ∀ (k : Type u) [Field k] (K : Type v) [Field K] [Algebra k K] (σ : Type w) [Fintype σ] [DecidableEq σ]
    (B : Finset σ) (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)),
    (∀ j, ⁅D, (logFrameDerivation K B j).restrictScalars k⁆ = 0) →
    (∀ (p : ℕ) (ω : FrameForm σ (FormalMeromorphic K σ) p),
      mapCoeffs (fractionRingDerivation D) (exteriorDeriv (meromorphicLogFrameDerivation K B) ω) = exteriorDeriv (meromorphicLogFrameDerivation K B) (mapCoeffs (fractionRingDerivation D) ω)) ∧
    (∀ a b : FormalMeromorphic K σ, mapCoeffs (fractionRingDerivation D) (a • differential (meromorphicLogFrameDerivation K B) b) =
      fractionRingDerivation D a • differential (meromorphicLogFrameDerivation K B) b + a • differential (meromorphicLogFrameDerivation K B) (fractionRingDerivation D b)) ∧
    (∀ (p q : ℕ) (ω : FrameForm σ (FormalMeromorphic K σ) p) (η : FrameForm σ (FormalMeromorphic K σ) q),
      mapCoeffs (fractionRingDerivation D) (wedge ω η) = wedge (mapCoeffs (fractionRingDerivation D) ω) η + wedge ω (mapCoeffs (fractionRingDerivation D) η)) ∧
    ∀ (ω : FrameForm σ (FormalMeromorphic K σ) 1) (E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)),
      pairing (mapCoeffs (fractionRingDerivation D) ω) (coeffFieldLogFrameComponents K B E) =
        fractionRingDerivation D (pairing ω (coeffFieldLogFrameComponents K B E)) - pairing ω (baseFieldLogFrameCoordComponents k K B ⁅D, E.restrictScalars k⁆)

end Foliation.CodimOne.PowerSeries
