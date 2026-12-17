import Mathlib
import Foliation.CodimOne.ClosedForms.NormalFormStatements

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms

noncomputable section

section Concl

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ] {B : Finset σ} {c a : ℕ}

def adjoinedVariable (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K) (t : Fin a) : MvPowerSeries σ K :=
  Ψ.symm (X (Sum.inr t))

def IsCoeffwiseExtension (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (Y1 : Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K))
    (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : Prop :=
  (∀ t, D (adjoinedVariable Ψ t) = 0) ∧ ∀ g, D (straighteningInclusion Ψ g) = straighteningInclusion Ψ (Y1 g)

def GeneratorDescends (L : CoeffFieldLogForms K B) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (L1 : CoeffFieldLogForms K (standardBoundary B c)) : Prop :=
  IsStraightening K B L Ψ L1 ∧ IsFoliationGenerator K (standardBoundary B c) L1 ∧
  (∀ f : MvPowerSeries σ K, f ∈ valueIdeal L ↔
    Ψ f ∈ Ideal.span ((extendVariables K (α := Fin a) : MvPowerSeries (B ⊕ Fin c) K → _) '' (valueIdeal L1 : Set _))) ∧
  (∀ f : MvPowerSeries σ K, f ∈ valueIdeal L ⊔ differentialValueIdeal L ↔
    Ψ f ∈ Ideal.span ((extendVariables K (α := Fin a) : MvPowerSeries (B ⊕ Fin c) K → _) ''
      ((valueIdeal L1 ⊔ differentialValueIdeal L1 : Ideal _) : Set _))) ∧
  (IsNonvanishing L ↔ IsNonvanishing L1) ∧ (IsSingularUnitDifferential L ↔ IsSingularUnitDifferential L1) ∧ (IsSimpleAlongBoundary L ↔ IsSimpleAlongBoundary L1)

def TangentModuleSplits (L : CoeffFieldLogForms K B) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (L1 : CoeffFieldLogForms K (standardBoundary B c)) : Prop :=
  (∃ D : Fin a → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
    (∀ t f, Ψ (D t f) = MvPowerSeries.pderiv (R := K) (Sum.inr t) (Ψ f)) ∧ (∀ t, D t ∈ tangentDerivationSet K B L) ∧
    ∀ Y ∈ tangentDerivationSet K B L, (Y - ∑ t, Y (adjoinedVariable Ψ t) • D t) ∈ tangentDerivationSet K B L ∧
      ∀ t', (Y - ∑ t, Y (adjoinedVariable Ψ t) • D t) (adjoinedVariable Ψ t') = 0) ∧
  {Y | Y ∈ tangentDerivationSet K B L ∧ ∀ t, Y (adjoinedVariable Ψ t) = 0} =
    (Submodule.span (MvPowerSeries σ K) {D | ∃ Y1 ∈ tangentDerivationSet K (standardBoundary B c) L1, IsCoeffwiseExtension Ψ Y1 D} : Set _) ∧
  (∀ Y ∈ tangentDerivationSet K B L, (∀ t, Y (adjoinedVariable Ψ t) = 0) →
    ∃ Y1 : (Fin a →₀ ℕ) → Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K),
      (∀ e, Y1 e ∈ tangentDerivationSet K (standardBoundary B c) L1) ∧ ∀ g e, coeff e (splitVariables (Ψ (Y (straighteningInclusion Ψ g)))) = Y1 e g) ∧
  ∀ Y1 : (Fin a →₀ ℕ) → Derivation K (MvPowerSeries (B ⊕ Fin c) K) (MvPowerSeries (B ⊕ Fin c) K),
    (∀ e, Y1 e ∈ tangentDerivationSet K (standardBoundary B c) L1) →
    ∃ Y ∈ tangentDerivationSet K B L, (∀ t, Y (adjoinedVariable Ψ t) = 0) ∧ ∀ g e, coeff e (splitVariables (Ψ (Y (straighteningInclusion Ψ g)))) = Y1 e g

end Concl

section Phi

variable (K : Type u) [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

def taylorProjection (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (w f : MvPowerSeries σ K) :
    MvPowerSeries σ K :=
  fun d => ∑ j ∈ Finset.range (d.support.sum d + 1),
    coeff d ((-w) ^ j * (⇑D)^[j] f) * ((j.factorial : K))⁻¹

end Phi

def TransverseElementIsParameter : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L →
    ∀ D ∈ tangentDerivationSet K B L, ∀ w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), ∀ e : (MvPowerSeries σ K)ˣ, D w = e →
      w ∉ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 ⊔
        Ideal.span (Set.range fun b : B => (X (b : σ) : MvPowerSeries σ K)) ∧
      ((e⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) • D ∈ tangentDerivationSet K B L ∧
      (((e⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) • D) w = 1

def TaylorProjectionProperties : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L →
    ∀ D ∈ tangentDerivationSet K B L, ∀ w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D w = 1 →
      (∃ φ : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K, ⇑φ = taylorProjection K D w) ∧
      (∀ f, D (taylorProjection K D w f) = 0) ∧
      (∀ f, D f = 0 → taylorProjection K D w f = f) ∧
      (∀ f, taylorProjection K D w f = 0 ↔ f ∈ Ideal.span {w}) ∧
      ∀ (f : MvPowerSeries σ K) (N : ℕ),
        f - ∑ j ∈ Finset.range N, taylorProjection K D w ((⇑D)^[j] f) * w ^ j *
          algebraMap K (MvPowerSeries σ K) ((j.factorial : K))⁻¹ ∈ Ideal.span {w} ^ N

def StraightenAlongTransverseDerivation : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L →
    ∀ D ∈ tangentDerivationSet K B L, ∀ w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D w = 1 →
      ∃ (c : ℕ) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin 1) K) (L1 : CoeffFieldLogForms K (standardBoundary B c)),

        Ψ w = X (Sum.inr 0) ∧
        (∀ b : B, Ψ (taylorProjection K D w (X (b : σ))) = X (Sum.inl (Sum.inl b)) ∧
          ∃ e : MvPowerSeries σ K, IsUnit e ∧ taylorProjection K D w (X (b : σ)) = e * X (b : σ)) ∧
        (∃ v : Fin c → MvPowerSeries σ K, ∀ t, Ψ (taylorProjection K D w (v t)) = X (Sum.inl (Sum.inr t))) ∧
        (∀ f, D f = 0 ↔ ∃ g, f = straighteningInclusion Ψ g) ∧
        (∀ f, Ψ (D f) = MvPowerSeries.pderiv (R := K) (Sum.inr 0) (Ψ f)) ∧

        GeneratorDescends L Ψ L1 ∧ TangentModuleSplits L Ψ L1 ∧ InvariantPrimesCorrespond L Ψ L1 ∧ FirstIntegralsCorrespond L Ψ L1

def StraighteningExists : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L →
    ∃ (c a : ℕ) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K) (L' : CoeffFieldLogForms K (standardBoundary B c)),
      a ≤ (Finset.univ.filter fun j => j ∉ B).card ∧ GeneratorDescends L Ψ L' ∧ TangentMapsToMaximalIdeal K (standardBoundary B c) L' ∧
      InvariantPrimesCorrespond L Ψ L' ∧ FirstIntegralsCorrespond L Ψ L' ∧
      ((∃ h' : MvPowerSeries (B ⊕ Fin c) K, h' ≠ 0 ∧ IsClosedForm (meromorphicLogFrameDerivation K (standardBoundary B c))
          (mapCoeffs (fun r : MvPowerSeries (B ⊕ Fin c) K =>
            algebraMap _ (FormalMeromorphic K (B ⊕ Fin c)) r / algebraMap _ (FormalMeromorphic K (B ⊕ Fin c)) h')
            (logFrameCoeffs K (standardBoundary B c) L'))) →
        ∃ h : MvPowerSeries σ K, h ≠ 0 ∧ IsClosedForm (meromorphicLogFrameDerivation K B)
          (mapCoeffs (fun r : MvPowerSeries σ K => algebraMap _ (FormalMeromorphic K σ) r / algebraMap _ (FormalMeromorphic K σ) h)
            (logFrameCoeffs K B L)))

def TangentClassesInBoundarySpan : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L → TangentMapsToMaximalIdeal K B L →
    ∀ Y ∈ tangentDerivationSet K B L, ∀ j, j ∉ B → logDerivationClass K B Y j = 0

def StraightenAlongSeveralDerivations : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L →
    ∀ (p : ℕ) (x' : Fin p → MvPowerSeries σ K) (Xs : Fin p → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)),
      (∀ j, x' j ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) → (∀ j, Xs j ∈ tangentDerivationSet K B L) →
      IsUnit (Matrix.det (Matrix.of fun j j' : Fin p => Xs j (x' j'))) →
      (∀ (ca : B → K) (cb : Fin p → K),
        ∑ b : B, algebraMap K (MvPowerSeries σ K) (ca b) * X (b : σ) +
          ∑ j, algebraMap K (MvPowerSeries σ K) (cb j) * x' j ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 →
        ca = 0 ∧ cb = 0) ∧
      ∃ (c : ℕ) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin p) K) (Lp : CoeffFieldLogForms K (standardBoundary B c)),
        (∀ j, Ψ (x' j) = X (Sum.inr j)) ∧ GeneratorDescends L Ψ Lp ∧ TangentModuleSplits L Ψ Lp ∧ InvariantPrimesCorrespond L Ψ Lp ∧ FirstIntegralsCorrespond L Ψ Lp

def NonsingularTangentBasis : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L → IsNonvanishing L → TangentMapsToMaximalIdeal K B L →
    (Finset.univ.filter fun j => j ∉ B).card ≤ 1 ∧
    ∃ (j1 : σ) (e : (MvPowerSeries σ K)ˣ), logFrameCoeffs K B L (fun _ => j1) = e ∧ ((∃ j, j ∉ B) → j1 ∉ B) ∧
      let bq : σ → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) := fun q =>
        logFrameDerivation K B q - (logFrameCoeffs K B L (fun _ => q) * ((e⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K)) •
          logFrameDerivation K B j1
      (∀ q, q ≠ j1 → bq q ∈ tangentDerivationSet K B L) ∧
      (∀ Y ∈ tangentDerivationSet K B L, ∃! r : {q : σ // q ≠ j1} → MvPowerSeries σ K, Y = ∑ q, r q • bq q.1) ∧
      (∀ q q', ⁅bq q, bq q'⁆ = 0) ∧
      {v : σ → K | ∃ Y ∈ tangentDerivationSet K B L, v = logDerivationClass K B Y} =
        {v : σ → K | ∑ j, constantCoeff (logFrameCoeffs K B L (fun _ => j)) * v j = 0}

def IsSingularIdealShape {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ] {B : Finset σ} (L : CoeffFieldLogForms K B)
    (uu : MvPowerSeries σ K) (k : B → ℕ) (Th vp : CoeffFieldLogForms K B) : Prop :=
  k ≠ 0 ∧ uu ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ∧
  uu ∉ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 ⊔
    Ideal.span (Set.range fun b : B => (X (b : σ) : MvPowerSeries σ K)) ∧
  valueIdeal L = Ideal.span {uu, ∏ b : B, (X (b : σ) : MvPowerSeries σ K) ^ k b} ∧
  L = uu • Th + (∏ b : B, (X (b : σ) : MvPowerSeries σ K) ^ k b) • vp

def SingularTangentBasis : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L → IsSingularUnitDifferential L → IsSimpleAlongBoundary L → TangentMapsToMaximalIdeal K B L →
    ∀ (uu : MvPowerSeries σ K) (k : B → ℕ) (Th vp : CoeffFieldLogForms K B), IsSingularIdealShape L uu k Th vp →
    ∀ (z : σ → MvPowerSeries σ K) (j2 : σ), IsFormalCoordinateSystem z → (∀ b ∈ B, z b = X b) → j2 ∉ B → z j2 = uu →
    ∀ δ : σ → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), (∀ i j, δ i (z j) = if i = j then 1 else 0) →
    ∀ θ : σ → coeffFieldLogDerivations K B,
      (∀ j, ((θ j : coeffFieldLogDerivations K B) : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) =
        if j ∈ B then z j • δ j else δ j) →
    let c := (Finset.univ.filter fun j => j ∉ B).card
    let d0 : σ → σ → K := fun i j => constantCoeff (exteriorDeriv (logFrameDerivation K B) (logFrameCoeffs K B L) ![i, j])
    let du : σ → K := fun i => constantCoeff (logFrameDerivation K B i uu)
    let Th0 : σ → K := fun i => constantCoeff (logFrameCoeffs K B Th (fun _ => i))
    let xk : MvPowerSeries σ K := ∏ b : B, (X (b : σ) : MvPowerSeries σ K) ^ k b
    let th : σ → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) := fun j => (θ j : coeffFieldLogDerivations K B)
    1 ≤ c ∧ c ≤ 2 ∧
    (∀ i j, d0 i j = du i * Th0 j - du j * Th0 i) ∧ (∃ i j, d0 i j ≠ 0) ∧
    {v : σ → K | ∃ Y ∈ tangentDerivationSet K B L, v = logDerivationClass K B Y} = {v : σ → K | ∀ j, ∑ i, v i * d0 i j = 0} ∧
    Module.finrank K (Submodule.span K {v : σ → K | ∃ Y ∈ tangentDerivationSet K B L, v = logDerivationClass K B Y}) = Fintype.card σ - 2 ∧
    (∀ i j, ⁅th i, th j⁆ = 0) ∧
    ∃ j1 : σ, j1 ≠ j2 ∧ IsUnit (Th (θ j1)) ∧ (c = 1 → j1 ∈ B) ∧
      (c = 2 → j1 ∉ B ∧ constantCoeff (Th (θ j1)) ≠ 0 ∧ (∀ b ∈ B, constantCoeff (Th (θ b)) = 0) ∧
        ∀ b ∈ B, ∀ j, d0 b j = 0) ∧
      IsUnit (th j1 (L (θ j2)) - th j2 (L (θ j1))) ∧
      valueIdeal L = Ideal.span {L (θ j1), L (θ j2)} ∧
      let V : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) := L (θ j2) • th j1 - L (θ j1) • th j2
      V ∈ tangentDerivationSet K B L ∧ V uu + Th (θ j1) * uu ∈ Ideal.span {xk} ∧
      (∀ b ∈ B, ∃ g ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), V (X b) = X b * g) ∧
      (c = 2 → V (z j1) ∈ Ideal.span {uu, xk}) ∧
      ∀ c1 c2 : σ → MvPowerSeries σ K, (∀ q ∈ B, q ≠ j1 → L (θ q) = c1 q * L (θ j1) + c2 q * L (θ j2)) →
        let bq : σ → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) := fun q =>
          th q - c1 q • th j1 - c2 q • th j2
        (∀ q ∈ B, q ≠ j1 → bq q ∈ tangentDerivationSet K B L) ∧
        (∀ Y ∈ tangentDerivationSet K B L, ∃! rs : ({q : σ // q ∈ B ∧ q ≠ j1} → MvPowerSeries σ K) × MvPowerSeries σ K,
          Y = ∑ q, rs.1 q • bq q.1 + rs.2 • V) ∧
        (∀ q ∈ B, ∀ q' ∈ B, ∃ g : MvPowerSeries σ K, ⁅bq q, bq q'⁆ = g • V) ∧
        ∀ q ∈ B, ∃ h : MvPowerSeries σ K, ⁅bq q, V⁆ = h • V

def LinearPartsAbelianAndIndependent : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L → IsSimpleAlongBoundary L → TangentMapsToMaximalIdeal K B L →
    let mm := IsLocalRing.maximalIdeal (MvPowerSeries σ K)
    let FFsp := Submodule.span (MvPowerSeries σ K) (tangentDerivationSet K B L)
    let mFF := mm • FFsp

    (∀ Y ∈ tangentDerivationSet K B L, ∀ f ∈ mm, Y f ∈ mm) ∧ (∀ Y ∈ tangentDerivationSet K B L, ∀ f ∈ mm ^ 2, Y f ∈ mm ^ 2) ∧
    (∀ Y ∈ tangentDerivationSet K B L, ∀ r ∈ mm, linearPartMatrix K (r • Y) = 0) ∧
    (∀ Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K), Y ∈ coeffFieldLogDerivations K B → (∀ f ∈ mm, Y f ∈ mm) →
      ∀ b ∈ B, ∀ ab : MvPowerSeries σ K, Y (X b) = X b * ab →
        (∀ j, linearPartMatrix K Y b j = if j = b then constantCoeff ab else 0) ∧
        ∀ S : Matrix σ σ K, IsSemisimplePartMatrix K (linearPartMatrix K Y) S → ∀ j, S b j = if j = b then constantCoeff ab else 0) ∧

    (∀ Y ∈ tangentDerivationSet K B L, ∀ Y' ∈ tangentDerivationSet K B L, Commute (linearPartMatrix K Y) (linearPartMatrix K Y')) ∧
    (∀ Y ∈ tangentDerivationSet K B L, ∀ Y' ∈ tangentDerivationSet K B L, ⁅Y, Y'⁆ ∈ mFF) ∧

    (∀ (n : ℕ) (Yb : Fin n → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)), (∀ i, Yb i ∈ tangentDerivationSet K B L) →
      (∀ Y ∈ tangentDerivationSet K B L, ∃! r : Fin n → MvPowerSeries σ K, Y = ∑ i, r i • Yb i) →
      ∀ S : Fin n → Matrix σ σ K, (∀ i, IsSemisimplePartMatrix K (linearPartMatrix K (Yb i)) (S i)) → LinearIndependent K S) ∧

    (∀ Y ∈ FFsp, linearPartMatrix K Y = 0 ↔ Y ∈ mFF) ∧
    (∀ Y ∈ FFsp, ∀ S : Matrix σ σ K, IsSemisimplePartMatrix K (linearPartMatrix K Y) S → (S = 0 ↔ Y ∈ mFF)) ∧
    ∀ Y ∈ FFsp, ∀ Y' ∈ FFsp, ∀ (al be : K) (S S' : Matrix σ σ K),
      IsSemisimplePartMatrix K (linearPartMatrix K Y) S → IsSemisimplePartMatrix K (linearPartMatrix K Y') S' →
      IsSemisimplePartMatrix K (linearPartMatrix K (al • Y + be • Y')) (al • S + be • S')

end
end Foliation.CodimOne.ClosedForms
