import Mathlib
import Foliation.CodimOne.PowerSeries.LogFormsAndFrames
import Foliation.CodimOne.PowerSeries.FormsStatements

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms

noncomputable section

section Setting

variable (K : Type u) [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

theorem logFrameDerivation_mem_coeffFieldLogDerivations (B : Finset σ) (j : σ) : logFrameDerivation K B j ∈ coeffFieldLogDerivations K B := by
  intro i
  by_cases hj : j ∈ B
  · have h : logFrameDerivation K B j = (X j : MvPowerSeries σ K) • MvPowerSeries.pderiv (R := K) j := if_pos hj
    rw [h, Derivation.smul_apply, smul_eq_mul]
    by_cases hji : (i : σ) = j
    · rw [Ideal.mem_span_singleton]
      show (X (i : σ) : MvPowerSeries σ K) ∣ X j * _
      rw [hji]
      exact dvd_mul_right _ _
    · rw [pderiv_X_of_ne hji, MulZeroClass.mul_zero]
      exact Ideal.zero_mem _
  · have h : logFrameDerivation K B j = MvPowerSeries.pderiv (R := K) j := if_neg hj
    rw [h]
    have hji : (i : σ) ≠ j := fun e => hj (e ▸ i.2)
    rw [pderiv_X_of_ne hji]
    exact Ideal.zero_mem _

def logFrameCoeffs (B : Finset σ) (L : CoeffFieldLogForms K B) : FrameForm σ (MvPowerSeries σ K) 1 :=
  fun J => L ⟨logFrameDerivation K B (J 0), logFrameDerivation_mem_coeffFieldLogDerivations K B (J 0)⟩

def IsFoliationGenerator (B : Finset σ) (L : CoeffFieldLogForms K B) : Prop :=
  L ≠ 0 ∧ IsIntegrableForm (logFrameDerivation K B) (logFrameCoeffs K B L) ∧
    ∀ g : MvPowerSeries σ K, (∀ j : σ, g ∣ logFrameCoeffs K B L (fun _ => j)) → IsUnit g

def tangentDerivationSet (B : Finset σ) (L : CoeffFieldLogForms K B) : Set (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) :=
  {D | ∃ h : D ∈ coeffFieldLogDerivations K B, L ⟨D, h⟩ = 0}

def TangentMapsToMaximalIdeal (B : Finset σ) (L : CoeffFieldLogForms K B) : Prop :=
  ∀ D ∈ tangentDerivationSet K B L, ∀ f : MvPowerSeries σ K, D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)

def IsInvariantPrime (B : Finset σ) (L : CoeffFieldLogForms K B) (f : MvPowerSeries σ K) : Prop :=
  Prime f ∧ IsInvariantElement L f

def IsBoundaryComponent (B : Finset σ) (f : MvPowerSeries σ K) : Prop :=
  ∃ b ∈ B, Associated f (X b : MvPowerSeries σ K)

def IsTangentDerivation (B : Finset σ) (L : CoeffFieldLogForms K B) (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : Prop :=
  pairing (mapCoeffs (algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ)) (logFrameCoeffs K B L)) (coeffFieldLogFrameComponents K B D) = 0

def IsNonsingularAtPrime (ω : FrameForm σ (MvPowerSeries σ K) 1) (P : Ideal (MvPowerSeries σ K)) : Prop :=
  ¬ coeffIdeal ω ≤ P

def IsSingularWithUnitDiffAtPrime (B : Finset σ) (ω : FrameForm σ (MvPowerSeries σ K) 1) (P : Ideal (MvPowerSeries σ K)) : Prop :=
  coeffIdeal ω ≤ P ∧ ¬ coeffIdeal (exteriorDeriv (logFrameDerivation K B) ω) ≤ P

end Setting

section Std

variable (K : Type u) [Field K]

def standardBoundary (β : Type v) [Fintype β] (c : ℕ) : Finset (β ⊕ Fin c) :=
  Finset.univ.map Function.Embedding.inl

def extendVariables {τ : Type v} {α : Type w} (f : MvPowerSeries τ K) : MvPowerSeries (τ ⊕ α) K :=
  MvPowerSeries.subst (fun j : τ => (X (Sum.inl j) : MvPowerSeries (τ ⊕ α) K)) f

def extendOneForm {τ : Type v} {α : Type w} (ω' : FrameForm τ (MvPowerSeries τ K) 1) :
    FrameForm (τ ⊕ α) (MvPowerSeries (τ ⊕ α) K) 1 :=
  fun J => Sum.elim (fun j => extendVariables K (ω' fun _ => j)) (fun _ => 0) (J 0)

variable {σ : Type v} [Fintype σ] [DecidableEq σ]

def IsStraightening (B : Finset σ) (L : CoeffFieldLogForms K B) {c a : ℕ}
    (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K) (L' : CoeffFieldLogForms K (standardBoundary B c)) : Prop :=
  (∀ b : B, ∃ e : MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K,
      IsUnit e ∧ Ψ (X (b : σ)) = e * X (Sum.inl (Sum.inl b))) ∧
  ∃ e : MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K, IsUnit e ∧
    coeffFieldPullback K B ((standardBoundary B c).map Function.Embedding.inl) Ψ.toAlgHom (logFrameCoeffs K B L) =
      mapCoeffs (algebraMap _ (FormalMeromorphic K ((B ⊕ Fin c) ⊕ Fin a)))
        (e • extendOneForm K (α := Fin a) (logFrameCoeffs K (standardBoundary B c) L'))

end Std

section Concl0

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ] {B : Finset σ} {c a : ℕ}

def straighteningInclusion (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K) (g : MvPowerSeries (B ⊕ Fin c) K) :
    MvPowerSeries σ K :=
  Ψ.symm (extendVariables K (α := Fin a) g)

def InvariantPrimesCorrespond (L : CoeffFieldLogForms K B) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (L1 : CoeffFieldLogForms K (standardBoundary B c)) : Prop :=
  (∀ f, IsInvariantPrime K B L f → ∃ f1, IsInvariantPrime K (standardBoundary B c) L1 f1 ∧ Associated f (straighteningInclusion Ψ f1)) ∧
  (∀ f1, IsInvariantPrime K (standardBoundary B c) L1 f1 → IsInvariantPrime K B L (straighteningInclusion Ψ f1)) ∧
  ∀ f1, IsBoundaryComponent K (standardBoundary B c) f1 ↔ IsBoundaryComponent K B (straighteningInclusion Ψ f1)

def FirstIntegralsCorrespond (L : CoeffFieldLogForms K B) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K)
    (L1 : CoeffFieldLogForms K (standardBoundary B c)) : Prop :=
  (∀ x ∈ firstIntegrals L, ∃ p q : MvPowerSeries (B ⊕ Fin c) K, q ≠ 0 ∧
    x = algebraMap _ (FormalMeromorphic K σ) (straighteningInclusion Ψ p) / algebraMap _ (FormalMeromorphic K σ) (straighteningInclusion Ψ q) ∧
    algebraMap _ (FormalMeromorphic K (B ⊕ Fin c)) p / algebraMap _ (FormalMeromorphic K (B ⊕ Fin c)) q ∈ firstIntegrals L1) ∧
  ∀ p q : MvPowerSeries (B ⊕ Fin c) K, q ≠ 0 →
    algebraMap _ (FormalMeromorphic K (B ⊕ Fin c)) p / algebraMap _ (FormalMeromorphic K (B ⊕ Fin c)) q ∈ firstIntegrals L1 →
    algebraMap _ (FormalMeromorphic K σ) (straighteningInclusion Ψ p) / algebraMap _ (FormalMeromorphic K σ) (straighteningInclusion Ψ q) ∈ firstIntegrals L

end Concl0

section Normal

variable (K : Type u) [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

def coordFrac (i : σ) : FormalMeromorphic K σ := algebraMap (MvPowerSeries σ K) (FormalMeromorphic K σ) (X i)

def dlogCoord (i : σ) : FrameForm σ (FormalMeromorphic K σ) 1 := logDifferential (meromorphicLogFrameDerivation K (∅ : Finset σ)) (coordFrac K i)

def monomialFrac (n : σ → ℕ) : FormalMeromorphic K σ := ∏ i, coordFrac K i ^ n i

def sumDlogForm (lam : σ → K) : FrameForm σ (FormalMeromorphic K σ) 1 :=
  ∑ i, algebraMap K (FormalMeromorphic K σ) (lam i) • dlogCoord K i

def dInvMonomialAddSumDlogForm (n : σ → ℕ) (lam : σ → K) : FrameForm σ (FormalMeromorphic K σ) 1 :=
  differential (meromorphicLogFrameDerivation K (∅ : Finset σ)) (monomialFrac K n)⁻¹ + sumDlogForm K lam

variable {β : Type v} [Fintype β] [DecidableEq β] {c : ℕ}

def dRatioAddSumDlogForm (y : Fin c) (mu : β → ℕ) (lam : β → K) : FrameForm (β ⊕ Fin c) (FormalMeromorphic K (β ⊕ Fin c)) 1 :=
  differential (meromorphicLogFrameDerivation K (∅ : Finset (β ⊕ Fin c))) (coordFrac K (Sum.inr y) / monomialFrac K (Sum.elim mu 0)) +
    sumDlogForm K (Sum.elim lam 0)

def dRatioAddSumDlogAddDlogForm (u u' : Fin c) (mu : β → ℕ) (lam : β → K) (lamu : K) :
    FrameForm (β ⊕ Fin c) (FormalMeromorphic K (β ⊕ Fin c)) 1 :=
  differential (meromorphicLogFrameDerivation K (∅ : Finset (β ⊕ Fin c))) (coordFrac K (Sum.inr u') / monomialFrac K (Sum.elim mu 0)) +
    sumDlogForm K (Sum.elim lam (Pi.single u lamu))

def IsNormalFormCoords (φ : MvPowerSeries (β ⊕ Fin c) K ≃ₐ[K] MvPowerSeries (β ⊕ Fin c) K) : Prop :=
  ∀ b : β, ∃ e : MvPowerSeries (β ⊕ Fin c) K, IsUnit e ∧ φ (X (Sum.inl b)) = e * X (Sum.inl b)

def pullbackInCoords (φ : MvPowerSeries (β ⊕ Fin c) K ≃ₐ[K] MvPowerSeries (β ⊕ Fin c) K)
    (η : FrameForm (β ⊕ Fin c) (FormalMeromorphic K (β ⊕ Fin c)) 1) : FrameForm (β ⊕ Fin c) (FormalMeromorphic K (β ⊕ Fin c)) 1 :=
  coeffFieldMeromorphicPullback K ∅ (standardBoundary β c) φ.toAlgHom φ.injective η

def IsClosedDefiningFormInCoords (L : CoeffFieldLogForms K (standardBoundary β c)) (φ : MvPowerSeries (β ⊕ Fin c) K ≃ₐ[K] MvPowerSeries (β ⊕ Fin c) K)
    (η : FrameForm (β ⊕ Fin c) (FormalMeromorphic K (β ⊕ Fin c)) 1) : Prop :=
  IsClosedForm (meromorphicLogFrameDerivation K (standardBoundary β c)) (pullbackInCoords K φ η) ∧
    ∃ g : FormalMeromorphic K (β ⊕ Fin c), g ≠ 0 ∧
      pullbackInCoords K φ η = g • mapCoeffs (algebraMap _ (FormalMeromorphic K (β ⊕ Fin c))) (logFrameCoeffs K (standardBoundary β c) L)

def HasSumDlogNormalForm (L : CoeffFieldLogForms K (standardBoundary β c)) (φ : MvPowerSeries (β ⊕ Fin c) K ≃ₐ[K] MvPowerSeries (β ⊕ Fin c) K)
    (lam : β ⊕ Fin c → K) : Prop :=
  c ≤ 1 ∧ IsNormalFormCoords K φ ∧ lam ≠ 0 ∧ IsClosedDefiningFormInCoords K L φ (sumDlogForm K lam)

def HasDInvMonomialNormalForm (L : CoeffFieldLogForms K (standardBoundary β c)) (φ : MvPowerSeries (β ⊕ Fin c) K ≃ₐ[K] MvPowerSeries (β ⊕ Fin c) K)
    (n : β ⊕ Fin c → ℕ) (lam : β ⊕ Fin c → K) : Prop :=
  c ≤ 1 ∧ IsNormalFormCoords K φ ∧ n ≠ 0 ∧ IsClosedDefiningFormInCoords K L φ (dInvMonomialAddSumDlogForm K n lam)

def HasDRatioNormalForm (L : CoeffFieldLogForms K (standardBoundary β c)) (φ : MvPowerSeries (β ⊕ Fin c) K ≃ₐ[K] MvPowerSeries (β ⊕ Fin c) K)
    (y : Fin c) (mu : β → ℕ) (lam : β → K) : Prop :=
  c = 1 ∧ IsNormalFormCoords K φ ∧ mu ≠ 0 ∧ lam ≠ 0 ∧ IsClosedDefiningFormInCoords K L φ (dRatioAddSumDlogForm K y mu lam)

def HasDRatioDlogNormalForm (L : CoeffFieldLogForms K (standardBoundary β c)) (φ : MvPowerSeries (β ⊕ Fin c) K ≃ₐ[K] MvPowerSeries (β ⊕ Fin c) K)
    (u u' : Fin c) (mu : β → ℕ) (lam : β → K) (lamu : K) : Prop :=
  c = 2 ∧ u ≠ u' ∧ IsNormalFormCoords K φ ∧ mu ≠ 0 ∧ IsClosedDefiningFormInCoords K L φ (dRatioAddSumDlogAddDlogForm K u u' mu lam lamu)

def HasClosedNormalForm (L : CoeffFieldLogForms K (standardBoundary β c)) : Prop :=
  (∃ φ lam, HasSumDlogNormalForm K L φ lam) ∨ (∃ φ n lam, HasDInvMonomialNormalForm K L φ n lam) ∨ (∃ φ y mu lam, HasDRatioNormalForm K L φ y mu lam) ∨
    (IsSingularUnitDifferential L ∧ ∃ φ u u' mu lam lamu, HasDRatioDlogNormalForm K L φ u u' mu lam lamu)

end Normal

section Linear

variable (K : Type u) [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

def linearPartMatrix (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : Matrix σ σ K :=
  fun i j => constantCoeff (MvPowerSeries.pderiv (R := K) j (D (X i)))

def IsSemisimplePartMatrix (M S : Matrix σ σ K) : Prop :=
  Module.End.IsSemisimple (Matrix.toLin' S) ∧ IsNilpotent (M - S) ∧ Commute M S

def logDerivationClass (B : Finset σ) (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : σ → K :=
  fun j => if j ∈ B then coeff (Finsupp.single j 1) (D (X j)) else constantCoeff (D (X j))

end Linear

def ExistsClosedFormAndNormalForm : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L → IsSimpleAlongBoundary L →

    (∃ h : MvPowerSeries σ K, h ≠ 0 ∧ IsClosedForm (meromorphicLogFrameDerivation K B)
      (mapCoeffs (fun a : MvPowerSeries σ K => algebraMap _ (FormalMeromorphic K σ) a / algebraMap _ (FormalMeromorphic K σ) h) (logFrameCoeffs K B L))) ∧

    (firstIntegrals L = Set.range (algebraMap K (FormalMeromorphic K σ)) →
      ∀ f g : MvPowerSeries σ K, IsInvariantPrime K B L f → ¬ IsBoundaryComponent K B f → IsInvariantPrime K B L g → ¬ IsBoundaryComponent K B g →
        Associated f g) ∧

    ∃ (c a : ℕ) (Ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries ((B ⊕ Fin c) ⊕ Fin a) K) (L' : CoeffFieldLogForms K (standardBoundary B c)),
      c ≤ 2 ∧ IsStraightening K B L Ψ L' ∧ IsFoliationGenerator K (standardBoundary B c) L' ∧ (IsNonvanishing L' ↔ IsNonvanishing L) ∧ (IsSingularUnitDifferential L' ↔ IsSingularUnitDifferential L) ∧
        IsSimpleAlongBoundary L' ∧ TangentMapsToMaximalIdeal K (standardBoundary B c) L' ∧ HasClosedNormalForm K L' ∧ InvariantPrimesCorrespond L Ψ L' ∧ FirstIntegralsCorrespond L Ψ L'

abbrev ExistsClosedFormAndNormalForm' : Prop := ExistsClosedFormAndNormalForm.{u, v}

def TangentBracketClosedAndFirstIntegralsField : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L →
    (∀ D ∈ tangentDerivationSet K B L, ∀ E ∈ tangentDerivationSet K B L, ⁅D, E⁆ ∈ tangentDerivationSet K B L) ∧
    (∀ D ∈ tangentDerivationSet K B L, ∃ h : MvPowerSeries σ K,
      interiorProduct (coeffFieldLogFrameComponents K B D) (mapCoeffs (algebraMap _ (FormalMeromorphic K σ)) (exteriorDeriv (logFrameDerivation K B) (logFrameCoeffs K B L))) =
        algebraMap _ (FormalMeromorphic K σ) h • mapCoeffs (algebraMap _ (FormalMeromorphic K σ)) (logFrameCoeffs K B L)) ∧
    (∀ a ∈ firstIntegrals L, ∀ D ∈ tangentDerivationSet K B L, fractionRingDerivation D a = 0) ∧
    ∃ F : Subfield (FormalMeromorphic K σ), (F : Set (FormalMeromorphic K σ)) = firstIntegrals L ∧
      Set.range (algebraMap K (FormalMeromorphic K σ)) ⊆ firstIntegrals L

def SingularIdealIsParameterAndMonomial : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ] (B : Finset σ)
    (L : CoeffFieldLogForms K B), IsFoliationGenerator K B L → IsSingularUnitDifferential L → IsSimpleAlongBoundary L →
    (∀ θ₁ θ₂ W : coeffFieldLogDerivations K B,
      (W : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) =
        ⁅(θ₁ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)), (θ₂ : Derivation K _ _)⁆ →
      IsUnit ((θ₁ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (L θ₂) -
        (θ₂ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (L θ₁) - L W) →
      valueIdeal L = Ideal.span {L θ₁, L θ₂}) ∧
    ∃ (uu : MvPowerSeries σ K) (k : B → ℕ) (Th vp : CoeffFieldLogForms K B),
      k ≠ 0 ∧ uu ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ∧
      uu ∉ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 ⊔
        Ideal.span (Set.range fun b : B => (X (b : σ) : MvPowerSeries σ K)) ∧
      valueIdeal L = Ideal.span {uu, ∏ b : B, (X (b : σ) : MvPowerSeries σ K) ^ k b} ∧
      L = uu • Th + (∏ b : B, (X (b : σ) : MvPowerSeries σ K) ^ k b) • vp

section Explicit

variable (K : Type u) [Field K] {β : Type v} [Fintype β] [DecidableEq β] {c : ℕ}

def nonBoundaryVarOrOne : MvPowerSeries (β ⊕ Fin c) K := ∏ t : Fin c, X (Sum.inr t)

def monomialSeries (n : β ⊕ Fin c → ℕ) : MvPowerSeries (β ⊕ Fin c) K := ∏ i, X i ^ n i

def sumDlogGenerator (lam : β ⊕ Fin c → K) : FrameForm (β ⊕ Fin c) (MvPowerSeries (β ⊕ Fin c) K) 1 :=
  fun J => Sum.elim (fun b => nonBoundaryVarOrOne K * C (lam (Sum.inl b))) (fun t => C (lam (Sum.inr t))) (J 0)

def dInvMonomialGenerator (n : β ⊕ Fin c → ℕ) (lam : β ⊕ Fin c → K) : FrameForm (β ⊕ Fin c) (MvPowerSeries (β ⊕ Fin c) K) 1 :=
  fun J => Sum.elim (fun b => nonBoundaryVarOrOne K * (C (lam (Sum.inl b)) * monomialSeries K n - (n (Sum.inl b) : MvPowerSeries _ K)))
    (fun t => C (lam (Sum.inr t)) * monomialSeries K n - (n (Sum.inr t) : MvPowerSeries _ K)) (J 0)

def dRatioGenerator (y : Fin c) (mu : β → ℕ) (lam : β → K) : FrameForm (β ⊕ Fin c) (MvPowerSeries (β ⊕ Fin c) K) 1 :=
  fun J => Sum.elim (fun b => C (lam b) * monomialSeries K (Sum.elim mu 0) - (mu b : MvPowerSeries _ K) * X (Sum.inr y))
    (fun _ => 1) (J 0)

def IsUnitMulPullback (L : CoeffFieldLogForms K (standardBoundary β c))
    (φ : MvPowerSeries (β ⊕ Fin c) K ≃ₐ[K] MvPowerSeries (β ⊕ Fin c) K)
    (ωs : FrameForm (β ⊕ Fin c) (MvPowerSeries (β ⊕ Fin c) K) 1) : Prop :=
  ∃ e : MvPowerSeries (β ⊕ Fin c) K, IsUnit e ∧
    mapCoeffs (algebraMap _ (FormalMeromorphic K (β ⊕ Fin c))) (logFrameCoeffs K (standardBoundary β c) L) =
      algebraMap _ (FormalMeromorphic K (β ⊕ Fin c)) e • coeffFieldPullback K (standardBoundary β c) (standardBoundary β c) φ.toAlgHom ωs

end Explicit

def IsDualDerivation {K : Type u} [Field K] {σ : Type v} [DecidableEq σ] (z : σ → MvPowerSeries σ K) (i : σ)
    (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) : Prop :=
  ∀ j, D (z j) = if j = i then 1 else 0

def NormalFormResiduesAndPolesInvariant : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (β : Type v) [Fintype β] [DecidableEq β] (c : ℕ)
    (L : CoeffFieldLogForms K (standardBoundary β c)), IsFoliationGenerator K (standardBoundary β c) L → TangentMapsToMaximalIdeal K (standardBoundary β c) L →
    (∀ φ lam, HasSumDlogNormalForm K L φ lam → ∀ y : Fin c,
      lam (Sum.inr y) ≠ 0 ∧ IsInvariantPrime K (standardBoundary β c) L (φ (X (Sum.inr y)))) ∧
    (∀ φ n lam, HasDInvMonomialNormalForm K L φ n lam →
      (∀ y : Fin c, (0 < n (Sum.inr y) ∨ lam (Sum.inr y) ≠ 0) ∧ IsInvariantPrime K (standardBoundary β c) L (φ (X (Sum.inr y)))) ∧
      (lam = 0 → coeffFieldMeromorphicMap K φ.toAlgHom φ.injective (monomialFrac K n)⁻¹ ∈ firstIntegrals L ∧
        coeffFieldMeromorphicMap K φ.toAlgHom φ.injective (monomialFrac K n)⁻¹ ∉ Set.range (algebraMap K (FormalMeromorphic K (β ⊕ Fin c))))) ∧
    (∀ φ u u' mu lam lamu, HasDRatioDlogNormalForm K L φ u u' mu lam lamu →
      lamu ≠ 0 ∧ IsInvariantPrime K (standardBoundary β c) L (φ (X (Sum.inr u))))

def GeneratorNormalFormsAndSingularClasses : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (β : Type v) [Fintype β] [DecidableEq β] (c : ℕ)
    (L : CoeffFieldLogForms K (standardBoundary β c)), IsFoliationGenerator K (standardBoundary β c) L → TangentMapsToMaximalIdeal K (standardBoundary β c) L →
    ∀ φ : MvPowerSeries (β ⊕ Fin c) K ≃ₐ[K] MvPowerSeries (β ⊕ Fin c) K,
    (∀ b : β, ∀ D : Derivation K (MvPowerSeries (β ⊕ Fin c) K) (MvPowerSeries (β ⊕ Fin c) K),
      IsDualDerivation (fun j => φ (X j)) (Sum.inl b) D → ¬ IsTangentDerivation K (standardBoundary β c) L D) →

    (∀ lam, HasSumDlogNormalForm K L φ lam →
      (∀ i, lam i ≠ 0) ∧ IsUnitMulPullback K L φ (sumDlogGenerator K lam) ∧
      ∀ P : Ideal (MvPowerSeries (β ⊕ Fin c) K), P.IsPrime → IsNonsingularAtPrime K (logFrameCoeffs K (standardBoundary β c) L) P) ∧

    (∀ n lam, HasDInvMonomialNormalForm K L φ n lam →
      (∀ i, 0 < n i ∨ lam i ≠ 0) ∧ IsUnitMulPullback K L φ (dInvMonomialGenerator K n lam) ∧
      ((∀ y : Fin c, 0 < n (Sum.inr y)) →
        ∀ P : Ideal (MvPowerSeries (β ⊕ Fin c) K), P.IsPrime → IsNonsingularAtPrime K (logFrameCoeffs K (standardBoundary β c) L) P) ∧
      ∀ y : Fin c, n (Sum.inr y) = 0 →
        coeffIdeal (logFrameCoeffs K (standardBoundary β c) L) = Ideal.span {φ (X (Sum.inr y)), φ (monomialSeries K n)} ∧
        ∀ P : Ideal (MvPowerSeries (β ⊕ Fin c) K), P.IsPrime →
          (IsSingularWithUnitDiffAtPrime K (standardBoundary β c) (logFrameCoeffs K (standardBoundary β c) L) P ↔
            φ (X (Sum.inr y)) ∈ P ∧ ∃ b : β, 0 < n (Sum.inl b) ∧ φ (X (Sum.inl b)) ∈ P) ∧
          (IsNonsingularAtPrime K (logFrameCoeffs K (standardBoundary β c) L) P ∨ IsSingularWithUnitDiffAtPrime K (standardBoundary β c) (logFrameCoeffs K (standardBoundary β c) L) P) ∧
          (IsSingularWithUnitDiffAtPrime K (standardBoundary β c) (logFrameCoeffs K (standardBoundary β c) L) P →
            ∀ b : β, 0 < n (Sum.inl b) → φ (X (Sum.inl b)) ∈ P →
              ∃ j, exteriorDeriv (logFrameDerivation K (standardBoundary β c)) (logFrameCoeffs K (standardBoundary β c) L) ![Sum.inl b, j] ∉ P) ∧
          (coeffIdeal (logFrameCoeffs K (standardBoundary β c) L) ≤ P → ∏ b : β, φ (X (Sum.inl b)) ∈ P)) ∧

    (∀ y mu lam, HasDRatioNormalForm K L φ y mu lam →
      (∀ b, 0 < mu b ∨ lam b ≠ 0) ∧ IsUnitMulPullback K L φ (dRatioGenerator K y mu lam) ∧
      ∀ P : Ideal (MvPowerSeries (β ⊕ Fin c) K), P.IsPrime → IsNonsingularAtPrime K (logFrameCoeffs K (standardBoundary β c) L) P)

end
end Foliation.CodimOne.ClosedForms
