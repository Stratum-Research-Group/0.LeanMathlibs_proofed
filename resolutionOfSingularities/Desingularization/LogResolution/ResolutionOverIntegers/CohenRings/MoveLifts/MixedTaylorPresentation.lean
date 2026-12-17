import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.PresentationFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {κ K : Type u} [Field κ] [Field K] [Algebra κ K]

structure MixedCoordinates (K : Type u) (r : ℕ) where
  m : ℕ
  e : ℕ
  X : Fin r → K
  θ : Fin m → K
  ω : Fin e → K

def MixedCoordinates.allCoords {r : ℕ} (C : MixedCoordinates K r) : Fin r ⊕ Fin C.m ⊕ Fin C.e → K :=
  Sum.elim C.X (Sum.elim C.θ C.ω)

def MixedCoordinates.finCoords {r : ℕ} (C : MixedCoordinates K r) : Fin (r + (C.m + C.e)) → K :=
  fun i => C.allCoords (Sum.map id finSumFinEquiv.symm (finSumFinEquiv.symm i))

def MixedCoordsIsPBasis (κ : Type u) [Field κ] [Algebra κ K] {r : ℕ} (C : MixedCoordinates K r) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing (ringExpChar κ) C.finCoords

def MixedCoordsIsPBasisOfChart {r : ℕ} (A : Subalgebra κ K) (C : MixedCoordinates K r) : Prop :=
  ∃ h : ∀ i, C.finCoords i ∈ A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing (ringExpChar κ) (fun i => (⟨C.finCoords i, h i⟩ : A))

def MixedCoordsHomogeneous {j r : ℕ} (G : TorusGrading κ K j) (C : MixedCoordinates K r) : Prop := ∀ a, ∃ l, C.allCoords a ∈ G.pc l

def IsMixedTaylorPresentation {r : ℕ} (C : MixedCoordinates K r) (T : K) (p : LocalPresentation κ K) : Prop :=
  p.T = T ∧ (∀ i, p.ε i = false) ∧ ∃ e : Fin C.m ⊕ Fin C.e ≃ Fin p.N,
    (∀ i, p.τ (C.X i) = MvPowerSeries.C (C.X i)) ∧
    (∀ a, p.τ (C.θ a) = MvPowerSeries.C (C.θ a) + MvPowerSeries.C T * MvPowerSeries.X (e (Sum.inl a))) ∧
    (∀ b, p.τ (C.ω b) = MvPowerSeries.C (C.ω b) + MvPowerSeries.X (e (Sum.inr b)))

def CoeffsCongrMod {σ : Type} (R : Subalgebra κ K) (T : K) (F : MvPowerSeries σ K) (f : K) : Prop :=
  ∀ d, coeff d (F - MvPowerSeries.C f) ∈ spanIn R {T}

end

section

def RingHomToPowerSeriesUniqueOnPBasis (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] {r : ℕ} (C : MixedCoordinates K r), MixedCoordsIsPBasis κ C →
  ∀ {σ : Type} [Finite σ] (τ τ' : K →+* MvPowerSeries σ K), (∀ f, constantCoeff (τ f) = f) →
    (∀ f, constantCoeff (τ' f) = f) → (∀ a, τ (C.allCoords a) = τ' (C.allCoords a)) → τ = τ'

def ExistsMixedPresentation (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] {r : ℕ} (C : MixedCoordinates K r) (T : K), MixedCoordsIsPBasis κ C →
  T ∈ Subfield.closure (Set.range C.X) → ∃ p : LocalPresentation κ K, IsMixedTaylorPresentation C T p

def MixedPresentationIsGroupLaw (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] {r : ℕ} (C : MixedCoordinates K r) (T : K) (p : LocalPresentation κ K),
  MixedCoordsIsPBasis κ C → IsMixedTaylorPresentation C T p → p.IsGroupLaw

def MixedPresentationHasCoeffsInChart (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] (A : Subalgebra κ K) {r : ℕ} (C : MixedCoordinates K r)
  (T : K) (p : LocalPresentation κ K), IsAffineChart A → MixedCoordsIsPBasisOfChart A C → MixedCoordsIsPBasis κ C → T ∈ A → IsMixedTaylorPresentation C T p →
  (∀ f ∈ A, HasCoeffsIn (A : Set K) (p.τ f)) ∧ ∀ R ∈ spec A, p.PreservesSubalgebra R

def MixedPresentationsCommute (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] (A A' : Subalgebra κ K) {r r' : ℕ}
  (C : MixedCoordinates K r) (C' : MixedCoordinates K r') (T : K) (p q : LocalPresentation κ K) (R : Subalgebra κ K),
  IsAffineChart A → IsAffineChart A' → MixedCoordsIsPBasisOfChart A C → MixedCoordsIsPBasisOfChart A' C' → MixedCoordsIsPBasis κ C → MixedCoordsIsPBasis κ C' → T ∈ A → T ∈ A' → T ≠ 0 →
  R ∈ spec A → R ∈ spec A' → IsMixedTaylorPresentation C T p → IsMixedTaylorPresentation C' T q →
  (∀ i, p.τ (C'.X i) = MvPowerSeries.C (C'.X i)) →
  (∀ a d, CoeffsCongrMod R T (q.τ (coeff d (p.τ (C'.θ a)))) (coeff d (p.τ (C'.θ a)))) →
  PresentationsCommute R p q

def TorusCommutesWithMixedPresentation (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] {j : ℕ} (G : TorusGrading κ K j) (tor : LocalPresentation κ K)
  (A : Subalgebra κ K) {r : ℕ} (C : MixedCoordinates K r) (T : K) (p : LocalPresentation κ K) (R : Subalgebra κ K),
  IsTorusPresentation G tor → IsAffineChart A → MixedCoordsIsPBasisOfChart A C → MixedCoordsIsPBasis κ C → T ∈ A → T ≠ 0 → R ∈ spec A →
  MixedCoordsHomogeneous G C → (∃ l, T ∈ G.pc l) → IsMixedTaylorPresentation C T p → PresentationsCommute R tor p

def TorusMixedPresentationLogSubmersive (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] {j : ℕ} (F : TorusVarietyWithBoundary κ K j) (tor : LocalPresentation κ K)
  (A : Subalgebra κ K) {r : ℕ} (C : MixedCoordinates K r) (T : K) (p : LocalPresentation κ K) (R : Subalgebra κ K),
  IsTorusPresentation F.G tor → IsAffineChart A → MixedCoordsIsPBasisOfChart A C → MixedCoordsIsPBasis κ C → T ∈ A → R ∈ spec A → R ∈ F.X →
  MixedCoordsHomogeneous F.G C → (∃ l, T ∈ F.G.pc l) →
  (∃ (w : Fin r → Fin j → ℤ) (s : Fin r → Fin j), (∀ i, C.X i ∈ F.G.pc (w i)) ∧
    ∀ i i', w i (s i') = if i = i' then 1 else 0) →
  IsMixedTaylorPresentation C T p → IsUnitIn R T → (∀ i, IsUnitIn R (C.X i)) → (1 : K) ∈ F.π R →
  IsLogSubmersive (pullback F.X F.π) R (wordExpansion [tor, p])

def MixedPresentationsReparametrizeOfEqDims (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] (A A' : Subalgebra κ K) {r r' : ℕ}
  (C : MixedCoordinates K r) (C' : MixedCoordinates K r') (T : K) (p p' : LocalPresentation κ K) (R : Subalgebra κ K),
  IsAffineChart A → IsAffineChart A' → MixedCoordsIsPBasisOfChart A C → MixedCoordsIsPBasisOfChart A' C' → MixedCoordsIsPBasis κ C → MixedCoordsIsPBasis κ C' → T ∈ A → T ∈ A' → T ≠ 0 →
  R ∈ spec A → R ∈ spec A' → IsMixedTaylorPresentation C T p → IsMixedTaylorPresentation C' T p' → C.m = C'.m → C.e = C'.e →
  (∀ i, p'.τ (C.X i) = MvPowerSeries.C (C.X i)) → (∀ a, CoeffsCongrMod R T (p'.τ (C.θ a)) (C.θ a)) →
  ∃ c, IsReparametrization R c ∧ ∀ f, p'.τ f = subst c (p.τ f)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
