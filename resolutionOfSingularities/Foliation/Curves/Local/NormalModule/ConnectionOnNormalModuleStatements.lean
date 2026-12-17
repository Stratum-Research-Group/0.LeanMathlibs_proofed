import Foliation.Curves.Local.NormalModule.ConnectionOnNormalModuleDefs

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable (S : DenseBlockData F)

def DhatExtendsCommutesGalois : Prop :=
  S.IsStandard → S.IsDerivationBounded →
    ExtendsDerivation S.derivation S.extendedDerivation ∧ (∀ h ∈ completionIn K, S.extendedDerivation h ∈ completionIn K) ∧
    ∀ σ ∈ decompositionGroup K, ∀ h h' : Ω, ContinuousGaloisMaps K σ h h' → ContinuousGaloisMaps K σ (S.extendedDerivation h) (S.extendedDerivation h')

def RestrictInjectiveIsCompl : Prop :=
  S.IsStandard → (∀ θ ∈ boundedDerivations k Ω, derivationRestrictKa K θ = 0 → θ = 0) ∧ IsCompl (boundedDerivationsRestricted K) S.relativeDerivations

def AnnihilatorFinrankRestrictBijective : Prop :=
  S.IsStandard → S.IsDerivationBounded →
    FiniteDimensional Ω (normalSubmodule K) ∧ Module.finrank Ω (normalSubmodule K) = S.trdeg ∧
    Function.Bijective (fun ω : normalSubmodule K => S.restrictToRelative (ω : DerivationDual k (algClosureInCompletion K) Ω)) ∧
    ∀ hext : ExtendsDerivation S.derivation S.extendedDerivation, ∀ ω ∈ normalSubmodule K, lieDeriv hext ω ∈ normalSubmodule K

def NablaIsConnection : Prop :=
  S.IsStandard → S.IsDerivationBounded → ∀ hext : ExtendsDerivation S.derivation S.extendedDerivation,
    (∀ ω ∈ normalSubmodule K, S.normalConnection hext (S.restrictToRelative ω) = S.restrictToRelative (lieDeriv hext ω)) ∧
    ∃ nab : Module.Dual Ω S.relativeDerivations →+ Module.Dual Ω S.relativeDerivations,
      (∀ lam, nab lam = S.normalConnection hext lam) ∧ IsConnection S.extendedDerivation nab

def NablaDzEqMatrix : Prop :=
  S.IsStandard → S.IsDerivationBounded → ∀ hext : ExtendsDerivation S.derivation S.extendedDerivation,
    ∀ l, S.normalConnection hext (S.relativeDifferentialDense l) = ∑ q, S.connectionEntry l q • S.relativeDifferentialDense q

def GaloisFixedEqKhatMatrixEntries : Prop :=
  S.IsStandard → S.IsDerivationBounded → fixedByDecompositionGroup K = completionIn K ∧ ∀ l q, S.connectionEntry l q ∈ completionIn K

def CyclicVectorCompanionData : Prop :=
  S.IsStandard → S.IsDerivationBounded → ∀ hext : ExtendsDerivation S.derivation S.extendedDerivation,
    (∀ h ∈ completionIn K, S.extendedDerivation h ∈ completionIn K) ∧ (∃ h ∈ completionIn K, S.extendedDerivation h ≠ 0) ∧
    (LinearIndependent Ω S.relativeDifferentialDense ∧ Submodule.span Ω (Set.range S.relativeDifferentialDense) = ⊤) ∧
    (∀ c : Fin S.trdeg → Ω, (∀ l, c l ∈ completionIn K) → ∃ c' : Fin S.trdeg → Ω, (∀ l, c' l ∈ completionIn K) ∧
      S.normalConnection hext (∑ l, c l • S.relativeDifferentialDense l) = ∑ l, c' l • S.relativeDifferentialDense l) ∧
    ∃ (ω : Module.Dual Ω S.relativeDerivations) (T : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω) (α : Fin S.trdeg → Ω),
      (∀ i l, T i l ∈ completionIn K) ∧ IsUnit T.det ∧ (∀ i l, T⁻¹ i l ∈ completionIn K) ∧
      (∀ i : Fin S.trdeg, (S.normalConnection hext)^[i] ω = ∑ l, T i l • S.relativeDifferentialDense l) ∧
      (∀ q, α q ∈ completionIn K) ∧
      (S.normalConnection hext)^[S.trdeg] ω = -∑ q : Fin S.trdeg, α q • (S.normalConnection hext)^[q] ω ∧
      (∀ i : Fin S.trdeg, S.normalConnection hext ((S.normalConnection hext)^[i] ω) =
        matAct (companion α) (fun j : Fin S.trdeg => (S.normalConnection hext)^[j] ω) i) ∧
      (newtonSlopeOfCoeffs α = ⊤ ∨ ∃ s ∈ divisibleValueGroup K, newtonSlopeOfCoeffs α = (s : EReal))

def ResidueCompanionNilpotentIff : Prop :=
  S.IsStandard →
  ∀ (α : Fin S.trdeg → Ω) (zd : BlockData Ω S.trdeg) (C s0 M σ etaF : ℝ),
    1 ≤ S.trdeg → s0 ∈ divisibleValueGroup K → (s0 : EReal) ≤ newtonSlopeOfCoeffs α →
    (∀ i : Fin S.trdeg, zd.radius i = M + (i : ℝ) * s0) → 0 ≤ C → σ ≤ etaF →
    (∀ i q, ((gapBound S.trdeg s0 : ℝ) : EReal) < addVal (S.connectionEntry i q - companion α i q)) →
    (∀ i q, ((S.minDenseExponent zd - etaF - C : ℝ) : EReal) ≤ addVal (S.approxConnectionEntry zd i q - S.connectionEntry i q)) →
    (∀ i q, ((S.minDenseExponent zd - 2 * C - σ : ℝ) : EReal) ≤
      addVal (S.denseEval zd C (S.approxConnectionEntry zd i q) - S.approxConnectionEntry zd i q)) →
    (S.trdeg : ℝ) * |s0| < M - lossBound S.trdeg s0 C etaF →
    (∀ i q, 0 ≤ addVal (S.normalizedEvalConnection zd C s0 i q)) ∧
    (∀ i q, S.residueConnectionMatrix zd C s0 i q ∈ residueCoordAlgClosure F ∧ 0 < addVal (S.normalizedEvalConnection zd C s0 i q - S.residueConnectionMatrix zd C s0 i q)) ∧
    S.residueConnectionMatrix zd C s0 = companion (residueNormalizedCoeffs F α s0) ∧
    (¬ IsNilpotent (S.residueConnectionMatrix zd C s0) ↔ newtonSlopeOfCoeffs α = (s0 : EReal))

end DenseBlockData

end

end Foliation.Curves.Local.NormalModule
