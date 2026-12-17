import Foliation.Curves.Local.NormalModule.ReplaceDenseBlock
import Foliation.Curves.Local.NormalModule.ChartFrameDecomposition

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

def EventuallyXPowMulMemBlockAlgebra (C : ℝ) : Prop :=
  S.IsCoeffBound C → ∃ rho0 : ℝ, ∀ zd : BlockData Ω S.trdeg, S.IsValidDenseData zd → rho0 < S.minDenseExponent zd →
    ∀ h ∈ S.coeffDerivativeSet, F.valuePow C * h ∈ S.denseHenselAlgebra zd

def AdmissibleChartsExist (C Ca : ℝ) : Prop :=
  S.IsCoeffBound C → (Ca = 0 ∨ Ca = C) → (∀ l, ((-Ca : ℝ) : EReal) ≤ addVal (S.denseBlock l)) →
  ∀ Top : Finset Ω, (↑Top : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K) →
    ∃ rho0 : ℝ, 0 ≤ rho0 ∧ ∀ zd : BlockData Ω S.trdeg, S.IsValidDenseData zd → rho0 < S.minDenseExponent zd →
      (∀ h ∈ S.coeffDerivativeSet, F.valuePow C * h ∈ S.denseHenselAlgebra zd) ∧ (↑Top : Set Ω) ⊆ S.denseHenselAlgebra zd ∧
      ∀ Q : S.LowerLevelRequirements, Q.IsValid →
        ∃ c : TowerChart F S.towerSnocDense, S.IsAdmissibleChart C Ca zd c ∧ Q.IsMetBy c.restrict ∧ (↑Top : Set Ω) ⊆ c.stageRing S.towerSnocDense.numBlocks

def ExistsBasisNearCompanion : Prop :=
  S.IsStandard → S.IsDerivationBounded → (∀ l, ‖S.denseBlock l‖ ≤ 1) → ∀ hext : ExtendsDerivation S.derivation S.extendedDerivation,
  ∀ (ω : Module.Dual Ω S.relativeDerivations) (T : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω) (α : Fin S.trdeg → Ω),
    (∀ i l, T i l ∈ completionIn K) → IsUnit T.det →
    (∀ i : Fin S.trdeg, (S.normalConnection hext)^[i] ω = ∑ l, T i l • S.relativeDifferentialDense l) →
    (S.normalConnection hext)^[S.trdeg] ω = -∑ q : Fin S.trdeg, α q • (S.normalConnection hext)^[q] ω →
    ∀ Λ0 : ℝ, ∃ znew : Fin S.trdeg → Ω, (S.withDenseBlock znew).IsStandard ∧
      LinearIndependent Ω (S.withDenseBlock znew).relativeDifferentialDense ∧
      Submodule.span Ω (Set.range (S.withDenseBlock znew).relativeDifferentialDense) = ⊤ ∧
      (∃ Bnew : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω, ∀ i,
        S.normalConnection hext ((S.withDenseBlock znew).relativeDifferentialDense i) = ∑ q, Bnew i q • (S.withDenseBlock znew).relativeDifferentialDense q) ∧
      ∀ Bnew : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω,
        (∀ i, S.normalConnection hext ((S.withDenseBlock znew).relativeDifferentialDense i) = ∑ q, Bnew i q • (S.withDenseBlock znew).relativeDifferentialDense q) →
        ∀ i q, (Λ0 : EReal) < addVal (Bnew i q - companion α i q)

def BlockAndBoundAfterBasisChange : Prop :=
  S.IsStandard → 0 < S.trdeg →
    S.IsInfiniteBreadthBlock ∧ ∀ C0 : ℝ, C0 ∈ divisibleValueGroup K →
      ∃ C : ℝ, S.IsCoeffBound C ∧ C0 ≤ C ∧ ∀ l, ((-C : ℝ) : EReal) ≤ addVal (S.denseBlock l)

end DenseBlockData

end Foliation.Curves.Local.NormalModule
