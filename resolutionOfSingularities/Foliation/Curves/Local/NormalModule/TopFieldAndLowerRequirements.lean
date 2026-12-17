import Foliation.Curves.Local.NormalModule.DenseBlockData

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

noncomputable abbrev denseTopField : IntermediateField k Ω := S.towerSnocDense.stageField F S.towerSnocDense.numBlocks

noncomputable def partialDenseCoordinate (c : TowerChart F S.towerSnocDense) (q : Fin S.trdeg) : Derivation k S.denseTopField S.denseTopField :=
  c.basisDerivation (.inr (.inr (S.tower.lastIdx S.denseBlock q)))

def InXPowMulChart (c : TowerChart F S.towerSnocDense) (N : ℝ) (h : Ω) : Prop := F.valuePow (-N) * h ∈ c.stageRing S.towerSnocDense.numBlocks

noncomputable def frameLogDerivative (i : Fin F.valueRank) : Ω := S.derivationFn (F.valueCoord i) / F.valueCoord i

noncomputable def frameDerivative (j : Fin F.residueTrdeg) : Ω := S.derivationFn (F.residueCoord j)

noncomputable def baseDerivationOrder : EReal := (⨅ i, addVal (S.frameLogDerivative i)) ⊓ ⨅ j, addVal (S.frameDerivative j)

structure LowerLevelRequirements where
  requiredElements : ℕ → (S.tower.Index → Ω × ℝ) → Finset Ω
  exponents : ℕ → (S.tower.Index → Ω × ℝ) → Finset ℝ
  positiveExponents : ℕ → (S.tower.Index → Ω × ℝ) → Finset ℝ
  residueConstants : ℕ → (S.tower.Index → Ω × ℝ) → Finset Ω
  admissibleData : (b : Fin S.tower.numBlocks) → (S.tower.Index → Ω × ℝ) → Set (BlockData Ω (S.tower.blockLen b))

variable {S}

def LowerLevelRequirements.IsValid (Q : S.LowerLevelRequirements) : Prop :=
  (∀ j, DependsOnlyAbove j (Q.requiredElements j) ∧ DependsOnlyAbove j (Q.exponents j) ∧ DependsOnlyAbove j (Q.positiveExponents j) ∧ DependsOnlyAbove j (Q.residueConstants j)) ∧
  (∀ j d, (↑(Q.requiredElements j d) : Set Ω) ⊆ normLeOneIn (S.tower.stageField F j)) ∧
  (∀ j d, ∀ e ∈ Q.exponents j d, e ∈ divisibleValueGroup K) ∧
  (∀ j d, ∀ e ∈ Q.positiveExponents j d, e ∈ divisibleValueGroup K ∧ 0 < e) ∧
  (∀ j d, (↑(Q.residueConstants j d) : Set Ω) ⊆ residueCoordAlgClosure F) ∧
  (∀ b : Fin S.tower.numBlocks, DependsOnlyAbove (b.val + 1) (Q.admissibleData b)) ∧
  (∀ b d, ∀ db ∈ Q.admissibleData b d, IsBlockData K (S.tower.stageField F b) (S.tower.generator b) db) ∧
  (∀ b d (g0 rho0 : ℝ), 0 < g0 → ∃ db ∈ Q.admissibleData b d, IsFineForThresholds (S.tower.stageField F b) (S.tower.generator b) db g0 rho0)

def LowerLevelRequirements.IsMetBy (Q : S.LowerLevelRequirements) (c : TowerChart F S.tower) : Prop :=
  (∀ b : Fin S.tower.numBlocks, c.blockData b ∈ Q.admissibleData b c.dataPairs) ∧
  ∀ j ≤ S.tower.numBlocks, (↑(Q.requiredElements j c.dataPairs) : Set Ω) ⊆ c.stageRing j ∧ (∀ e ∈ Q.exponents j c.dataPairs, e ∈ c.lattice) ∧
    (∀ e ∈ Q.positiveExponents j c.dataPairs, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧ (↑(Q.residueConstants j c.dataPairs) : Set Ω) ⊆ c.residueField

end DenseBlockData

end Foliation.Curves.Local.NormalModule
