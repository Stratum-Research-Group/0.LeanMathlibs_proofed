import Mathlib
import Foliation.AllRanks.Global.Stages.StageSystemAssembly

universe u

namespace Foliation.AllRanks.Global.Stages

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution

def RootChartEtaleBaseChange : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (B C : Subalgebra k E) (J : Set E) (ph s : E) (e : ℕ),
    IsNormalDomE B → IsNormalDomE C → (∃ I : Ideal B, J = idealSet I) → ph ∈ J → ph ≠ 0 → 0 < e → s ^ e = ph →
    ∀ P : Ideal (rootChart C (spanIn C J) ph s), P.IsPrime → IsEtaleOverAt B C (idealSet P ∩ (C : Set E)) →
      IsEtaleOverAt (rootChart B J ph s) (rootChart C (spanIn C J) ph s) (idealSet P)

def AdjoinUnitRootEtaleNormal : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (R : Subalgebra k E) (uu l : E) (e : ℕ),
    IsNormalDomE R → uu ∈ R → uu⁻¹ ∈ R → 0 < e → l ^ e = uu →
    IsEtaleOver R (Algebra.adjoin k ((R : Set E) ∪ {l})) ∧ IsNormalDomE (Algebra.adjoin k ((R : Set E) ∪ {l}))

def RootChartFibreEtale : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (B B' : Subalgebra k E) (σ : E ≃ₐ[K] E) (J J' : Set E) (ph ph' s s' : E) (e : ℕ),
    IsNormalDomE B → IsNormalDomE B' → (∃ I : Ideal B, J = idealSet I) → (∃ I' : Ideal B', J' = idealSet I') →
    ph ∈ J → ph ≠ 0 → ph' ∈ J' → ph' ≠ 0 → 0 < e → s ^ e = ph → s' ^ e = ph' →
    IsNormalDomE (fibreProductNormalization K B B' σ) → IsNormalDomE (rootChart B J ph s) → IsNormalDomE (rootChart B' J' ph' s') →
    (∀ P : Ideal (fibreProductNormalization K B B' σ), P.IsPrime →
      IsEtaleOverAt B (fibreProductNormalization K B B' σ) (idealSet P) ∧ IsEtaleOverAt (autImage K σ B') (fibreProductNormalization K B B' σ) (idealSet P)) →
    spanIn (fibreProductNormalization K B B' σ) J = spanIn (fibreProductNormalization K B B' σ) (σ '' J') →
    ∀ P'' : Ideal (fibreProductNormalization K (rootChart B J ph s) (rootChart B' J' ph' s') σ), P''.IsPrime →
      IsEtaleOverAt (rootChart B J ph s) (fibreProductNormalization K (rootChart B J ph s) (rootChart B' J' ph' s') σ) (idealSet P'') ∧
      IsEtaleOverAt (autImage K σ (rootChart B' J' ph' s')) (fibreProductNormalization K (rootChart B J ph s) (rootChart B' J' ph' s') σ) (idealSet P'')

end Foliation.AllRanks.Global.Stages
