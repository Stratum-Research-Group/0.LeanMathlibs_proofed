import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

variable (k : Type u) [Field k] (p : ℕ)

structure GroundField (K : Type u) [Field K] (v : Valuation K ℝ≥0) where
  kap : Subfield K
  e : ℕ
  s : Fin e → kap
  pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s
  fg : ∃ S : Finset K, Subfield.closure ((kap : Set K) ∪ (S : Set K)) = ⊤
  triv : ∀ c ∈ kap, c ≠ 0 → v c = 1

def seqOfFin {K : Type u} [Field K] {n : ℕ} (t : Fin n → K) (m : ℕ) : K := if h : m < n then t ⟨m, h⟩ else 0

structure ValuedPBasisFrame {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (G : GroundField p K v) {n : ℕ}
    (t : Fin n → K) (s e' : ℕ) : Prop where
  vff : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1
  thick : Desingularization.LogResolution.ThickLocalUniformization.IsThick p v
  sep : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t
  gr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s
  le : s ≤ n
  lay : ∃ e0 d0 r : ℕ, e0 + e' = G.e ∧ s = e0 + d0 + r ∧ s + e' < n ∧
    (∀ i : Fin G.e, (G.s i : K) = if (i : ℕ) < e0 then seqOfFin t i else seqOfFin t (s + ((i : ℕ) - e0))) ∧
    (∀ c : ((Fin d0 →₀ ℕ) × (Fin r →₀ ℕ)) →₀ K, (∀ ab, c ab ∈ G.kap) → ∀ hc : c ≠ 0,
      v (c.sum fun ab x => x * (∏ i : Fin d0, seqOfFin t (e0 + (i : ℕ)) ^ ab.1 i) *
          ∏ i : Fin r, seqOfFin t (e0 + d0 + (i : ℕ)) ^ ab.2 i) =
        c.support.sup' (Finsupp.support_nonempty_iff.mpr hc)
          fun ab => v (∏ i : Fin r, seqOfFin t (e0 + d0 + (i : ℕ)) ^ ab.2 i)) ∧
    ∀ b : Fin r → ℤ, v (∏ i : Fin r, seqOfFin t (e0 + d0 + (i : ℕ)) ^ b i) = 1 → b = 0

end Desingularization.LogResolution.AlgClosedValuedFields
