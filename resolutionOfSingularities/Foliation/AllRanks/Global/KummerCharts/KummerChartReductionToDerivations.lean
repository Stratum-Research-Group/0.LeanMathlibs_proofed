import Foliation.AllRanks.Global.KummerCharts.KummerGroupPermutesValuations

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section K7

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def KummerGroupConjugatesDerivations (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (A : Subalgebra k E)
    (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : Prop :=
  IsKummerDatum K A piA G m h e → ∀ σ : KummerGroup K G m h e,
    ∀ θ : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e),
      θ ∈ foliationOn K F (kummerChart K A G m h e) →
      (∀ y ∈ kummerChartExtIdeal K A piA G m h e, θ y ∈ kummerChartExtIdeal K A piA G m h e) →
      ∃ θ' : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e),
        θ' ∈ foliationOn K F (kummerChart K A G m h e) ∧
        (∀ y ∈ kummerChartExtIdeal K A piA G m h e, θ' y ∈ kummerChartExtIdeal K A piA G m h e) ∧
        ∀ x y : kummerChart K A G m h e, (y : E) = kummerAct σ x → ((θ' y : kummerChart K A G m h e) : E) = kummerAct σ (θ x)

theorem kummerGroupActsOnChart_of_conjugatesDerivations (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (A : Subalgebra k E)
    (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ)
    (hc : KummerGroupConjugatesDerivations K F A piA G m h e) : KummerGroupActsOnChart K F A piA G m h e := by
  intro hD σ
  exact ⟨fun x hx => kummerAct_mem_kummerChart K A G m h e hD.mem_functionField σ hx,
    fun x y hxy hx => kummerAct_mem_kummerChartExtIdeal K A piA G m h e hD.mem_functionField σ x y hxy hx,
    hc hD σ,
    fun μ hμ hcen => exists_isDivisorial_centred_comp_kummerAct K A piA G m h e hD σ μ hμ hcen⟩

end K7

def KummerGroupConjugatesDerivationsForAll : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ), KummerGroupConjugatesDerivations K F A piA G m h e

theorem kummerChartElementaryProperties_of_conjugatesDerivations (hc : KummerGroupConjugatesDerivationsForAll.{u}) : KummerChartElementaryProperties.{u} := by
  intro k E _ _ _ K F A piA r' t G m h e
  exact ⟨kummerExtension_finite_isGalois_kummerCharacter_injective K G m h e, kummerChartNormalFiniteEtaleOff K A piA G m h e, kummerChartBaseChangeOpen K A piA G m h e,
    kummerChartChangeOfTrivialization K A piA G m h e, kummerChartFiniteEtaleOfUnits K A piA G m h e,
    kummerGroupActsOnChart_of_conjugatesDerivations K F A piA G m h e (hc k E K F A piA G m h e)⟩

end Foliation.AllRanks.Global.KummerCharts
