import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleAnnihilators
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Etale.Basic

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.LogMonomials

theorem exists_not_mem_mul_mem_map_of_etale {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
    (P A : Type u) [CommRing P] [CommRing A] [Algebra vk.integer P] [Algebra.FiniteType vk.integer P] [Algebra P A] [Algebra.Etale P A]
    (I : Ideal P) [IsDomain (P ⧸ I)] [IsIntegrallyClosed (P ⧸ I)] (𝔭 : Ideal A) [h𝔭 : 𝔭.IsPrime]
    (hI : I.map (algebraMap P A) ≤ 𝔭) (a b s : A) (hs : s ∉ 𝔭) (h : s * (a * b) ∈ I.map (algebraMap P A)) :
    ∃ t, t ∉ 𝔭 ∧ (t * a ∈ I.map (algebraMap P A) ∨ t * b ∈ I.map (algebraMap P A)) := by
  set J := I.map (algebraMap P A) with hJ
  have : Algebra.Etale (P ⧸ I) (A ⧸ J) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm
  have : Algebra.FiniteType vk.integer (P ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ vk.integer I) Ideal.Quotient.mk_surjective
  have hpr : (𝔭.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hmem : ∀ x : A, Ideal.Quotient.mk J x ∈ 𝔭.map (Ideal.Quotient.mk J) ↔ x ∈ 𝔭 :=
    fun x => Ideal.mem_quotient_iff_mem hI
  obtain ⟨t, ht, h2⟩ := exists_not_mem_mul_eq_zero_of_etale vk (P ⧸ I) (A ⧸ J) (𝔭.map (Ideal.Quotient.mk J))
    (Ideal.Quotient.mk J a) (Ideal.Quotient.mk J b) (Ideal.Quotient.mk J s)
    (fun h' => hs ((hmem s).1 h'))
    (by rw [← map_mul, ← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 h)
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨t, fun h' => ht ((hmem t).2 h'), ?_⟩
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem] at h2
  exact h2

end Desingularization.SemistableReduction.LevelSubrings.LogMonomials
