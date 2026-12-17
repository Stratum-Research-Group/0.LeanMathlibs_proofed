import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidGeneration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid

noncomputable section
open scoped BigOperators Classical
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

def GeneratedByPolytopeMonoidAnd {k : Type u} [Field k] (vk : Valuation k NNReal) {r m : ℕ} (t : Fin m → Fin r → kˣ) (S' : Finset (k × (Fin r → ℤ)))
    (q : k × (Fin r → ℤ)) : Prop :=
  ∃ (n : k × (Fin r → ℤ) → ℕ) (p : k × (Fin r → ℤ)), p ∈ polytopeMonoid vk t ∧ q.1 = p.1 * ∏ s ∈ S', s.1 ^ n s ∧ q.2 = p.2 + ∑ s ∈ S', n s • s.2

def SaturationAdjoinIsPolytopeMonoid {k : Type u} [Field k] (vk : Valuation k NNReal) [DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ (r m : ℕ) (t : Fin m → Fin r → kˣ) (S' : Finset (k × (Fin r → ℤ))), 0 < m → (∀ s ∈ S', s.1 ≠ 0) →
  (∀ c : k, GeneratedByPolytopeMonoidAnd vk t S' (c, 0) → vk c ≤ 1) →
  ∃ (m' : ℕ) (t' : Fin m' → Fin r → kˣ), 0 < m' ∧
    ∀ q : k × (Fin r → ℤ), q ∈ polytopeMonoid vk t' ↔ ∃ n : ℕ, 0 < n ∧ GeneratedByPolytopeMonoidAnd vk t S' (q.1 ^ n, n • q.2)

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r m : ℕ}

theorem pow_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {q : k × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid vk t) (n : ℕ) : (q.1 ^ n, n • q.2) ∈ polytopeMonoid vk t := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact one_mem_polytopeMonoid
  | succ n ih => rw [pow_succ, succ_nsmul]; exact mul_mem_polytopeMonoid ih hq

theorem const_mul_prod_pow_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} (T : Finset (k × (Fin r → ℤ))) (hT : ∀ s ∈ T, s ∈ polytopeMonoid vk t) (n : k × (Fin r → ℤ) → ℕ)
    {c : k} (hc : vk c ≤ 1) : (c * ∏ s ∈ T, s.1 ^ n s, ∑ s ∈ T, n s • s.2) ∈ polytopeMonoid vk t := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, mul_one]; exact const_mem_polytopeMonoid hc
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_left_comm]
    exact mul_mem_polytopeMonoid (pow_mem_polytopeMonoid (hT a (Finset.mem_insert_self a T)) (n a)) (ih fun s hs => hT s (Finset.mem_insert_of_mem hs))

theorem prod_pow_ite_mem_of_subset {α M : Type*} [CommMonoid M] {T U : Finset α} [∀ s, Decidable (s ∈ T)] (hSubset : T ⊆ U) (g : α → M) (n : α → ℕ) :
    ∏ s ∈ U, g s ^ (if s ∈ T then n s else 0) = ∏ s ∈ T, g s ^ n s := by
  rw [← Finset.prod_subset hSubset (fun x _ hx => by rw [if_neg hx, pow_zero])]
  exact Finset.prod_congr rfl (fun x hx => by rw [if_pos hx])

theorem sum_ite_mem_smul_of_subset {α M : Type*} [AddCommMonoid M] {T U : Finset α} [∀ s, Decidable (s ∈ T)] (hSubset : T ⊆ U) (g : α → M) (n : α → ℕ) :
    ∑ s ∈ U, (if s ∈ T then n s else 0) • g s = ∑ s ∈ T, n s • g s := by
  rw [← Finset.sum_subset hSubset (fun x _ hx => by rw [if_neg hx, zero_smul])]
  exact Finset.sum_congr rfl (fun x hx => by rw [if_pos hx])

theorem generatedByIntegralConstantsAnd_union_iff {t : Fin m → Fin r → kˣ} {S S' : Finset (k × (Fin r → ℤ))} (hS : ∀ s ∈ S, s ∈ polytopeMonoid vk t)
    (hgen : ∀ q ∈ polytopeMonoid vk t, GeneratedByIntegralConstantsAnd vk S q) (q : k × (Fin r → ℤ)) : GeneratedByIntegralConstantsAnd vk (S ∪ S') q ↔ GeneratedByPolytopeMonoidAnd vk t S' q := by
  constructor
  · rintro ⟨n, c, hc, h1, h2⟩
    refine ⟨n, (c * ∏ s ∈ S \ S', s.1 ^ n s, ∑ s ∈ S \ S', n s • s.2),
      const_mul_prod_pow_mem_polytopeMonoid _ (fun s hs => hS s (Finset.mem_sdiff.1 hs).1) n hc, ?_, ?_⟩
    · rw [h1, ← Finset.sdiff_union_self_eq_union, Finset.prod_union Finset.sdiff_disjoint, mul_assoc]
    · rw [h2, ← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint]
  · rintro ⟨n, p, hp, h1, h2⟩
    obtain ⟨n1, c, hc, e1, e2⟩ := hgen p hp
    refine ⟨fun s => (if s ∈ S then n1 s else 0) + (if s ∈ S' then n s else 0), c, hc, ?_, ?_⟩
    · rw [h1, e1]
      simp only [pow_add, Finset.prod_mul_distrib]
      rw [prod_pow_ite_mem_of_subset Finset.subset_union_left (fun s => s.1) n1, prod_pow_ite_mem_of_subset Finset.subset_union_right (fun s => s.1) n, mul_assoc]
    · rw [h2, e2]
      simp only [add_smul, Finset.sum_add_distrib]
      rw [sum_ite_mem_smul_of_subset Finset.subset_union_left (fun s => s.2) n1, sum_ite_mem_smul_of_subset Finset.subset_union_right (fun s => s.2) n]
end

theorem saturationAdjoinIsPolytopeMonoid_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k] (vk : Valuation k NNReal) [DiscretelyValuedBaseSubfield vk] (hM1 : PolytopeMonoidFinitelyGenerated.{u}) (hM2 : SaturationOfGeneratorsIsPolytopeMonoid.{u}) :
    SaturationAdjoinIsPolytopeMonoid vk := by
  intro r m t S' hm hS' hnc
  obtain ⟨S, hS, hgenS⟩ := hM1 k vk r m t hm
  have key := generatedByIntegralConstantsAnd_union_iff (S' := S') (fun s hs => (hS s hs).1) hgenS
  obtain ⟨m', t', hm', h⟩ := hM2 k vk r m t S S' hm hS hgenS hS' (fun c hc => hnc c ((key _).1 hc))
  exact ⟨m', t', hm', fun q => (h q).trans
    ⟨fun ⟨n, hn, hg⟩ => ⟨n, hn, (key _).1 hg⟩, fun ⟨n, hn, hg⟩ => ⟨n, hn, (key _).2 hg⟩⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
