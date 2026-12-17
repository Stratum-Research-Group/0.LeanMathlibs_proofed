import Foliation.AllRanks.Local.Slicing.KummerSubfieldSetup
import Foliation.AllRanks.Local.Slicing.BoundaryRegularLocal
import Foliation.AllRanks.Local.GradedData.KummerPrimesAndCoefficients

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts Local.Slicing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem radical_prime_elementwise_of_isWeakKummerData (K : IntermediateField k E) [CharZero k] [IsAlgClosed E] (O : Subalgebra k E)
    (hOK : ∀ x ∈ O, x ∈ K) [IsLocalRing O] [IsNoetherianRing O] [IsIntegrallyClosed O]
    (hfrac : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) {r m : ℕ} (G n : Fin r → E)
    (hW : IsWeakKummerData K O G n m) (i : Fin r) :
    (∀ a ∈ O, ∀ b ∈ O, (∃ N : ℕ, ∃ c ∈ O, (a * b) ^ N = c * G i) →
      (∃ N : ℕ, ∃ c ∈ O, a ^ N = c * G i) ∨ (∃ N : ℕ, ∃ c ∈ O, b ^ N = c * G i)) ∧
    ¬ ∃ c ∈ O, (1 : E) = c * G i := by
  classical
  obtain ⟨hm, hG, hn, hM⟩ := hW
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : NeZero (m : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m E)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos m E hm))
  have hζ : IsPrimitiveRoot ζ m := (Polynomial.isRoot_cyclotomic_iff).1 hζr
  have hS := setup_kummerField K O hOK hfrac hm hζ G n hG hn
  obtain ⟨M, hMmax⟩ := Ideal.exists_maximal (Statement.RationalCharts.kummerNormalization K O n m)
  have hOP : ∀ z, z ∈ Local.Slicing.kummerNormalization K O n m ↔ algebraMap (kummerField K n m) E z ∈ Statement.RationalCharts.kummerNormalization K O n m := fun _ => Iff.rfl
  have hsurj : ∀ p ∈ Statement.RationalCharts.kummerNormalization K O n m, ∃ z, algebraMap (kummerField K n m) E z = p := fun p hp => ⟨⟨p, hp.2⟩, rfl⟩
  have hWk : Local.GradedData.PartOfRegularParametersAt (kummerGenerators K n m) (Local.Slicing.kummerNormalization K O n m)
      (M.comap (Curves.LocalToGlobal.equivOfEmbedding (algebraMap (kummerField K n m) E) (Local.Slicing.kummerNormalization K O n m) (Statement.RationalCharts.kummerNormalization K O n m) hOP hsurj)) :=
    (partOfRegularParametersAt_iff_isPartOfRegularSystem _ _ _ hOP hsurj M (kummerGenerators K n m)).2 (hM M hMmax)
  obtain ⟨pp, hpp, -, hrad, -⟩ := Local.GradedData.kummerBranchPrimesDistinct k K (kummerField K n m) (baseSubalgebra K O) r m (kummerRadicands K O hOK G hG)
    (kummerGenerators K n m) (kummerRootOfUnity K n m ζ hζ.pow_eq_one) (Local.Slicing.kummerNormalization K O n m) _ hS hWk
  let g : baseSubalgebra K O := ⟨kummerRadicands K O hOK G hG i, hG i⟩
  have hr : (Ideal.span {g}).radical = pp i := hrad i g rfl
  have hprime : (Ideal.span {g}).radical.IsPrime := hr ▸ hpp i
  let emb : ∀ a ∈ O, baseSubalgebra K O := fun a ha => ⟨⟨a, hOK a ha⟩, ha⟩
  have hmem : ∀ a (ha : a ∈ O), emb a ha ∈ (Ideal.span {g}).radical ↔ ∃ N : ℕ, ∃ c ∈ O, a ^ N = c * G i := by
    intro a ha
    constructor
    · rintro ⟨N, hN⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hN
      refine ⟨N, ((c : K) : E), c.2, ?_⟩
      have h := congrArg (fun z : baseSubalgebra K O => ((z : K) : E)) hc
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul] at h
      exact h.symm
    · rintro ⟨N, c, hc, he⟩
      refine ⟨N, Ideal.mem_span_singleton'.2 ⟨emb c hc, ?_⟩⟩
      apply Subtype.ext; apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul]
      exact he.symm
  refine ⟨fun a ha b hb hab => ?_, fun ⟨c, hc, he⟩ => ?_⟩
  · have hab' : emb a ha * emb b hb ∈ (Ideal.span {g}).radical := by
      have e : emb a ha * emb b hb = emb (a * b) (O.mul_mem ha hb) := rfl
      rw [e, hmem]; exact hab
    rcases hprime.mem_or_mem hab' with h | h
    · exact Or.inl ((hmem a ha).1 h)
    · exact Or.inr ((hmem b hb).1 h)
  · apply hprime.ne_top
    rw [Ideal.eq_top_iff_one]
    have e : (1 : baseSubalgebra K O) = emb 1 O.one_mem := rfl
    rw [e, hmem]
    exact ⟨1, c, hc, by rw [one_pow]; exact he⟩

end Foliation.AllRanks.Global.EtaleSpreading
