import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SeriesEquivContinuity
open Polynomial
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.RationalApproximation

section
variable {k P Q : Type u} [Field k] [Field P] [Field Q] [Algebra k P] [Algebra k Q]

theorem adjoin_rat (ι : P →ₐ[k] Q) (b : Q) {x : Q}
    (hx : x ∈ IntermediateField.adjoin k (Set.range ι ∪ {b})) :
    ∃ G H : Polynomial P, H.eval₂ (ι : P →+* Q) b ≠ 0 ∧
      x = G.eval₂ (ι : P →+* Q) b / H.eval₂ (ι : P →+* Q) b := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | hb
    · exact ⟨C c, 1, by simp, by simp⟩
    · rw [Set.mem_singleton_iff] at hb
      exact ⟨X, 1, by simp, by simp [hb]⟩
  | algebraMap c =>
    refine ⟨C (algebraMap k P c), 1, by simp, ?_⟩
    simp
  | add x y _ _ ihx ihy =>
    obtain ⟨G1, H1, h1, rfl⟩ := ihx
    obtain ⟨G2, H2, h2, rfl⟩ := ihy
    refine ⟨G1 * H2 + G2 * H1, H1 * H2, by simp [h1, h2], ?_⟩
    rw [div_add_div _ _ h1 h2]
    simp only [eval₂_add, eval₂_mul]
    ring
  | inv x _ ihx =>
    obtain ⟨G1, H1, h1, rfl⟩ := ihx
    by_cases hG : G1.eval₂ (ι : P →+* Q) b = 0
    · exact ⟨0, 1, by simp, by simp [hG]⟩
    · exact ⟨H1, G1, hG, by rw [inv_div]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨G1, H1, h1, rfl⟩ := ihx
    obtain ⟨G2, H2, h2, rfl⟩ := ihy
    refine ⟨G1 * G2, H1 * H2, by simp [h1, h2], ?_⟩
    simp only [eval₂_mul]
    rw [div_mul_div_comm]

end

section
variable {P Q : Type u} [Field P] [Field Q] {p : ℕ} [Fact p.Prime] [CharP P p] [CharP Q p]

theorem frobenius_isRoot [IsAlgClosed P] (ι : P →+* Q) (T : Q) (e : ℕ) (G : Polynomial P) :
    ∃ G' : Polynomial P, (G'.eval₂ ι T) ^ p ^ e = G.eval₂ ι (T ^ p ^ e) := by
  have hs : Function.Surjective (iterateFrobenius P p e) := by
    intro x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos (Fact.out : p.Prime).pos e)
    exact ⟨y, by rw [iterateFrobenius_def, hy]⟩
  obtain ⟨G', hG'⟩ := Polynomial.map_surjective _ hs G
  refine ⟨G', ?_⟩
  rw [← hG', eval₂_map, ← iterateFrobenius_def (R := Q) (p := p), hom_eval₂, iterateFrobenius_def]
  congr 1
  ext c
  simp [iterateFrobenius_def]

theorem frobenius_injective {x y : Q} (e : ℕ) (h : x ^ p ^ e = y ^ p ^ e) : x = y := by
  have h0 : (x - y) ^ p ^ e = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h0)

end

section
variable {P Q : Type u} [Field P] [Field Q]

theorem exists_common_denominator {j : ℕ} (ι : P →+* Q) (T : Q) (x : Fin j → Q) (G H : Fin j → Polynomial P)
    (hH : ∀ m, (H m).eval₂ ι T ≠ 0) (hx : ∀ m, x m = (G m).eval₂ ι T / (H m).eval₂ ι T) :
    ∃ (G' : Fin j → Polynomial P) (H' : Polynomial P), H'.eval₂ ι T ≠ 0 ∧
      ∀ m, x m = (G' m).eval₂ ι T / H'.eval₂ ι T := by
  classical
  refine ⟨fun m => G m * ∏ l ∈ Finset.univ.erase m, H l, ∏ l, H l, ?_, ?_⟩
  · rw [eval₂_finsetProd]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hH l
  · intro m
    rw [hx m, eval₂_mul, eval₂_finsetProd, eval₂_finsetProd,
      ← Finset.mul_prod_erase Finset.univ (fun l => (H l).eval₂ ι T) (Finset.mem_univ m)]
    have h1 := hH m
    have h2 : ∏ l ∈ Finset.univ.erase m, (H l).eval₂ ι T ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ => hH l
    field_simp

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.RationalApproximation
