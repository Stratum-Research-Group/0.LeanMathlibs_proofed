import Desingularization.LogResolution.ThickLocalUniformization.BoundedMultipliers
open scoped NNReal
open MvPolynomial
universe u
namespace Desingularization.LogResolution.ThickLocalUniformization
namespace FrobeniusComponents

section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] {D : ℕ}

noncomputable def frobeniusEval (p : ℕ) [Fact p.Prime] [CharP K p] (t : Fin D → K) : MvPolynomial (Fin D) K →+* K :=
  eval₂Hom (frobenius K p) t

theorem exists_frobeniusEval_eq_ofComponents_and_pderiv (t : Fin D → K) (g : MvPolynomial (Fin D) K) :
    ∃ a : (Fin D → Fin p) → K, frobeniusEval p t g = ofComponents p t a ∧
      ∀ i, t i * frobeniusEval p t (pderiv i g) = ofComponents p t fun I => ((I i : ℕ) : K) * a I := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    let J : Fin D → Fin p := fun l => ⟨n l % p, Nat.mod_lt _ hp.out.pos⟩
    let b : K := c * ∏ l, t l ^ (n l / p)
    have e : frobeniusEval p t (monomial n c) = (∏ l, t l ^ (J l : ℕ)) * b ^ p := by
      simp only [frobeniusEval, eval₂Hom_monomial, frobenius_def, b, J, mul_pow, ← Finset.prod_pow, ← pow_mul]
      rw [Finsupp.prod_fintype _ _ (by simp), mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← pow_add, mul_comm, Nat.mod_add_div]
    refine ⟨fun I => if I = J then b else 0, ?_, fun i => ?_⟩
    · rw [ofComponents_eq_of_eq_zero_of_ne t J _ (fun I hI => if_neg hI), if_pos rfl, e]
    · rw [ofComponents_eq_of_eq_zero_of_ne t J _ (fun I hI => by simp [hI])]
      simp only [if_true]
      rw [mul_pow, natCast_pow_char]
      have h1 : frobeniusEval p t (X i * pderiv i (monomial n c)) = t i * frobeniusEval p t (pderiv i (monomial n c)) := by
        rw [map_mul]; simp [frobeniusEval]
      have h2 : ((J i : ℕ) : K) = (n i : K) := (CharP.cast_eq_mod K p (n i)).symm
      rw [← h1, X_mul_pderiv_monomial, map_nsmul, e, nsmul_eq_mul, h2]
      ring
  | add g g' hg hg' =>
    obtain ⟨a, ha, ha'⟩ := hg
    obtain ⟨b, hb, hb'⟩ := hg'
    refine ⟨fun I => a I + b I, by rw [map_add, ha, hb, ofComponents_add], fun i => ?_⟩
    rw [map_add, map_add, mul_add, ha', hb', ← ofComponents_add]
    exact congrArg _ (funext fun I => by ring)

variable {t : Fin D → K}

theorem ofComponents_injective (ht : IsPBasis p t) {a b : (Fin D → Fin p) → K} (h : ofComponents p t a = ofComponents p t b) : a = b := by
  obtain ⟨a₀, -, hu⟩ := ht (ofComponents p t a)
  rw [hu a rfl, hu b h]

theorem frobeniusEval_surjective (ht : IsPBasis p t) (f : K) : ∃ g, frobeniusEval p t g = f := by
  obtain ⟨a, ha, -⟩ := ht f
  refine ⟨∑ I : Fin D → Fin p, (∏ l, X l ^ (I l : ℕ)) * C (a I), ?_⟩
  rw [ha]
  simp [frobeniusEval, map_sum, map_prod, frobenius_def]

theorem frobeniusEval_pderiv_eq_of_frobeniusEval_eq (ht : IsPBasis p t) (i : Fin D) {g g' : MvPolynomial (Fin D) K} (h : frobeniusEval p t g = frobeniusEval p t g') :
    frobeniusEval p t (pderiv i g) = frobeniusEval p t (pderiv i g') := by
  obtain ⟨a, ha, ha'⟩ := exists_frobeniusEval_eq_ofComponents_and_pderiv (p := p) t g
  obtain ⟨b, hb, hb'⟩ := exists_frobeniusEval_eq_ofComponents_and_pderiv (p := p) t g'
  have : a = b := ofComponents_injective ht (by rw [← ha, ← hb, h])
  subst this
  exact mul_left_cancel₀ (ne_zero_of_isPBasis ht i) (by rw [ha', hb'])

theorem exists_derivation_frobeniusEval_pderiv (ht : IsPBasis p t) (i : Fin D) :
    ∃ d : Derivation ℤ K K, ∀ g, d (frobeniusEval p t g) = frobeniusEval p t (pderiv i g) := by
  choose s hs using frobeniusEval_surjective ht
  have hd : ∀ g, frobeniusEval p t (pderiv i (s (frobeniusEval p t g))) = frobeniusEval p t (pderiv i g) := fun g => frobeniusEval_pderiv_eq_of_frobeniusEval_eq ht i (hs _)
  let d₀ : K →+ K := AddMonoidHom.mk' (fun f => frobeniusEval p t (pderiv i (s f))) fun x y => by
    have := hd (s x + s y)
    rw [map_add, hs, hs] at this
    rw [this, map_add, map_add]
  refine ⟨Derivation.mk' d₀.toIntLinearMap fun x y => ?_, fun g => hd g⟩
  have := hd (s x * s y)
  rw [map_mul, hs, hs] at this
  change frobeniusEval p t (pderiv i (s (x * y))) = x • frobeniusEval p t (pderiv i (s y)) + y • frobeniusEval p t (pderiv i (s x))
  rw [this, pderiv_mul, map_add, map_mul, map_mul, hs, hs, smul_eq_mul, smul_eq_mul]
  ring
end

end FrobeniusComponents
open Desingularization.LogResolution.ThickLocalUniformization.FrobeniusComponents

theorem existsBoundedDualDerivationsOfThick : ExistsBoundedDualDerivationsOfThick.{u} := by
  intro p hp K _ _ v D t ht hT
  classical
  choose d hd using exists_derivation_frobeniusEval_pderiv ht
  let e := Fintype.equivFin (Fin D → Fin p)
  have hsum : ∀ a : Fin (Fintype.card (Fin D → Fin p)) → K,
      ∑ j, (∏ l, t l ^ (e.symm j l : ℕ)) * a j ^ p = ofComponents p t fun I => a (e I) := fun a => by
    unfold ofComponents
    exact (Fintype.sum_equiv e _ _ fun I => by simp).symm
  obtain ⟨c, hc, h⟩ := hT _ (fun j => ∏ l, t l ^ (e.symm j l : ℕ)) fun a ha j => by
    have := congrFun (eq_zero_of_ofComponents_eq_zero ht _ ((hsum a).symm.trans ha)) (e.symm j)
    simpa using this
  have hcomp : ∀ (a : (Fin D → Fin p) → K) I, c * v (a I) ^ p ≤ v (ofComponents p t a) := fun a I => by
    have := h (fun j => a (e.symm j)) (e I)
    rw [hsum] at this
    simpa using this
  have hv : ∀ i, 0 < v (t i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (ne_zero_of_isPBasis ht i))
  let S : ℝ≥0 := ∑ I : Fin D → Fin p, v (∏ l, t l ^ (I l : ℕ))
  refine ⟨d, (∑ i, (v (t i))⁻¹) * (S / c), fun i j => ?_, fun i f => ?_⟩
  · have := hd i (X j)
    rw [pderiv_X] at this
    have e1 : frobeniusEval p t (X j) = t j := by simp [frobeniusEval]
    rw [e1] at this
    rw [this, Pi.single_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  · obtain ⟨g, rfl⟩ := frobeniusEval_surjective ht f
    obtain ⟨a, ha, ha'⟩ := exists_frobeniusEval_eq_ofComponents_and_pderiv (p := p) t g
    rw [hd, ha]
    have h1 : v (t i) * v (frobeniusEval p t (pderiv i g)) ≤ S / c * v (ofComponents p t a) := by
      rw [← map_mul, ha']
      refine v.map_sum_le fun I _ => ?_
      have hn : v ((I i : ℕ) : K) ≤ 1 := by
        generalize (I i : ℕ) = n
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ]; exact (v.map_add _ _).trans (max_le ih (by simp))
      have h2 : v (∏ l, t l ^ (I l : ℕ)) ≤ S :=
        Finset.single_le_sum (f := fun I : Fin D → Fin p => v (∏ l, t l ^ (I l : ℕ))) (fun _ _ => zero_le)
          (Finset.mem_univ I)
      have h3 : v (a I) ^ p ≤ v (ofComponents p t a) / c := by
        rw [le_div_iff₀ hc, mul_comm]; exact hcomp a I
      rw [map_mul, mul_pow, natCast_pow_char, map_mul, map_pow]
      calc _ ≤ S * (1 * (v (ofComponents p t a) / c)) := by gcongr
        _ = _ := by ring
    have h2 : (v (t i))⁻¹ ≤ ∑ i, (v (t i))⁻¹ :=
      Finset.single_le_sum (f := fun i => (v (t i))⁻¹) (fun _ _ => zero_le) (Finset.mem_univ i)
    calc v (frobeniusEval p t (pderiv i g)) = (v (t i))⁻¹ * (v (t i) * v (frobeniusEval p t (pderiv i g))) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hv i).ne', one_mul]
      _ ≤ (∑ i, (v (t i))⁻¹) * (S / c * v (ofComponents p t a)) := by gcongr
      _ = _ := by ring

end Desingularization.LogResolution.ThickLocalUniformization
