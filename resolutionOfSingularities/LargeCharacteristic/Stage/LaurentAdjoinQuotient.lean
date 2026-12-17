import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Stage.WeightedMonomialIdeal

noncomputable section

open IsLocalRing LaurentPolynomial

namespace LargeCharacteristic

variable {O : Type*} [CommRing O] {e : ℕ} (t : Fin e → O) (a : Fin e → ℕ)

def laurentAdjoinPos : Finset (Fin e) :=
  Finset.univ.filter (fun i => 0 < a i)

theorem weightedMonomialIdeal_eq_top_of_nonpos (Q : Finset (Fin e)) {j : ℤ} (hj : j ≤ 0) :
    weightedMonomialIdealOfParams t a Q j = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, fun _ _ => rfl, by simpa using hj, by simp⟩

theorem weightedMonomialIdeal_mul_le (Q : Finset (Fin e)) (j j' : ℤ) :
    weightedMonomialIdealOfParams t a Q j * weightedMonomialIdealOfParams t a Q j' ≤
      weightedMonomialIdealOfParams t a Q (j + j') := by
  rw [weightedMonomialIdealOfParams, weightedMonomialIdealOfParams, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨b, hb, hbj, rfl⟩, _, ⟨b', hb', hbj', rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨b + b', fun k hk => by simp [hb k hk, hb' k hk], ?_, ?_⟩
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Nat.cast_add]
    push_cast at hbj hbj' ⊢
    linarith
  · simp [pow_add, Finset.prod_mul_distrib]

theorem laurentAdjoin_coeff_mem (S : Subalgebra O (LaurentPolynomial O))
    (hS : S = Algebra.adjoin O (insert (T 1) (Set.range fun i => C (t i) * T (-(a i : ℤ)))))
    (x : LaurentPolynomial O) (hx : x ∈ S) (n : ℤ) :
    x.coeff n ∈ weightedMonomialIdealOfParams t a (laurentAdjoinPos a) (-n) := by
  classical
  rw [hS] at hx
  induction hx using Algebra.adjoin_induction generalizing n with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · rw [weightedMonomialIdeal_eq_top_of_nonpos t a _ (by omega)]
        trivial
      · exact Ideal.zero_mem _
    · dsimp only
      rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · by_cases ha : 0 < a i
        · refine Ideal.subset_span ⟨Pi.single i 1, fun k hk => ?_, ?_, ?_⟩
          · have hki : k ≠ i := fun h' => hk (by simp [laurentAdjoinPos, h', ha])
            simp [hki]
          · rw [← h]
            simp [Pi.single_apply]
          · simp [Pi.single_apply]
        · rw [weightedMonomialIdeal_eq_top_of_nonpos t a _ (by omega)]
          trivial
      · exact Ideal.zero_mem _
  | algebraMap r =>
    rw [show algebraMap O (LaurentPolynomial O) r = AddMonoidAlgebra.single 0 r from rfl,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [weightedMonomialIdeal_eq_top_of_nonpos t a _ (by omega)]
      trivial
    · exact Ideal.zero_mem _
  | add x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Ideal.add_mem _ (hx n) (hy n)
  | mul x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with h
    · have := weightedMonomialIdeal_mul_le t a (laurentAdjoinPos a) (-m₁) (-m₂)
        (Ideal.mul_mem_mul (hx m₁) (hy m₂))
      rw [← h]
      convert this using 2
      ring
    · exact Ideal.zero_mem _

theorem laurentAdjoin_prod_T {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ k ∈ s, (T (f k) : LaurentPolynomial O) = T (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T_zero]
  | insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, ← T_add]

theorem laurentAdjoin_coeff_aeval (H : MvPolynomial (Fin e) O) (i : ℕ) :
    (MvPolynomial.aeval (fun k => C (t k) * T (-(a k : ℤ))) H).coeff (-(i : ℤ)) =
      MvPolynomial.eval t (MvPolynomial.weightedHomogeneousComponent a i H) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial b c =>
    have hw : ((Finsupp.weight a b : ℕ) : ℤ) = ∑ k, (b k : ℤ) * a k := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      push_cast
      simp [smul_eq_mul]
    have hval : MvPolynomial.aeval (fun k => C (t k) * T (-(a k : ℤ)))
        (MvPolynomial.monomial b c) =
        C (c * ∏ k, t k ^ b k) * T (-((Finsupp.weight a b : ℕ) : ℤ)) := by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, T_pow,
        laurentAdjoin_prod_T, hw, map_mul]
      rw [show algebraMap O (LaurentPolynomial O) c = C c from rfl, mul_assoc]
      congr 2
      rw [← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hval, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hwi : Finsupp.weight a b = i
    · rw [if_pos (by rw [hwi]),
        (MvPolynomial.isWeightedHomogeneous_monomial a b c hwi).weightedHomogeneousComponent_same,
        MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    · rw [if_neg (fun h => hwi (by exact_mod_cast neg_inj.1 h)),
        (MvPolynomial.isWeightedHomogeneous_monomial a b c rfl).weightedHomogeneousComponent_ne i
          (Ne.symm hwi), map_zero]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, map_add, map_add]

set_option maxHeartbeats 900000 in
theorem laurentAdjoinQuotient_equiv [IsRegularLocalRing O]
    (ht : Ideal.span (Set.range t) = maximalIdeal O)
    (hdim : ringKrullDim O = ((e : ℕ∞) : WithBot ℕ∞)) (S : Subalgebra O (LaurentPolynomial O))
    (hS : S = Algebra.adjoin O (insert (T 1) (Set.range fun i => C (t i) * T (-(a i : ℤ))))) :
    ∃ φ : MvPolynomial {i // 0 < a i} (O ⧸ Ideal.span (t '' {i | 0 < a i})) ≃+*
        (S ⧸ Ideal.span {(⟨T 1, hS ▸ Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : S)}),
      (∀ x : O, φ (MvPolynomial.C (Ideal.Quotient.mk _ x)) =
        Ideal.Quotient.mk _ (algebraMap O S x)) ∧
      ∀ i : {i // 0 < a i}, φ (MvPolynomial.X i) =
        Ideal.Quotient.mk _ (⟨C (t i) * T (-(a i : ℤ)),
          hS ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ : S) := by
  classical
  have hTmem : T 1 ∈ S := hS ▸ Algebra.subset_adjoin (Set.mem_insert _ _)
  have hgmem : ∀ i, C (t i) * T (-(a i : ℤ)) ∈ S := fun i =>
    hS ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  let Tel : S := ⟨T 1, hTmem⟩
  let gen : Fin e → S := fun i => ⟨C (t i) * T (-(a i : ℤ)), hgmem i⟩
  let K : Ideal S := Ideal.span {Tel}
  let J : Ideal O := Ideal.span (t '' {i | 0 < a i})
  have hTK : Tel ∈ K := Ideal.mem_span_singleton_self Tel
  have hgenT : ∀ i, algebraMap O S (t i) = Tel ^ (a i) * gen i := by
    intro i
    apply Subtype.ext
    simp only [Tel, gen, SubmonoidClass.coe_pow, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    rw [T_pow, mul_one, mul_left_comm, ← T_add, add_neg_cancel, T_zero, mul_one]
    rfl
  have hJ : ∀ x ∈ J, (Ideal.Quotient.mk K) (algebraMap O S x) = 0 := by
    intro x hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine (Ideal.span_le (I := K.comap (algebraMap O S))).2 ?_ hx
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, hgenT]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hTK _ hi)
  let base : O ⧸ J →+* S ⧸ K :=
    Ideal.Quotient.lift J ((Ideal.Quotient.mk K).comp (algebraMap O S)) hJ
  let ψ : MvPolynomial {i // 0 < a i} (O ⧸ J) →+* S ⧸ K :=
    MvPolynomial.eval₂Hom base (fun i => Ideal.Quotient.mk K (gen i.1))
  have hC : ∀ x : O, ψ (MvPolynomial.C (Ideal.Quotient.mk J x)) =
      Ideal.Quotient.mk K (algebraMap O S x) := by
    intro x
    simp [ψ, base]
  have hX : ∀ i, ψ (MvPolynomial.X i) = Ideal.Quotient.mk K (gen i.1) := by
    intro i
    simp [ψ]
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective y
    suffices H : ∀ z, z ∈ Algebra.adjoin O (insert (T 1)
        (Set.range fun i => C (t i) * T (-(a i : ℤ)))) →
        ∀ hz : z ∈ S, Ideal.Quotient.mk K ⟨z, hz⟩ ∈ ψ.range from H x (hS ▸ hx) hx
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      intro hzS
      rcases hz with rfl | ⟨i, rfl⟩
      · refine ⟨0, ?_⟩
        rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        exact hTK
      · by_cases hi : 0 < a i
        · exact ⟨MvPolynomial.X ⟨i, hi⟩, hX _⟩
        · refine ⟨MvPolynomial.C (Ideal.Quotient.mk J (t i)), ?_⟩
          rw [hC]
          congr 1
          apply Subtype.ext
          have ha0 : a i = 0 := by omega
          simp [ha0, T_zero]
    | algebraMap r =>
      intro _
      exact ⟨MvPolynomial.C (Ideal.Quotient.mk J r), hC r⟩
    | add x y hx hy ihx ihy =>
      intro hxyS
      obtain ⟨F, hF⟩ := ihx (hS ▸ hx)
      obtain ⟨G, hG⟩ := ihy (hS ▸ hy)
      exact ⟨F + G, by rw [RingHom.map_add, hF, hG]; rfl⟩
    | mul x y hx hy ihx ihy =>
      intro hxyS
      obtain ⟨F, hF⟩ := ihx (hS ▸ hx)
      obtain ⟨G, hG⟩ := ihy (hS ▸ hy)
      exact ⟨F * G, by rw [map_mul, hF, hG]; rfl⟩
  have hinj : Function.Injective ψ := by
    rw [RingHom.injective_iff_map_eq_zero]
    intro F hF
    obtain ⟨F', rfl⟩ := MvPolynomial.map_surjective _ (Ideal.Quotient.mk_surjective (I := J)) F
    have hcomp : ∀ G : MvPolynomial {i // 0 < a i} O,
        ψ (MvPolynomial.map (Ideal.Quotient.mk J) G) =
          Ideal.Quotient.mk K (MvPolynomial.aeval (fun i : {i // 0 < a i} => gen i.1) G) := by
      intro G
      induction G using MvPolynomial.induction_on with
      | C r => simp [hC]
      | add p q hp hq => simp only [RingHom.map_add, hp, hq, map_add (MvPolynomial.aeval (fun i : {i // 0 < a i} => gen i.1))]
      | mul_X p i hp => simp only [map_mul, hp, hX, MvPolynomial.map_X, MvPolynomial.aeval_X]
    rw [hcomp, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hF
    obtain ⟨h, hh⟩ := hF
    have hvalG : ∀ G : MvPolynomial {i // 0 < a i} O,
        ((MvPolynomial.aeval (fun i : {i // 0 < a i} => gen i.1) G : S) : LaurentPolynomial O) =
          MvPolynomial.aeval (fun i : {i // 0 < a i} => C (t i.1) * T (-(a i.1 : ℤ))) G := by
      intro G
      induction G using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, Subalgebra.coe_mul, hp, MvPolynomial.aeval_X, gen]
    have hval : ((MvPolynomial.aeval (fun i : {i // 0 < a i} => gen i.1) F' : S) :
        LaurentPolynomial O) = MvPolynomial.aeval (fun k => C (t k) * T (-(a k : ℤ)))
          (MvPolynomial.rename Subtype.val F') := by
      rw [MvPolynomial.aeval_rename]
      exact hvalG F'
    have hI : ∀ i : ℕ, MvPolynomial.eval t (MvPolynomial.weightedHomogeneousComponent a i
        (MvPolynomial.rename Subtype.val F')) ∈
          weightedMonomialIdealOfParams t a (laurentAdjoinPos a) ((i : ℤ) + 1) := by
      intro i
      rw [← laurentAdjoin_coeff_aeval, ← hval, ← hh]
      have hshift : ((h * Tel : S) : LaurentPolynomial O).coeff (-(i : ℤ)) =
          (h : LaurentPolynomial O).coeff (-(i : ℤ) - 1) := by
        simp only [Tel, Subalgebra.coe_mul, T]
        rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
        congr 1
      rw [hshift]
      have := laurentAdjoin_coeff_mem t a S hS (h : LaurentPolynomial O) h.2 (-(i : ℤ) - 1)
      convert this using 2
      ring
    have hset : ((laurentAdjoinPos a : Finset (Fin e)) : Set (Fin e)) = {i | 0 < a i} := by
      ext
      simp [laurentAdjoinPos]
    have hJcoeff : ∀ b, (MvPolynomial.rename Subtype.val F').coeff b ∈ J := by
      intro b
      have hsupp : ∀ c ∈ (MvPolynomial.weightedHomogeneousComponent a (Finsupp.weight a b)
          (MvPolynomial.rename Subtype.val F')).support,
          (∀ k ∉ laurentAdjoinPos a, c k = 0) ∧ ∑ k, c k * a k = Finsupp.weight a b := by
        intro c hc
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_weightedHomogeneousComponent] at hc
        split_ifs at hc with hw
        · refine ⟨fun k hk => ?_, ?_⟩
          · have hcH : c ∈ (MvPolynomial.rename Subtype.val F').support :=
              MvPolynomial.mem_support_iff.2 hc
            rw [MvPolynomial.support_rename_of_injective Subtype.val_injective,
              Finset.mem_image] at hcH
            obtain ⟨c', -, rfl⟩ := hcH
            refine Finsupp.mapDomain_of_notMem_range _ _ ?_
            rintro ⟨⟨k', hk'⟩, rfl⟩
            exact hk (by simp [laurentAdjoinPos, hk'])
          · rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
            simp [smul_eq_mul]
        · exact absurd rfl hc
      have key := weightedMonomialIdeal_coeff_mem_span t ht (by rw [Fintype.card_fin]; exact hdim) a
        (laurentAdjoinPos a) (fun k hk => (Finset.mem_filter.1 hk).2)
        (MvPolynomial.weightedHomogeneousComponent a (Finsupp.weight a b)
          (MvPolynomial.rename Subtype.val F')) (Finsupp.weight a b) hsupp (hI _) b
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl, hset] at key
      exact key
    ext b'
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    have := hJcoeff (Finsupp.mapDomain Subtype.val b')
    rwa [MvPolynomial.coeff_rename_mapDomain _ Subtype.val_injective] at this
  exact ⟨RingEquiv.ofBijective ψ ⟨hinj, hsurj⟩, hC, hX⟩

end LargeCharacteristic

end
