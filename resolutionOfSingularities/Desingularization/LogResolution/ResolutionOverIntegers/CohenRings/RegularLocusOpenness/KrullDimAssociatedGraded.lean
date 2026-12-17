import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ExtendedReesAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BirationalHeightQuotient
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace ExtendedReesAlgebraDimension

open IsLocalRing LaurentPolynomial Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension

variable {A : Type u} [CommRing A]

theorem le_of_add_one_le_add_one {a b : WithBot ℕ∞} (h : a + 1 ≤ b + 1) : a ≤ b := by
  by_contra hn
  have hlt := not_le.1 hn
  have h2 : b + 1 ≤ a + 1 := add_le_add_left hlt.le 1
  exact hlt.ne (ENat.WithBot.add_one_cancel.1 (le_antisymm h2 h))

theorem exists_T_neg_one_pow_mul_eq_aeval (s : A[T;T⁻¹]) : ∃ (n : ℕ) (a : Polynomial A), T (-1) ^ n * s = Polynomial.aeval (T (-1) : A[T;T⁻¹]) a := by
  induction s using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n, a, ha⟩ := hp
    obtain ⟨m, b, hb⟩ := hq
    refine ⟨n + m, Polynomial.X ^ m * a + Polynomial.X ^ n * b, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X, ← ha, ← hb]
    ring
  | C_mul_T n a =>
    refine ⟨n.toNat, Polynomial.C a * Polynomial.X ^ (-n).toNat, ?_⟩
    rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← C_eq_algebraMap, T_pow, T_pow, mul_left_comm,
      ← T_add]
    congr 2
    omega

theorem T_neg_one_mem_nonZeroDivisors (B : Subalgebra A A[T;T⁻¹]) (hu : (T (-1) : A[T;T⁻¹]) ∈ B) :
    (⟨T (-1), hu⟩ : B) ∈ nonZeroDivisors B := by
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => Subtype.ext ?_
  have h : (x : A[T;T⁻¹]) * T (-1) = 0 := congrArg Subtype.val hx
  exact (isUnit_T (-1)).mul_left_eq_zero.1 h

theorem ringKrullDim_quotient_le_of_finiteType {R S : Type u} [CommRing R] [IsNoetherianRing R] [CommRing S] (ψ : R →+* S) (hψ : ψ.FiniteType)
    (q0 : Ideal S) [q0.IsPrime] (x : R) (hx : ψ x ∉ q0) (hb : ∀ s : S, ∃ (n : ℕ) (a : R), ψ (x ^ n) * s = ψ a) :
    ringKrullDim (S ⧸ q0) ≤ ringKrullDim R := by
  rw [ringKrullDim_le_iff_height_le]
  intro q hq
  have := Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight.height_le_height_comap_of_birational_mod_prime ((Ideal.Quotient.mk q0).comp ψ)
    ((RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp hψ) ⊥ q (fun _ _ _ => bot_le) (fun s => by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
      obtain ⟨n, a, ha⟩ := hb s
      refine ⟨a, x ^ n, ?_, ?_⟩
      · rw [Ideal.mem_bot, map_pow]
        exact pow_ne_zero _ fun h => hx (Ideal.Quotient.eq_zero_iff_mem.1 h)
      · rw [Ideal.mem_bot, sub_eq_zero]
        exact congrArg (Ideal.Quotient.mk q0) ha)
  exact (WithBot.coe_le_coe.2 this).trans Ideal.height_le_ringKrullDim_of_isPrime

theorem ltSeries_length_le_add_one_of_fg [IsNoetherianRing A] (B : Subalgebra A A[T;T⁻¹]) (hu : (T (-1) : A[T;T⁻¹]) ∈ B) (hB : B.FG)
    (l : LTSeries (PrimeSpectrum B)) : (l.length : WithBot ℕ∞) ≤ ringKrullDim A + 1 := by
  have hft : Algebra.FiniteType A B := (Subalgebra.fg_iff_finiteType _).1 hB
  obtain ⟨q0, hq0, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := l.head.asIdeal) bot_le
  have : q0.IsPrime := hq0.1.1
  have huq : (⟨T (-1), hu⟩ : B) ∉ q0 := fun h =>
    Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hq0) h (T_neg_one_mem_nonZeroDivisors B hu)
  let ψ : Polynomial A →ₐ[A] B := Polynomial.aeval (⟨T (-1), hu⟩ : B)
  have hψ : ∀ a, ((ψ a : B) : A[T;T⁻¹]) = Polynomial.aeval (T (-1) : A[T;T⁻¹]) a := fun a =>
    (Polynomial.aeval_algHom_apply B.val (⟨T (-1), hu⟩ : B) a).symm
  have hφ : ψ.toRingHom.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap A (Polynomial A)) ?_
    have : ψ.toRingHom.comp (algebraMap A (Polynomial A)) = algebraMap A B := RingHom.ext fun a => ψ.commutes a
    rw [this]
    exact RingHom.finiteType_algebraMap.2 hft
  have h1 : ringKrullDim (B ⧸ q0) ≤ ringKrullDim A + 1 := by
    rw [← Polynomial.ringKrullDim_of_isNoetherianRing]
    refine ringKrullDim_quotient_le_of_finiteType ψ.toRingHom hφ q0 Polynomial.X ?_ fun s => ?_
    · have : ψ.toRingHom Polynomial.X = ⟨T (-1), hu⟩ := Polynomial.aeval_X _
      rw [this]; exact huq
    · obtain ⟨n, a, ha⟩ := exists_T_neg_one_pow_mul_eq_aeval (s : A[T;T⁻¹])
      refine ⟨n, a, Subtype.ext ?_⟩
      change ((ψ (Polynomial.X ^ n) : B) : A[T;T⁻¹]) * s = ((ψ a : B) : A[T;T⁻¹])
      rw [hψ, hψ, map_pow, Polynomial.aeval_X, ha]
  refine le_trans ?_ h1
  rw [ringKrullDim_quotient]
  exact Order.LTSeries.length_le_krullDim (⟨l.length, fun i => ⟨l i, hle.trans (l.head_le i)⟩,
    fun i => l.step i⟩ : LTSeries (PrimeSpectrum.zeroLocus (R := B) q0))

theorem ringKrullDim_le_add_one_of_T_neg_one_mem [IsNoetherianRing A] (B : Subalgebra A A[T;T⁻¹]) (hu : (T (-1) : A[T;T⁻¹]) ∈ B) :
    ringKrullDim B ≤ ringKrullDim A + 1 := by
  classical
  refine iSup_le fun l => ?_
  have hx : ∀ i : Fin l.length, ∃ x : B, x ∈ (l i.succ).asIdeal ∧ x ∉ (l i.castSucc).asIdeal := fun i =>
    SetLike.exists_of_lt (l.step i)
  choose x hx1 hx2 using hx
  let s : Finset A[T;T⁻¹] := insert (T (-1)) (Finset.univ.image fun i => (x i : A[T;T⁻¹]))
  let B' : Subalgebra A A[T;T⁻¹] := Algebra.adjoin A (s : Set A[T;T⁻¹])
  have hle : B' ≤ B := Algebra.adjoin_le fun y hy => by
    simp only [s, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff] at hy
    rcases hy with rfl | ⟨i, -, rfl⟩
    · exact hu
    · exact (x i).2
  have hxB : ∀ i, (x i : A[T;T⁻¹]) ∈ B' := fun i => Algebra.subset_adjoin (by simp [s])
  let l' : LTSeries (PrimeSpectrum B') := ⟨l.length,
    fun i => PrimeSpectrum.comap (Subalgebra.inclusion hle).toRingHom (l i), fun i => by
      refine lt_of_le_of_ne (Ideal.comap_mono (l.step i).le) fun h => hx2 i ?_
      exact (SetLike.ext_iff.1 h (⟨x i, hxB i⟩ : B')).2 (hx1 i)⟩
  exact ltSeries_length_le_add_one_of_fg B' (Algebra.subset_adjoin (by simp [s])) ⟨s, rfl⟩ l'

noncomputable def laurentMapQuotient (I : Ideal A) : A[T;T⁻¹] →+* (A ⧸ I)[T;T⁻¹] :=
  eval₂ (C.comp (Ideal.Quotient.mk I)) (isUnit_T 1).unit

theorem laurentMapQuotient_T (I : Ideal A) (k : ℤ) : laurentMapQuotient I (T k) = T k := by
  have h : ∀ n : ℕ, laurentMapQuotient I (T n) = T n := fun n => by
    rw [laurentMapQuotient, eval₂_T_n, IsUnit.unit_spec, T_pow, mul_one]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact h n
  · apply (isUnit_T (n : ℤ)).mul_left_cancel
    conv_lhs => rw [← h n, ← map_mul]
    rw [← T_add, ← T_add]; simp

theorem laurentMapQuotient_C (I : Ideal A) (a : A) : laurentMapQuotient I (C a) = C (Ideal.Quotient.mk I a) := by
  rw [laurentMapQuotient, ← Polynomial.toLaurent_C, eval₂_toLaurent, Polynomial.eval₂_C]; rfl

variable (F : IdealFiltration A)

theorem mem_closure_monomials_of_mem_extendedReesAlgebra {r : A[T;T⁻¹]} (hr : r ∈ extendedReesAlgebra F) :
    r ∈ AddSubmonoid.closure {x : A[T;T⁻¹] | ∃ (k : ℤ) (a : A), a ∈ F.F k.toNat ∧ x = C a * T k} := by
  refine Algebra.adjoin_induction (fun y hy => ?_) (fun a => ?_) (fun _ _ _ _ h1 h2 => add_mem h1 h2)
    (fun y z _ _ h1 h2 => ?_) hr
  · refine AddSubmonoid.subset_closure ?_
    rcases hy with rfl | ⟨n, a, ha, rfl⟩
    · exact ⟨-1, 1, by simp [F.zero], by simp⟩
    · exact ⟨n, a, by simpa using ha, rfl⟩
  · exact AddSubmonoid.subset_closure ⟨0, a, by simp [F.zero], by rw [T_zero, mul_one]; rfl⟩
  · refine AddSubmonoid.closure_induction₂ (motive := fun y z _ _ => y * z ∈ AddSubmonoid.closure _) ?_ ?_ ?_ ?_ ?_ h1 h2
    · rintro _ _ ⟨k, a, ha, rfl⟩ ⟨j, b, hb, rfl⟩
      refine AddSubmonoid.subset_closure ⟨k + j, a * b, F.anti (by omega) (F.mul _ _ (Ideal.mul_mem_mul ha hb)), ?_⟩
      rw [map_mul, T_add]; ring
    · intro x _; rw [zero_mul]; exact zero_mem _
    · intro x _; rw [mul_zero]; exact zero_mem _
    · intro x y z _ _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
    · intro x y z _ _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2

theorem laurentMapQuotient_coeff_one_eq_zero (I : Ideal A) (hI : F.F 1 ≤ I) {r : A[T;T⁻¹]} (hr : r ∈ extendedReesAlgebra F) : (laurentMapQuotient I r).coeff 1 = 0 := by
  refine AddSubmonoid.closure_induction (motive := fun r _ => (laurentMapQuotient I r).coeff 1 = 0) ?_ (by simp) ?_ (mem_closure_monomials_of_mem_extendedReesAlgebra F hr)
  · rintro _ ⟨k, a, ha, rfl⟩
    rw [map_mul, laurentMapQuotient_C, laurentMapQuotient_T, ← single_eq_C_mul_T]
    by_cases hk : k = 1
    · subst hk
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (hI ha)]; simp
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hk]
  · intro x y _ _ h1 h2
    simp [h1, h2]

noncomputable def comapLaurentExtendedPrime (P : PrimeSpectrum A) : PrimeSpectrum (extendedReesAlgebra F) :=
  ⟨RingHom.ker ((laurentMapQuotient P.asIdeal).comp (extendedReesAlgebra F).val.toRingHom), RingHom.ker_isPrime _⟩

theorem mem_comapLaurentExtendedPrime_iff (P : PrimeSpectrum A) (x : extendedReesAlgebra F) : x ∈ (comapLaurentExtendedPrime F P).asIdeal ↔ laurentMapQuotient P.asIdeal x = 0 := Iff.rfl

theorem comapLaurentExtendedPrime_strictMono : StrictMono (comapLaurentExtendedPrime F) := by
  intro P Q h
  have hc : ∀ (P : PrimeSpectrum A) (a : A), algebraMap A (extendedReesAlgebra F) a ∈ (comapLaurentExtendedPrime F P).asIdeal ↔ a ∈ P.asIdeal := by
    intro P a
    rw [mem_comapLaurentExtendedPrime_iff, Subalgebra.coe_algebraMap, ← C_eq_algebraMap, laurentMapQuotient_C, ← Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    simpa using congrArg (fun x => x.coeff 0) h
  refine lt_of_le_of_ne (fun x hx => ?_) fun he => ?_
  · have hf : laurentMapQuotient Q.asIdeal = (eval₂ (C.comp (Ideal.Quotient.factor h.le)) (isUnit_T 1).unit).comp (laurentMapQuotient P.asIdeal) := by
      refine RingHom.ext fun s => ?_
      induction s using LaurentPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | C_mul_T n a =>
        have h1 := laurentMapQuotient_T Q.asIdeal n
        rw [RingHom.comp_apply, map_mul, map_mul, map_mul, laurentMapQuotient_C, laurentMapQuotient_C, laurentMapQuotient_T P.asIdeal, eval₂_T, eval₂_C]
        rw [laurentMapQuotient, eval₂_T]
        rfl
    have hx' : laurentMapQuotient P.asIdeal x = 0 := hx
    show laurentMapQuotient Q.asIdeal x = 0
    rw [hf, RingHom.comp_apply, hx', map_zero]
  · obtain ⟨a, ha1, ha2⟩ := SetLike.exists_of_lt (show P.asIdeal < Q.asIdeal from h)
    exact ha2 ((hc P a).1 (he ▸ (hc Q a).2 ha1))

end ExtendedReesAlgebraDimension

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ExtendedReesAlgebraDimension IsLocalRing LaurentPolynomial Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension in
theorem krullDim_associatedGraded_eq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.KrullDimAssociatedGradedEq.{u} := by
  intro A _ _ _ F hF hN
  refine le_antisymm (le_of_add_one_le_add_one ((ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (T_neg_one_mem_nonZeroDivisors (extendedReesAlgebra F) (invT F).2)).trans (ringKrullDim_le_add_one_of_T_neg_one_mem _ (invT F).2))) (le_of_add_one_le_add_one ?_)
  let N := comapLaurentExtendedPrime F (closedPoint A)
  have hne : N.asIdeal ⊔ Ideal.span {invT F} ≠ ⊤ := by
    intro h
    obtain ⟨n, hn, y, hy, h1⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    have hn' : laurentMapQuotient (maximalIdeal A) n = 0 := hn
    have h2 : (n : A[T;T⁻¹]) + (r : A[T;T⁻¹]) * (T (-1) : A[T;T⁻¹]) = 1 := congrArg Subtype.val h1
    have h3 := congrArg (fun x => laurentMapQuotient (maximalIdeal A) x * T 1) h2
    simp only [map_add, map_mul, hn', zero_add, laurentMapQuotient_T, map_one, one_mul] at h3
    rw [mul_assoc, ← T_add] at h3
    have h4 := laurentMapQuotient_coeff_one_eq_zero F _ hF r.2
    simp only [neg_add_cancel, T_zero, mul_one] at h3
    rw [h3] at h4
    simp at h4
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have huM : invT F ∈ M := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hlt : N.asIdeal < M := by
    refine lt_of_le_of_ne (le_sup_left.trans hle) fun h => ?_
    have h2 : laurentMapQuotient (maximalIdeal A) (T (-1)) = 0 := (h ▸ huM : invT F ∈ N.asIdeal)
    rw [laurentMapQuotient_T] at h2
    exact (isUnit_T (-1)).ne_zero h2
  have h1 : (maximalIdeal A).height ≤ N.asIdeal.height := by
    have := Order.height_le_height_apply_of_strictMono _ (comapLaurentExtendedPrime_strictMono F) (closedPoint A)
    rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at this
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_quotient_add_one huM)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast (add_le_add_left h1 1).trans h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
