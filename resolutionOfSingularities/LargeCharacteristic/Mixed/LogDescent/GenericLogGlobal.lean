import LargeCharacteristic.Mixed.LogDescent.GenericLogSpread

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section GlobalCone

variable {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
  (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private theorem genericLogGlobal_coeff_mem (b : Laurent D 1)
    (hb : b ∈ logVertexAlgebra x Y e N nY nE) :
    ∀ l : Fin 1 → ℤ, l 0 < 0 → b.coeff l ∈
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) := by
  induction hb using Algebra.adjoin_induction with
  | mem z hz =>
    intro l hl
    rcases hz with ((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        if_neg]
      · exact zero_mem _
      · intro h
        have h0 := congrFun h 0
        simp at h0
        omega
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        refine Ideal.subset_span (Or.inr ⟨j, ?_, rfl⟩)
        simp at hl
        omega
      · exact zero_mem _
  | algebraMap c =>
    intro l hl
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg]
    · exact zero_mem _
    · intro h
      rw [← h] at hl
      simp at hl
  | add y z _ _ hy hz =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hy l hl) (hz l hl)
  | mul y z _ _ hy hz =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Ideal.sum_mem _ fun l₁ _ => ?_
    rw [Finsupp.sum]
    refine Ideal.sum_mem _ fun l₂ _ => ?_
    split_ifs with h
    · by_cases h1 : l₁ 0 < 0
      · exact Ideal.mul_mem_right _ _ (hy l₁ h1)
      · have h2 : l₂ 0 < 0 := by
          have h0 := congrFun h 0
          simp at h0
          omega
        exact Ideal.mul_mem_left _ _ (hz l₂ h2)
    · exact zero_mem _

private theorem genericLogGlobal_algebraMap_mem {k : ℕ} (hk : 0 < k) (c : D)
    (b : logVertexAlgebra x Y e N nY nE)
    (hb : (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) c) :
    algebraMap D (logVertexAlgebra x Y e N nY nE) c ∈ Ideal.span {logVertexT x Y e N nY nE} := by
  have h : algebraMap D (logVertexAlgebra x Y e N nY nE) c = logVertexT x Y e N nY nE ^ k * b := by
    apply Subtype.ext
    rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, Subalgebra.coe_pow, hb]
    show algebraMap D (Laurent D 1) c = Laurent.tau 0 ^ k * Laurent.monomial _ c
    rw [Laurent.tau, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, one_pow, one_mul, AddMonoidAlgebra.coe_algebraMap,
      Function.comp_apply]
    congr 1
    funext i
    fin_cases i
    simp
  rw [h]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) k hk)

theorem genericLogGlobal_ker_eq (hN : 0 < N) (hY : ∀ j, 0 < nY j) :
    logConeKer x Y e N nY nE =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}) := by
  apply le_antisymm
  · intro d hd
    rw [logConeKer, RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hd
    obtain ⟨b, hb⟩ := hd
    have h1 := congrArg (fun z : logVertexAlgebra x Y e N nY nE => (z : Laurent D 1).coeff 0) hb
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at h1
    have h2 : ((b : Laurent D 1) * Laurent.tau 0).coeff 0 = (b : Laurent D 1).coeff (fun _ => -1) := by
      rw [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
      congr 1
      funext i
      fin_cases i
      simp
    have h3 : (algebraMap D (Laurent D 1) d).coeff 0 = d := by
      rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, Algebra.algebraMap_self, RingHom.id_apply]
    change ((b : Laurent D 1) * Laurent.tau 0).coeff 0 = _ at h1
    rw [h2, h3] at h1
    rw [← h1]
    exact genericLogGlobal_coeff_mem x Y e N nY nE b b.2 _ (by simp)
  · rw [Ideal.span_le]
    rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · rw [SetLike.mem_coe, logConeKer, RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem]
      exact genericLogGlobal_algebraMap_mem x Y e N nY nE hN _ (logVertexX x Y e N nY nE i) rfl
    · rw [SetLike.mem_coe, logConeKer, RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem]
      exact genericLogGlobal_algebraMap_mem x Y e N nY nE (hY j) _ (logVertexY x Y e N nY nE j) rfl
    · rw [SetLike.mem_coe, logConeKer, RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap,
        Ideal.Quotient.eq_zero_iff_mem]
      exact genericLogGlobal_algebraMap_mem x Y e N nY nE hj _ (logVertexE x Y e N nY nE j) rfl

private theorem genericLogGlobal_algebraMap_mem_range (d : D) :
    algebraMap D (logGr x Y e N nY nE) d ∈ (logConeMap x Y e N nY nE).range :=
  ⟨MvPolynomial.C (Ideal.Quotient.mk _ d), by
    rw [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]⟩

private theorem genericLogGlobal_Y_mem_range (j : Fin a) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexY x Y e N nY nE j) ∈
      (logConeMap x Y e N nY nE).range :=
  ⟨MvPolynomial.X (Sum.inl j), by rw [logConeMap, MvPolynomial.eval₂Hom_X']; rfl⟩

private theorem genericLogGlobal_E_mem_range (j : Fin s) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexE x Y e N nY nE j) ∈
      (logConeMap x Y e N nY nE).range := by
  by_cases hj : 0 < nE j
  · exact ⟨MvPolynomial.X (Sum.inr ⟨j, hj⟩), by rw [logConeMap, MvPolynomial.eval₂Hom_X']; rfl⟩
  · have h0 : nE j = 0 := by omega
    have hE : logVertexE x Y e N nY nE j = algebraMap D _ (e j) := by
      apply Subtype.ext
      rw [Subalgebra.coe_algebraMap]
      show Laurent.monomial (fun _ => -((nE j : ℕ) : ℤ)) (e j) = algebraMap D (Laurent D 1) (e j)
      rw [h0, Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      congr 1
    rw [hE, Ideal.Quotient.mk_algebraMap]
    exact genericLogGlobal_algebraMap_mem_range x Y e N nY nE (e j)

private theorem genericLogGlobal_gen_coe (i : Fin (a + s)) :
    ((Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i :
      logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      Laurent.monomial (fun _ => -((Fin.append nY nE i : ℕ) : ℤ)) (Fin.append Y e i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; rfl
  · simp only [Fin.append_right]; rfl

private theorem genericLogGlobal_prod_gen_mem_range (β : Fin (a + s) → ℕ) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i) ∈
      (logConeMap x Y e N nY nE).range := by
  simp only [map_prod, map_pow]
  refine prod_mem fun i _ => pow_mem ?_ _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact genericLogGlobal_Y_mem_range x Y e N nY nE j
  · rw [Fin.append_right]; exact genericLogGlobal_E_mem_range x Y e N nY nE j

private theorem genericLogGlobal_monomial_mem (k : ℕ) (c : D)
    (hc : c ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) k) :
    ∃ b : logVertexAlgebra x Y e N nY nE,
      (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) c ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b ∈
        (logConeMap x Y e N nY nE).range := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    obtain ⟨d, hd⟩ : ∃ d, d = ∑ i, Fin.append nY nE i * β i - k := ⟨_, rfl⟩
    refine ⟨logVertexT x Y e N nY nE ^ d *
      ∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i, ?_, ?_⟩
    · have hprod : ((∏ i, Fin.append (logVertexY x Y e N nY nE) (logVertexE x Y e N nY nE) i ^ β i :
          logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
          ∏ i, (AddMonoidAlgebra.single (fun _ : Fin 1 => -((Fin.append nY nE i : ℕ) : ℤ))
            (Fin.append Y e i)) ^ β i := by
        rw [SubmonoidClass.coe_finsetProd]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [SubmonoidClass.coe_pow, genericLogGlobal_gen_coe]
        rfl
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hprod]
      show (AddMonoidAlgebra.single (Pi.single 0 1) 1 : Laurent D 1) ^ d * _ = _
      simp only [AddMonoidAlgebra.single_pow]
      rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single, one_pow, one_mul,
        Laurent.monomial]
      congr 1
      funext t
      fin_cases t
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [if_pos (Subsingleton.elim _ _)]
      simp only [nsmul_eq_mul, mul_one, mul_neg, Finset.sum_neg_distrib]
      rw [hd, Nat.cast_sub hβ, Nat.cast_sum]
      simp only [Nat.cast_mul]
      have hcomm : ∑ i, ((Fin.append nY nE i : ℕ) : ℤ) * (β i : ℤ) =
          ∑ i, (β i : ℤ) * ((Fin.append nY nE i : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
      ring
    · have hT : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
          (logVertexT x Y e N nY nE) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      rw [map_mul, map_pow, hT]
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · rw [hd0, pow_zero, one_mul]
        exact genericLogGlobal_prod_gen_mem_range x Y e N nY nE β
      · rw [zero_pow hd0.ne', zero_mul]
        exact zero_mem _
  | zero =>
    refine ⟨0, ?_, by rw [map_zero]; exact zero_mem _⟩
    rw [ZeroMemClass.coe_zero, Laurent.monomial, AddMonoidAlgebra.single_zero]
  | add y z _ _ hy hz =>
    obtain ⟨b₁, h₁, r₁⟩ := hy
    obtain ⟨b₂, h₂, r₂⟩ := hz
    refine ⟨b₁ + b₂, ?_, by rw [map_add]; exact add_mem r₁ r₂⟩
    rw [Subalgebra.coe_add, h₁, h₂, Laurent.monomial, Laurent.monomial, Laurent.monomial,
      AddMonoidAlgebra.single_add]
  | smul d y _ hy =>
    obtain ⟨b, h, r⟩ := hy
    refine ⟨algebraMap D _ d * b, ?_, ?_⟩
    · rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, h, smul_eq_mul, Laurent.monomial,
        Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add]
    · rw [map_mul, Ideal.Quotient.mk_algebraMap]
      exact mul_mem (genericLogGlobal_algebraMap_mem_range x Y e N nY nE d) r

private theorem genericLogGlobal_sum_single {ι : Type*} (S : Finset ι) (l : Fin 1 → ℤ) (c : ι → D) :
    ∑ i ∈ S, (AddMonoidAlgebra.single l (c i) : Laurent D 1) =
      AddMonoidAlgebra.single l (∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, AddMonoidAlgebra.single_add]

private theorem genericLogGlobal_exp (M l N : ℕ) (hl : l ≤ M) :
    (fun _ : Fin 1 => -((l * N : ℕ) : ℤ)) + (M - l) • (fun _ : Fin 1 => -(N : ℤ)) =
      M • (fun _ : Fin 1 => -(N : ℤ)) := by
  funext t
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [nsmul_eq_mul, nsmul_eq_mul]
  push_cast [Nat.cast_sub hl]
  ring

private theorem genericLogGlobal_isIntegral (i : Fin m) (M : ℕ) (c : ℕ → D)
    (hc : ∀ l, c l ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) (l * N))
    (heq : x i ^ M + ∑ l ∈ Finset.Icc 1 M, c l * x i ^ (M - l) = 0) :
    letI := (logConeMap x Y e N nY nE).toAlgebra
    IsIntegral (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logConeX x Y e N nY nE i) := by
  letI := (logConeMap x Y e N nY nE).toAlgebra
  have hb := fun l => genericLogGlobal_monomial_mem x Y e N nY nE (l * N) (c l) (hc l)
  choose b hb hbr using hb
  choose q hq using hbr
  refine ⟨Polynomial.X ^ M + ∑ l ∈ Finset.Icc 1 M, Polynomial.C (q l) * Polynomial.X ^ (M - l),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe M)).2 fun l hl => ?_
    obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.1 hl
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact (WithBot.coe_lt_coe.2 (show M - l < M by omega) : ((M - l : ℕ) : WithBot ℕ) < (M : WithBot ℕ))
  · have hzero : logVertexX x Y e N nY nE i ^ M +
        ∑ l ∈ Finset.Icc 1 M, b l * logVertexX x Y e N nY nE i ^ (M - l) = 0 := by
      apply Subtype.ext
      rw [Subalgebra.coe_add, Subalgebra.coe_pow, ZeroMemClass.coe_zero]
      rw [show ((∑ l ∈ Finset.Icc 1 M, b l * logVertexX x Y e N nY nE i ^ (M - l) :
          logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
          ∑ l ∈ Finset.Icc 1 M, AddMonoidAlgebra.single (M • (fun _ : Fin 1 => -(N : ℤ)))
            (c l * x i ^ (M - l)) from ?_]
      · show (AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ)) (x i)) ^ M + _ = 0
        rw [AddMonoidAlgebra.single_pow, genericLogGlobal_sum_single, ← AddMonoidAlgebra.single_add,
          heq, AddMonoidAlgebra.single_zero]
      · rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hb l]
        show AddMonoidAlgebra.single _ (c l) *
          (AddMonoidAlgebra.single (fun _ : Fin 1 => -(N : ℤ)) (x i)) ^ (M - l) = _
        rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
          genericLogGlobal_exp M l N (Finset.mem_Icc.1 hl).2]
    have hφ : ∀ z, algebraMap (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE) z = logConeMap x Y e N nY nE z := fun _ => rfl
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, hφ, hq]
    rw [logConeX, ← map_pow]
    simp only [← map_pow, ← map_mul]
    rw [← map_sum, ← map_add, hzero, map_zero]

private theorem genericLogGlobal_adjoin_eq_top :
    letI := (logConeMap x Y e N nY nE).toAlgebra
    Algebra.adjoin (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (Set.range (logConeX x Y e N nY nE)) = ⊤ := by
  letI := (logConeMap x Y e N nY nE).toAlgebra
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hrange : ∀ w ∈ (logConeMap x Y e N nY nE).range, w ∈ Algebra.adjoin
      (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (Set.range (logConeX x Y e N nY nE)) := by
    rintro _ ⟨q, rfl⟩
    exact Subalgebra.algebraMap_mem _ q
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · show Ideal.Quotient.mk _ (logVertexT x Y e N nY nE) ∈ _
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
      exact zero_mem _
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
    · exact hrange _ (genericLogGlobal_Y_mem_range x Y e N nY nE j)
    · exact hrange _ (genericLogGlobal_E_mem_range x Y e N nY nE j)
  | algebraMap c =>
    refine hrange _ ?_
    rw [show (⟨algebraMap D (Laurent D 1) c, _⟩ : logVertexAlgebra x Y e N nY nE) =
      algebraMap D _ c from rfl, Ideal.Quotient.mk_algebraMap]
    exact genericLogGlobal_algebraMap_mem_range x Y e N nY nE c
  | add y z hy hz ihy ihz =>
    rw [show (⟨y + z, add_mem hy hz⟩ : logVertexAlgebra x Y e N nY nE) = ⟨y, hy⟩ + ⟨z, hz⟩ from rfl,
      RingHom.map_add]
    exact add_mem ihy ihz
  | mul y z hy hz ihy ihz =>
    rw [show (⟨y * z, mul_mem hy hz⟩ : logVertexAlgebra x Y e N nY nE) = ⟨y, hy⟩ * ⟨z, hz⟩ from rfl,
      map_mul]
    exact mul_mem ihy ihz

theorem genericLogGlobal_map_finite
    (hx : ∀ i, ∃ (M : ℕ) (c : ℕ → D),
      (∀ l, c l ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) (l * N)) ∧
        x i ^ M + ∑ l ∈ Finset.Icc 1 M, c l * x i ^ (M - l) = 0) :
    (logConeMap x Y e N nY nE).Finite := by
  letI := (logConeMap x Y e N nY nE).toAlgebra
  unfold RingHom.Finite
  rw [Module.finite_def, ← Algebra.top_toSubmodule, ← genericLogGlobal_adjoin_eq_top]
  refine fg_adjoin_of_finite (Set.finite_range _) ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨M, c, hc, heq⟩ := hx i
  exact genericLogGlobal_isIntegral x Y e N nY nE i M c hc heq

end GlobalCone

section Spread

theorem genericLogGlobal_monomialIdeal_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (z : Fin n → R) (w : Fin n → ℕ) (k : ℕ) :
    valuativeMonomialIdeal (fun i => φ (z i)) w k = (valuativeMonomialIdeal z w k).map φ := by
  rw [valuativeMonomialIdeal, valuativeMonomialIdeal, Ideal.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨∏ i, z i ^ β i, ⟨β, hβ, rfl⟩, by simp only [map_prod, map_pow]⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨β, hβ, by simp only [map_prod, map_pow]⟩

private theorem genericLogGlobal_append_comp {R S : Type*} (φ : R → S) {a s : ℕ} (Y : Fin a → R)
    (e : Fin s → R) :
    (fun i => φ (Fin.append Y e i)) = Fin.append (fun j => φ (Y j)) (fun j => φ (e j)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

private theorem genericLogGlobal_append_weights {a s : ℕ} (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
      fun i => ((Fin.append nY nE i : ℕ) : ℝ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

theorem genericLogGlobal_spread_eq {B : Type u} [CommRing B] (q : Ideal B) [q.IsPrime] (J : ℕ → Ideal B) (y : B)
    (n : ℕ) (c : ℕ → Localization.AtPrime q)
    (hc : ∀ l, c l ∈ (J l).map (algebraMap B (Localization.AtPrime q)))
    (h : algebraMap B (Localization.AtPrime q) y ^ n +
      ∑ l ∈ Finset.Icc 1 n, c l * algebraMap B (Localization.AtPrime q) y ^ (n - l) = 0) :
    ∃ s : B, s ∉ q ∧ ∀ T : B, s ∣ T → ∃ c' : ℕ → Localization.Away T,
      (∀ l, c' l ∈ (J l).map (algebraMap B (Localization.Away T))) ∧
      algebraMap B (Localization.Away T) y ^ n +
        ∑ l ∈ Finset.Icc 1 n, c' l * algebraMap B (Localization.Away T) y ^ (n - l) = 0 := by
  obtain ⟨b, t, c₀, hc₀, hb, t', ht'⟩ :=
    logGenSpread_spread_root q.primeCompl J (algebraMap B (Localization.AtPrime q) y) n c hc h
  have hb0 : algebraMap B (Localization.AtPrime q) (b - t * y) = 0 := by
    rw [map_sub, map_mul, hb, sub_self]
  obtain ⟨t'', ht''⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) _).1 hb0
  refine ⟨(t : B) * t' * t'', q.primeCompl.mul_mem (q.primeCompl.mul_mem t.2 t'.2) t''.2, fun T hT => ?_⟩
  have hu : IsUnit (algebraMap B (Localization.Away T) ((t : B) * t' * t'')) :=
    isUnit_of_dvd_unit (map_dvd _ hT) (IsLocalization.Away.algebraMap_isUnit T)
  rw [map_mul, map_mul] at hu
  have hut'' : IsUnit (algebraMap B (Localization.Away T) (t'' : B)) := isUnit_of_mul_isUnit_right hu
  have hutt' := isUnit_of_mul_isUnit_left hu
  have hut : IsUnit (algebraMap B (Localization.Away T) (t : B)) := isUnit_of_mul_isUnit_left hutt'
  have hut' : IsUnit (algebraMap B (Localization.Away T) (t' : B)) := isUnit_of_mul_isUnit_right hutt'
  have hb' : algebraMap B (Localization.Away T) b =
      algebraMap B (Localization.Away T) (t : B) * algebraMap B (Localization.Away T) y := by
    have h1 := congrArg (algebraMap B (Localization.Away T)) ht''
    rw [map_mul, map_zero, hut''.mul_right_eq_zero, map_sub, map_mul, sub_eq_zero] at h1
    exact h1
  have heq : algebraMap B (Localization.Away T) b ^ n + ∑ l ∈ Finset.Icc 1 n,
      algebraMap B (Localization.Away T) (c₀ l) * algebraMap B (Localization.Away T) b ^ (n - l) = 0 := by
    have h1 := congrArg (algebraMap B (Localization.Away T)) ht'
    rw [map_mul, map_zero, hut'.mul_right_eq_zero, map_add, map_sum, map_pow] at h1
    simpa only [map_mul, map_pow] using h1
  obtain ⟨u, hu1⟩ : ∃ u : Localization.Away T, u * algebraMap B (Localization.Away T) (t : B) = 1 :=
    ⟨↑(hut.unit⁻¹), hut.val_inv_mul⟩
  have hy : algebraMap B (Localization.Away T) y = u * algebraMap B (Localization.Away T) b := by
    rw [hb', ← mul_assoc, hu1, one_mul]
  refine ⟨fun l => algebraMap B (Localization.Away T) (c₀ l) * u ^ l,
    fun l => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc₀ l)), ?_⟩
  rw [hy]
  have hsum : ∑ l ∈ Finset.Icc 1 n, algebraMap B (Localization.Away T) (c₀ l) * u ^ l *
      (u * algebraMap B (Localization.Away T) b) ^ (n - l) = u ^ n * ∑ l ∈ Finset.Icc 1 n,
      algebraMap B (Localization.Away T) (c₀ l) * algebraMap B (Localization.Away T) b ^ (n - l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hln : l ≤ n := (Finset.mem_Icc.1 hl).2
    have hpow : u ^ n = u ^ l * u ^ (n - l) := by rw [← pow_add, Nat.add_sub_cancel' hln]
    rw [hpow, mul_pow]
    ring
  rw [hsum, mul_pow, ← mul_add, heq, mul_zero]

end Spread

section Global

theorem genericLogGlobal_cone_near {B : Type u} [CommRing B] [IsNoetherianRing B] {ι : Type} [Fintype ι]
    (e : ι → B) (q : Ideal B) [q.IsPrime] (p : Ideal B) [p.IsPrime] (hpq : p ≤ q) {m a f : ℕ}
    (x' : Fin m → B) (Y' : Fin a → B) (g : B) (hgq : g ∉ q)
    (hspan : (Ideal.span (Set.range x' ∪ Set.range Y' ∪ Set.range e)).map (algebraMap B (Localization.Away g)) =
      p.map (algebraMap B (Localization.Away g)))
    {p₀ d : ℕ} (u : Fin f → logCompletion (Localization.AtPrime q)) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin (Fintype.card ι) → ℕ)
    (hS : IsLogConeData (e := logOFamily (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) p₀ (d + 2)
      (fun i => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))
        (algebraMap B _ (x' i)))
      (fun j => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))
        (algebraMap B _ (Y' j))) u N nY nE)
    (hpos : ∀ j, 0 < nE j) [IsNoetherianRing (Localization.AtPrime q)] :
    ∃ t : B, t ∉ q ∧ g ∣ t ∧
      logConeKer (fun i => algebraMap B (Localization.Away t) (x' i))
          (fun j => algebraMap B (Localization.Away t) (Y' j))
          (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY nE =
        p.map (algebraMap B (Localization.Away t)) ∧
      (letI := (logConeMap (fun i => algebraMap B (Localization.Away t) (x' i))
          (fun j => algebraMap B (Localization.Away t) (Y' j))
          (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY nE).toModule;
        Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase
          (fun i => algebraMap B (Localization.Away t) (x' i))
          (fun j => algebraMap B (Localization.Away t) (Y' j))
          (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY nE))
          (logGr (fun i => algebraMap B (Localization.Away t) (x' i))
            (fun j => algebraMap B (Localization.Away t) (Y' j))
            (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) N nY nE)) := by
  have := hS.germ.isNoetherianRing
  have := hS.germ.isReduced
  have hff : Module.FaithfullyFlat (Localization.AtPrime q) (logCompletion (Localization.AtPrime q)) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective
      (algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker,
      ← Ideal.map_bot (f := algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))),
      Ideal.comap_map_eq_self_of_faithfullyFlat]
  have : IsReduced (Localization.AtPrime q) := isReduced_of_injective _ hinj

  have hO : ∀ i, ∃ (M : ℕ) (c : ℕ → Localization.AtPrime q),
      (∀ l, c l ∈ (valuativeMonomialIdeal (Fin.append Y' fun k => e ((Fintype.equivFin ι).symm k))
        (Fin.append nY nE) (l * N)).map (algebraMap B (Localization.AtPrime q))) ∧
      algebraMap B (Localization.AtPrime q) (x' i) ^ M + ∑ l ∈ Finset.Icc 1 M,
        c l * algebraMap B (Localization.AtPrime q) (x' i) ^ (M - l) = 0 := by
    intro i
    have hmem := hS.mem i
    rw [genericLogGlobal_append_weights] at hmem
    have hz : Fin.append (fun j => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))
          (algebraMap B (Localization.AtPrime q) (Y' j)))
          (logOFamily (Localization.AtPrime q) fun j => algebraMap B (Localization.AtPrime q) (e j)) =
        fun k => algebraMap (Localization.AtPrime q) (logCompletion (Localization.AtPrime q))
          (Fin.append (fun j => algebraMap B (Localization.AtPrime q) (Y' j))
            (fun k => algebraMap B (Localization.AtPrime q) (e ((Fintype.equivFin ι).symm k))) k) := by
      rw [genericLogGlobal_append_comp]
      rfl
    rw [hz, ← Ideal.mem_comap, valuativeLevel_comap_of_faithfullyFlat, valuativeLevel_iff_equation] at hmem
    obtain ⟨M, c, -, hc, heq⟩ := hmem
    refine ⟨M, c, fun l => ?_, heq⟩
    rw [← genericLogGlobal_monomialIdeal_map, genericLogGlobal_append_comp]
    exact hc l
  choose M c hc heq using hO
  have hs := fun i => genericLogGlobal_spread_eq q _ (x' i) (M i) (c i) (hc i) (heq i)
  choose s hsq hsT using hs
  obtain ⟨T, hTdef⟩ : ∃ T : B, T = g * ∏ i, s i := ⟨_, rfl⟩
  have hTq : T ∈ q.primeCompl := by
    rw [hTdef]
    exact q.primeCompl.mul_mem hgq (Submonoid.prod_mem _ fun i _ => hsq i)
  refine ⟨T, hTq, ⟨∏ i, s i, hTdef⟩, ?_, ?_⟩
  · rw [genericLogGlobal_ker_eq _ _ _ N nY nE hS.N_pos hS.nY_pos]
    have hset : Set.range (fun i => algebraMap B (Localization.Away T) (x' i)) ∪
        Set.range (fun j => algebraMap B (Localization.Away T) (Y' j)) ∪
        {z | ∃ k, 0 < nE k ∧ z = algebraMap B (Localization.Away T) (e ((Fintype.equivFin ι).symm k))} =
        algebraMap B (Localization.Away T) '' (Set.range x' ∪ Set.range Y' ∪ Set.range e) := by
      ext z
      constructor
      · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, -, rfl⟩)
        · exact ⟨x' i, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
        · exact ⟨Y' j, Or.inl (Or.inr ⟨j, rfl⟩), rfl⟩
        · exact ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩
      · rintro ⟨w, ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩), rfl⟩
        · exact Or.inl (Or.inl ⟨i, rfl⟩)
        · exact Or.inl (Or.inr ⟨j, rfl⟩)
        · exact Or.inr ⟨Fintype.equivFin ι k, hpos _, by simp⟩
    rw [hset, ← Ideal.map_span]
    have hg' : ∀ y : Submonoid.powers g, IsUnit (algebraMap B (Localization.Away T) y) := by
      rintro ⟨_, k, rfl⟩
      show IsUnit (algebraMap B (Localization.Away T) (g ^ k))
      rw [map_pow]
      exact (isUnit_of_dvd_unit (map_dvd _ ⟨∏ i, s i, hTdef⟩)
        (IsLocalization.Away.algebraMap_isUnit T)).pow k
    have hcomp : (IsLocalization.lift (M := Submonoid.powers g) (S := Localization.Away g) hg').comp
        (algebraMap B (Localization.Away g)) = algebraMap B (Localization.Away T) :=
      IsLocalization.lift_comp hg'
    rw [← hcomp, ← Ideal.map_map, hspan, Ideal.map_map]
  · have hfin := genericLogGlobal_map_finite (fun i => algebraMap B (Localization.Away T) (x' i))
      (fun j => algebraMap B (Localization.Away T) (Y' j))
      (fun k => algebraMap B (Localization.Away T) (e ((Fintype.equivFin ι).symm k))) N nY nE (fun i => by
        obtain ⟨c', hc', heq'⟩ := hsT i T
          (hTdef ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem s (Finset.mem_univ i)) g)
        refine ⟨M i, c', fun l => ?_, heq'⟩
        have hl := hc' l
        rw [← genericLogGlobal_monomialIdeal_map, genericLogGlobal_append_comp] at hl
        exact hl)
    exact hfin

end Global

end LargeCharacteristic.Mixed
