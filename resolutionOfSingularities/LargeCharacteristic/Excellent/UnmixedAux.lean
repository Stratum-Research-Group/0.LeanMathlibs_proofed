import LargeCharacteristic.StatementExcellent

noncomputable section

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

private lemma unmixedAux_map_lt {R : Type*} [CommRing R] {J p q : Ideal R} (hJ : J ≤ p)
    (hpq : p < q) : p.map (Ideal.Quotient.mk J) < q.map (Ideal.Quotient.mk J) := by
  have hq : J ≤ q := hJ.trans hpq.le
  refine lt_of_le_of_ne (Ideal.map_mono hpq.le) fun h => hpq.ne ?_
  have := congrArg (Ideal.comap (Ideal.Quotient.mk J)) h
  rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.2 hJ, sup_eq_left.2 hq] at this

theorem unmixedAux_length_le_height_map {R : Type*} [CommRing R] (J : Ideal R)
    (l : LTSeries (PrimeSpectrum R)) (hJ : J ≤ l.head.asIdeal) :
    (l.length : ℕ∞) ≤ (l.last.asIdeal.map (Ideal.Quotient.mk J)).height := by
  have hJi : ∀ i, J ≤ (l i).asIdeal := fun i => hJ.trans (l.head_le i)
  have hprime : ∀ i, ((l i).asIdeal.map (Ideal.Quotient.mk J)).IsPrime := fun i =>
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hJi i)
  let l' : LTSeries (PrimeSpectrum (R ⧸ J)) :=
    { length := l.length
      toFun := fun i => ⟨(l i).asIdeal.map (Ideal.Quotient.mk J), hprime i⟩
      step := fun i => by
        change (⟨_, hprime _⟩ : PrimeSpectrum (R ⧸ J)) < ⟨_, hprime _⟩
        rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
        exact unmixedAux_map_lt (hJi _) (l.step i) }
  have h := Order.length_le_height_last (p := l')
  have e : (l.last.asIdeal.map (Ideal.Quotient.mk J)).height = Order.height l'.last :=
    PrimeSpectrum.height_eq_orderHeight l'.last
  rw [e]
  exact_mod_cast h

theorem unmixedAux_wellFoundedGT (R : Type*) [CommRing R] [IsNoetherianRing R] :
    WellFoundedGT (PrimeSpectrum R) :=
  (show StrictMono fun p : PrimeSpectrum R => p.asIdeal from
    fun p q h => (PrimeSpectrum.asIdeal_lt_asIdeal p q).2 h).wellFoundedGT

theorem unmixedAux_wellFoundedLT (R : Type*) [CommRing R] [IsNoetherianRing R] :
    WellFoundedLT (PrimeSpectrum R) := by
  have hs : StrictMono fun p : PrimeSpectrum R => (p.asIdeal.height).toNat := by
    intro p q hpq
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime ((PrimeSpectrum.asIdeal_lt_asIdeal p q).2 hpq)
    have hp : p.asIdeal.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    have hq : q.asIdeal.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    revert h1
    lift p.asIdeal.height to ℕ using hp with a
    lift q.asIdeal.height to ℕ using hq with b
    intro h1
    simp only [ENat.toNat_natCast]
    exact_mod_cast h1
  exact hs.wellFoundedLT

def unmixedAux_toLT {α : Type*} [PartialOrder α] (t : RelSeries {(a, b) : α × α | a ⋖ b}) :
    LTSeries α :=
  ⟨t.length, t.toFun, fun i => (show t.toFun i.castSucc ⋖ t.toFun i.succ from t.step i).lt⟩

@[simp] theorem unmixedAux_toLT_head {α : Type*} [PartialOrder α]
    (t : RelSeries {(a, b) : α × α | a ⋖ b}) : (unmixedAux_toLT t).head = t.head := rfl

@[simp] theorem unmixedAux_toLT_last {α : Type*} [PartialOrder α]
    (t : RelSeries {(a, b) : α × α | a ⋖ b}) : (unmixedAux_toLT t).last = t.last := rfl

@[simp] theorem unmixedAux_toLT_length {α : Type*} [PartialOrder α]
    (t : RelSeries {(a, b) : α × α | a ⋖ b}) : (unmixedAux_toLT t).length = t.length := rfl

theorem unmixedAux_exists_covBy {α : Type*} [PartialOrder α] [WellFoundedLT α] [WellFoundedGT α]
    (s : LTSeries α) : ∃ t : RelSeries {(a, b) : α × α | a ⋖ b},
      t.head = s.head ∧ t.last = s.last ∧ s.length ≤ t.length := by
  obtain ⟨t, i, hit, hi0, hil⟩ := s.exists_relSeries_covBy
  refine ⟨t, ?_, ?_, ?_⟩
  · change t.toFun 0 = s.toFun 0
    rw [← hi0]; exact congr_fun hit 0
  · change t.toFun (Fin.last _) = s.toFun (Fin.last _)
    rw [← hil]; exact congr_fun hit _
  · have := Fintype.card_le_of_embedding i
    simpa using this

theorem unmixedAux_exists_covBy_of_le {α : Type*} [PartialOrder α] [WellFoundedLT α]
    [WellFoundedGT α] (a c : α) (h : a ≤ c) :
    ∃ t : RelSeries {(a, b) : α × α | a ⋖ b}, t.head = a ∧ t.last = c := by
  rcases h.lt_or_eq with h | h
  · let s : LTSeries α := ⟨1, ![a, c], fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h⟩
    obtain ⟨t, h1, h2, -⟩ := unmixedAux_exists_covBy s
    exact ⟨t, h1, h2⟩
  · subst h
    exact ⟨RelSeries.singleton _ a, rfl, rfl⟩

theorem unmixedAux_height_le_of_isCatenary {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsDomain R] (hR : IsCatenaryRing R) (P M : Ideal R) [P.IsPrime] [M.IsPrime] (hPM : P ≤ M) :
    M.height ≤ P.height + (M.map (Ideal.Quotient.mk P)).height := by
  have := unmixedAux_wellFoundedLT R
  have := unmixedAux_wellFoundedGT R
  let b : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  let p : PrimeSpectrum R := ⟨P, inferInstance⟩
  let m : PrimeSpectrum R := ⟨M, inferInstance⟩
  have hb : ∀ q : PrimeSpectrum R, b ≤ q := fun q => bot_le (a := q.asIdeal)
  obtain ⟨t1, h1h, h1l⟩ := unmixedAux_exists_covBy_of_le b p (hb p)
  obtain ⟨t2, h2h, h2l⟩ := unmixedAux_exists_covBy_of_le p m hPM
  obtain ⟨l3, hl3, hlen3⟩ := M.exists_ltSeries_length_eq_height
  have hl3' : ∃ l : LTSeries (PrimeSpectrum R), l.head = b ∧ l.last = m ∧ l3.length ≤ l.length := by
    by_cases h : l3.head = b
    · exact ⟨l3, h, hl3, le_rfl⟩
    · refine ⟨l3.cons b (lt_of_le_of_ne (hb _) (Ne.symm h)), rfl, ?_, ?_⟩
      · rw [RelSeries.last_cons]; exact hl3
      · simp
  obtain ⟨l4, hl4h, hl4l, hl4len⟩ := hl3'
  obtain ⟨t3, h3h, h3l, h3len⟩ := unmixedAux_exists_covBy l4
  have hconn : t1.last = t2.head := h1l.trans h2h.symm
  have hcat := hR (unmixedAux_toLT (t1.smash t2 hconn)) (unmixedAux_toLT t3)
    (by rw [unmixedAux_toLT_head, unmixedAux_toLT_head, RelSeries.head_smash, h1h, h3h, hl4h])
    (by rw [unmixedAux_toLT_last, unmixedAux_toLT_last, RelSeries.last_smash, h2l, h3l, hl4l])
    (fun i => (t1.smash t2 hconn).step i) (fun i => t3.step i)
  rw [unmixedAux_toLT_length, unmixedAux_toLT_length, RelSeries.smash_length] at hcat
  have e1 : (t1.length : ℕ∞) ≤ P.height := by
    have := Order.length_le_height_last (p := unmixedAux_toLT t1)
    have e : P.height = Order.height p := PrimeSpectrum.height_eq_orderHeight p
    rw [e]
    change (t1.length : ℕ∞) ≤ Order.height (unmixedAux_toLT t1).last at this
    have hl : (unmixedAux_toLT t1).last = p := h1l
    rwa [hl] at this
  have e2 : (t2.length : ℕ∞) ≤ (M.map (Ideal.Quotient.mk P)).height := by
    have := unmixedAux_length_le_height_map P (unmixedAux_toLT t2)
      (by change P ≤ t2.head.asIdeal; rw [h2h])
    change (t2.length : ℕ∞) ≤ (t2.last.asIdeal.map _).height at this
    rwa [h2l] at this
  calc M.height = l3.length := hlen3.symm
    _ ≤ t3.length := by exact_mod_cast hl4len.trans h3len
    _ = (t1.length : ℕ∞) + t2.length := by rw [← hcat]; push_cast; rfl
    _ ≤ _ := add_le_add e1 e2

theorem unmixedAux_isLocalRing_quotient {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R)
    (h : I ≠ ⊤) : IsLocalRing (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 h
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

theorem unmixedAux_height_le_map_height {R : Type*} [CommRing R] [IsNoetherianRing R]
    (J Q : Ideal R) [Q.IsPrime] (h : ∀ p : Ideal R, p.IsPrime → p ≤ Q → J ≤ p) :
    Q.height ≤ (Q.map (Ideal.Quotient.mk J)).height := by
  obtain ⟨l, hl, hlen⟩ := Q.exists_ltSeries_length_eq_height
  have hJ : J ≤ l.head.asIdeal := h _ l.head.isPrime (by
    have := l.head_le (Fin.last _)
    rw [← PrimeSpectrum.asIdeal_le_asIdeal] at this
    change l.head.asIdeal ≤ l.last.asIdeal at this
    rw [hl] at this
    exact this)
  have := unmixedAux_length_le_height_map J l hJ
  rw [hl] at this
  rw [← hlen]
  exact this

theorem unmixedAux_exists_series {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ l : LTSeries (PrimeSpectrum R), I ≤ l.head.asIdeal ∧
      ringKrullDim (R ⧸ I) ≤ (l.length : WithBot ℕ∞) := by
  have := unmixedAux_isLocalRing_quotient I hI
  obtain ⟨l, -, hlen⟩ := (maximalIdeal (R ⧸ I)).exists_ltSeries_length_eq_height
  refine ⟨l.map (PrimeSpectrum.comap (Ideal.Quotient.mk I))
    (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective), ?_, ?_⟩
  · intro x hx
    change Ideal.Quotient.mk I x ∈ l.head.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact zero_mem _
  · rw [← maximalIdeal_height_eq_ringKrullDim, ← hlen]
    rfl

theorem unmixedAux_exists_minimalPrime_dim {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ w ∈ I.minimalPrimes, ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ w) := by
  obtain ⟨l, hIl, hlen⟩ := unmixedAux_exists_series I hI
  obtain ⟨w, hw, hwl⟩ := Ideal.exists_minimalPrimes_le hIl
  refine ⟨w, hw, hlen.trans ?_⟩
  have h1 := unmixedAux_length_le_height_map w l hwl
  have h2 := Ideal.height_le_ringKrullDim_of_ne_top
    (I := l.last.asIdeal.map (Ideal.Quotient.mk w)) (by
      have := hw.1.1
      have : (l.last.asIdeal.map (Ideal.Quotient.mk w)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]
          exact hwl.trans (l.head_le (Fin.last _)))
      exact this.ne_top)
  exact (WithBot.coe_le_coe.2 h1).trans h2

theorem unmixedAux_dim_quotient_lt {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (y q : Ideal R) [y.IsPrime] [q.IsPrime] (hyq : y < q) :
    ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ y) := by
  obtain ⟨l, hql, hlen⟩ := unmixedAux_exists_series q (Ideal.IsPrime.ne_top inferInstance)
  let l' : LTSeries (PrimeSpectrum R) := l.cons ⟨y, inferInstance⟩ (by
    change (⟨y, inferInstance⟩ : PrimeSpectrum R) < l.head
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    exact lt_of_lt_of_le hyq hql)
  have h1 := unmixedAux_length_le_height_map y l' (by simp [l'])
  have h2 := Ideal.height_le_ringKrullDim_of_ne_top
    (I := l'.last.asIdeal.map (Ideal.Quotient.mk y)) (by
      have : (l'.last.asIdeal.map (Ideal.Quotient.mk y)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]
          have e : l'.last = l.last := RelSeries.last_cons _ _ _
          rw [e]
          have := l.head_le (Fin.last _)
          rw [← PrimeSpectrum.asIdeal_le_asIdeal] at this
          exact hyq.le.trans (hql.trans this))
      exact this.ne_top)
  have h3 : ((l'.length : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ y) :=
    (WithBot.coe_le_coe.2 h1).trans h2
  have hl' : l'.length = l.length + 1 := by simp [l']
  rw [hl'] at h3
  calc ringKrullDim (R ⧸ q) + 1 ≤ (l.length : WithBot ℕ∞) + 1 := by gcongr
    _ = (((l.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by push_cast; rfl
    _ ≤ _ := h3

theorem unmixedAux_height_le_one_of_comap_C {R : Type*} [CommRing R] [IsDomain R]
    (Q : Ideal (Polynomial R)) [Q.IsPrime] (hQ : Q.comap Polynomial.C = ⊥) : Q.height ≤ 1 := by
  let S := nonZeroDivisors R
  let K := FractionRing R
  let _ : Algebra (Polynomial R) (Polynomial K) := Polynomial.algebra R K
  have : IsLocalization (S.map Polynomial.C) (Polynomial K) := Polynomial.isLocalization S K
  have hdisj : Disjoint ((S.map Polynomial.C : Submonoid (Polynomial R)) : Set (Polynomial R))
      (Q : Set (Polynomial R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsQ
    have : s ∈ Q.comap Polynomial.C := hsQ
    rw [hQ, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero hs this
  let J := Q.map (algebraMap (Polynomial R) (Polynomial K))
  have hJ : J.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ Q inferInstance hdisj
  have hJQ : J.under (Polynomial R) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint _ _ inferInstance hdisj
  have e := IsLocalization.height_under (S.map Polynomial.C) J
  rw [hJQ] at e
  rw [e]
  have h1 := Ideal.height_le_ringKrullDim_of_ne_top hJ.ne_top
  have h2 : ringKrullDim (Polynomial K) ≤ 1 := Ring.krullDimLE_iff.1 inferInstance
  exact_mod_cast h1.trans h2

theorem unmixedAux_exists_sub_mem {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) (n : ℕ)
    (d : AdicCompletion I R) :
    ∃ r : R, d - algebraMap R (AdicCompletion I R) r ∈
      (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I R n d)
  refine ⟨r, ?_⟩
  have hker : d - AdicCompletion.of I R r ∈ LinearMap.ker (AdicCompletion.eval I R n) := by
    rw [LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, ← hr, Submodule.mkQ_apply, sub_self]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval hI, Ideal.smul_top_eq_map] at hker
  exact hker

theorem unmixedAux_exists_colon {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (I : Ideal R) (hI : I.FG) (a : R) (z : S)
    (hz : ∀ g ∈ I, algebraMap R S g * z ∈ Ideal.span {algebraMap R S a}) :
    ∃ (k : ℕ) (v : Fin k → R) (s : Fin k → S), (∀ j, ∀ g ∈ I, g * v j ∈ Ideal.span {a}) ∧
      z = ∑ j, algebraMap R S (v j) * s j := by
  classical
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hI
  have hd : ∀ i, ∃ d : S, d * algebraMap R S a = algebraMap R S (g i) * z := fun i =>
    Ideal.mem_span_singleton'.1 (hz (g i) (hg ▸ Submodule.subset_span ⟨i, rfl⟩))
  choose d hd using hd
  let f : (Fin n →₀ R) →ₗ[R] (Fin (n + 1) →₀ R) :=
    Finsupp.linearCombination R (fun i => Finsupp.single 0 (g i) - Finsupp.single i.succ a)
  let x : (Fin (n + 1) →₀ R) →ₗ[R] S := Finsupp.linearCombination R (Fin.cons z d)
  have hxf : x ∘ₗ f = 0 := by
    ext i
    simp only [f, x, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, one_smul, map_sub, Finsupp.linearCombination_single,
      Fin.cons_zero, Fin.cons_succ, LinearMap.zero_apply]
    rw [Algebra.smul_def, Algebra.smul_def, ← hd i, mul_comm, sub_self]
  obtain ⟨k, A, y, hxy, hAf⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hxf
  refine ⟨k, fun j => A (Finsupp.single 0 1) j, fun j => y (Finsupp.single j 1), ?_, ?_⟩
  · intro j
    have hrel : ∀ i, g i * A (Finsupp.single 0 1) j ∈ Ideal.span {a} := by
      intro i
      have h0 := congrArg (fun u => u j) (LinearMap.congr_fun hAf (Finsupp.single i 1))
      simp only [f, LinearMap.coe_comp, Function.comp_apply, Finsupp.linearCombination_single,
        one_smul, map_sub, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply,
        Finsupp.coe_sub, Pi.sub_apply] at h0
      have e1 : A (Finsupp.single 0 (g i)) = g i • A (Finsupp.single 0 1) := by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      have e2 : A (Finsupp.single i.succ a) = a • A (Finsupp.single i.succ 1) := by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e1, e2, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        sub_eq_zero] at h0
      rw [h0]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)
    intro h hh
    rw [← hg] at hh
    induction hh using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact hrel i
    | zero => simp
    | add u w _ _ hu hw => rw [add_mul]; exact Ideal.add_mem _ hu hw
    | smul r u _ hu => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hu
  · have hz0 : z = x (Finsupp.single 0 1) := by
      simp [x]
    rw [hz0, hxy, LinearMap.comp_apply]
    conv_lhs => rw [← Finsupp.univ_sum_single (A (Finsupp.single 0 1))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Algebra.smul_def, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end Excellent

end LargeCharacteristic
