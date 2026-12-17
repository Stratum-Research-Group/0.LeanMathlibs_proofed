import LargeCharacteristic.Stage.PhaseTwo

noncomputable section

namespace LargeCharacteristic.CharZero

namespace PhaseTwoPlusT

variable {R : Type*} [CommRing R] {r : ℕ}

private theorem laurent_eq_monomial {x : Laurent R r} {d : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree d) : x = Laurent.monomial d (x.coeff d) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext m
  by_cases h : m = d
  · subst h
    simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]
  · rw [hx m h]
    simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, Ne.symm h]

private theorem laurent_component_mul (x y : Laurent R r) {d : Fin r → ℤ}
    (hy : y.IsHomogeneousOfDegree d) (l : Fin r → ℤ) :
    Laurent.component (x * y) l = Laurent.component x (l - d) * y := by
  obtain ⟨c, rfl⟩ : ∃ c, y = Laurent.monomial d c := ⟨_, laurent_eq_monomial hy⟩
  simp only [Laurent.component, Laurent.monomial]
  rw [AddMonoidAlgebra.single_mul_single, sub_add_cancel]
  congr 1
  have := AddMonoidAlgebra.coeff_mul_single_add x c d (l - d)
  rwa [sub_add_cancel] at this

private theorem laurent_homog_mul {x y : Laurent R r} {a b : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree a) (hy : y.IsHomogeneousOfDegree b) :
    (x * y).IsHomogeneousOfDegree (a + b) := by
  rw [laurent_eq_monomial hx, laurent_eq_monomial hy]
  simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

private theorem laurent_homog_one : (1 : Laurent R r).IsHomogeneousOfDegree 0 := by
  rw [AddMonoidAlgebra.one_def]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

private theorem laurent_homog_prod {ι : Type*} (s : Finset ι) (x : ι → Laurent R r)
    (d : ι → Fin r → ℤ) (h : ∀ k ∈ s, (x k).IsHomogeneousOfDegree (d k)) :
    (∏ k ∈ s, x k).IsHomogeneousOfDegree (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using laurent_homog_one
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact laurent_homog_mul (h k (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem laurent_component_add (x y : Laurent R r) (l : Fin r → ℤ) :
    Laurent.component (x + y) l = Laurent.component x l + Laurent.component y l := by
  simp [Laurent.component, Laurent.monomial, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.single_add]

private theorem laurent_component_zero (l : Fin r → ℤ) :
    Laurent.component (0 : Laurent R r) l = 0 := by
  simp [Laurent.component, Laurent.monomial]

private theorem laurent_component_self {x : Laurent R r} {d : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree d) : Laurent.component x d = x :=
  (laurent_eq_monomial hx).symm

private theorem laurent_component_homog (x : Laurent R r) (l : Fin r → ℤ) :
    (Laurent.component x l).IsHomogeneousOfDegree l :=
  Laurent.monomial_isHomogeneousOfDegree _ _

def compB (st : AffineStage R r) (x : st.algebra) (l : Fin r → ℤ) : st.algebra :=
  ⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded _ x.2 l⟩

theorem compB_add (st : AffineStage R r) (x y : st.algebra) (l : Fin r → ℤ) :
    compB st (x + y) l = compB st x l + compB st y l :=
  Subtype.ext (laurent_component_add _ _ _)

theorem compB_zero (st : AffineStage R r) (l : Fin r → ℤ) : compB st 0 l = 0 :=
  Subtype.ext (laurent_component_zero _)

theorem compB_mul_of_homog (st : AffineStage R r) (a y : st.algebra) {d : Fin r → ℤ}
    (hy : (y : Laurent R r).IsHomogeneousOfDegree d) (l : Fin r → ℤ) :
    compB st (a * y) l = compB st a (l - d) * y :=
  Subtype.ext (laurent_component_mul _ _ hy l)

theorem compB_self (st : AffineStage R r) {y : st.algebra} {d : Fin r → ℤ}
    (hy : (y : Laurent R r).IsHomogeneousOfDegree d) : compB st y d = y :=
  Subtype.ext (laurent_component_self hy)

variable {n : ℕ} (χ : (Fin r → ℤ) →+ ZMod n)

theorem exists_mem_degreeSet_of_not {st : AffineStage R r} (q : Ideal st.algebra)
    (hχ : ¬ ∀ m ∈ degreeGroup q, χ m = 0) : ∃ l ∈ degreeSet q, χ l ≠ 0 := by
  by_contra h
  push Not at h
  apply hχ
  intro m hm
  induction hm using AddSubgroup.closure_induction with
  | mem x hx => exact h x hx
  | zero => exact map_zero χ
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]

theorem chiFiltration_cast_eq [NeZero n] (m : Fin r → ℤ) :
    (((∑ k, (chiLevel χ (Pi.single k 1) : ℤ) * m k : ℤ)) : ZMod n) = χ m := by
  conv_rhs => rw [← Finset.univ_sum_single m]
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (Pi.single k (m k) : Fin r → ℤ) = m k • (Pi.single k 1 : Fin r → ℤ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h1, map_zsmul, zsmul_eq_mul, mul_comm]
  unfold chiLevel
  rw [ZMod.natCast_zmod_val]

theorem chiFiltration_congr_le [NeZero n] {S : ℤ} {E i : ℤ} (hS : i ≤ S)
    (hd : (n : ℤ) ∣ S - E) : i + (E - i) % n ≤ S := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨c, hc⟩ := hd
  have h1 := Int.emod_add_mul_ediv (E - i) n
  have h2 := Int.emod_nonneg (E - i) hn.ne'
  have h3 := Int.emod_lt_of_pos (E - i) hn
  by_cases hcq : 0 ≤ c + (E - i) / n
  · nlinarith
  · push Not at hcq
    nlinarith

theorem chiFiltration_mem_of_congr (st : AffineStage R r) [NeZero n] (x : st.algebra)
    (l : Fin r → ℤ) (i : ℤ)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) (hxi : x ∈ st.chiFiltration χ i) :
    ∃ i' : ℤ, i ≤ i' ∧ i' < i + n ∧
      (n : ℤ) ∣ i' - ∑ k, (chiLevel χ (Pi.single k 1) : ℤ) * l k ∧ x ∈ st.chiFiltration χ i' := by
  classical
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  set E : (Fin r → ℤ) → ℤ := fun m => ∑ k, (chiLevel χ (Pi.single k 1) : ℤ) * m k with hE
  have key : ∀ y ∈ st.chiFiltration χ i, ∀ (a : st.algebra) (m : Fin r → ℤ),
      compB st (a * y) m ∈ st.chiFiltration χ (i + (E m - i) % n) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, g, ls, hg, hs, rfl⟩ := hy
      intro a m
      have hL : ((∏ j, g j : st.algebra) : Laurent R r).IsHomogeneousOfDegree (∑ j, ls j) := by
        rw [show ((∏ j, g j : st.algebra) : Laurent R r) = ∏ j, (g j : Laurent R r) by
          rw [← Subalgebra.coe_val, map_prod]]
        exact laurent_homog_prod _ _ _ fun j _ => hg j
      rw [compB_mul_of_homog st _ _ hL]
      have h1 : compB st a (m - ∑ j, ls j) ∈
          st.chiFiltration χ (chiLevel χ (m - ∑ j, ls j)) :=
        st.mem_chiFiltration_of_isHomogeneousOfDegree χ (laurent_component_homog _ _)
      have h2 : (∏ j, g j : st.algebra) ∈ st.chiFiltration χ (∑ j, (chiLevel χ (ls j) : ℤ)) :=
        Ideal.subset_span ⟨p, g, ls, hg, le_rfl, rfl⟩
      refine st.chiFiltration_antitone χ ?_ (st.chiFiltration_mul_le χ _ _ (Ideal.mul_mem_mul h1 h2))
      apply chiFiltration_congr_le
      · have : (0 : ℤ) ≤ chiLevel χ (m - ∑ j, ls j) := by positivity
        linarith
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hE]
        simp only
        rw [chiFiltration_cast_eq]
        push_cast
        unfold chiLevel
        simp only [ZMod.natCast_zmod_val]
        rw [← map_sum, ← map_add, sub_add_cancel, sub_self]
    | zero =>
      intro a m
      rw [mul_zero, compB_zero]
      exact Ideal.zero_mem _
    | add y z _ _ hy hz =>
      intro a m
      rw [mul_add, compB_add]
      exact Ideal.add_mem _ (hy a m) (hz a m)
    | smul b y _ hy =>
      intro a m
      rw [smul_eq_mul, ← mul_assoc]
      exact hy (a * b) m
  refine ⟨i + (E l - i) % n, ?_, ?_, ?_, ?_⟩
  · have := Int.emod_nonneg (E l - i) hn.ne'
    linarith
  · have := Int.emod_lt_of_pos (E l - i) hn
    linarith
  · have h1 := Int.emod_add_mul_ediv (E l - i) n
    exact ⟨-((E l - i) / n), by
      show i + (E l - i) % n - E l = (n : ℤ) * -((E l - i) / n)
      linarith⟩
  · have := key x hxi 1 l
    rwa [one_mul, compB_self st hx] at this

section Filtration

variable {st : AffineStage R r} (D : st.StageFiltration)

theorem degreeMap_next_lam_last (M j : ℕ) (hM : 1 ≤ M) :
    D.degreeMap (D.next M j hM).lam (Fin.last r) = -((D.nu : ℤ) * j) := by
  have e1 : D.degreeMap (D.next M j hM).lam (Fin.last r) =
      (D.nu : ℤ) * (D.next M j hM).lam (Fin.last r) -
        ∑ i, (D.eps i : ℤ) * Fin.init (D.next M j hM).lam i := by
    simp only [AffineStage.StageFiltration.degreeMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Fin.snoc_last]
  have e2 : (D.next M j hM).lam (Fin.last r) = (M : ℤ) * ∑ i, (D.eps i : ℤ) * st.lam i - j := by
    simp only [AffineStage.StageFiltration.next, Fin.snoc_last]
  have e3 : Fin.init (D.next M j hM).lam = ((D.nu * M : ℕ) : ℤ) • st.lam := by
    simp only [AffineStage.StageFiltration.next, Fin.init_snoc]
  rw [e1, e2, e3]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i, (D.eps i : ℤ) * (((D.nu * M : ℕ) : ℤ) * st.lam i) =
      ((D.nu * M : ℕ) : ℤ) * ∑ i, (D.eps i : ℤ) * st.lam i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  push_cast
  ring

theorem toPlus_tauElem_last (M j : ℕ) (hM : 1 ≤ M) :
    D.toPlus M j hM ((D.next M j hM).tauElem (Fin.last r)) = D.plusT ^ D.nu := by
  classical
  apply Subtype.ext
  show AddMonoidAlgebra.mapDomain D.degreeMap
      (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) =
    (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) ^ D.nu
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow,
    one_pow]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [AffineStage.StageFiltration.degreeMap, Fin.init]
  · simp [AffineStage.StageFiltration.degreeMap, Fin.init]

theorem exists_next_of_mem_FF (M j : ℕ) (hM : 1 ≤ M) (x : st.algebra) (l : Fin r → ℤ)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) (c K : ℤ) (hc : x ∈ D.FF c)
    (hK : (D.nu : ℤ) * K - ∑ i, (D.eps i : ℤ) * l i = -c) :
    ∃ y : (D.next M j hM).algebra, (y : Laurent R (r + 1)).IsHomogeneousOfDegree (Fin.snoc l K) ∧
      ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) =
        AddMonoidAlgebra.single (Fin.snoc l (-c)) ((x : Laurent R r).coeff l) := by
  classical
  set a := (x : Laurent R r).coeff l
  have hxa : (x : Laurent R r) = AddMonoidAlgebra.single l a := laurent_eq_monomial hx
  have ha : a ∈ (D.next M j hM).J (Fin.snoc l K) := by
    show a ∈ D.plusIdeal (D.degreeMap (Fin.snoc l K))
    rw [PlusGenerators.degreeMap_snoc D]
    refine Submodule.mem_inf.2 ⟨?_, Submodule.mem_comap.2 ?_⟩
    · rw [Fin.init_snoc]
      exact x.2 l
    · rw [Fin.snoc_last, Fin.init_snoc, hK, neg_neg]
      refine Submodule.mem_map.2 ⟨x, hc, ?_⟩
      show (x : Laurent R r) = AddMonoidAlgebra.single l a
      exact hxa
  refine ⟨⟨Laurent.monomial (Fin.snoc l K) a, (D.next M j hM).monomial_mem_algebra ha⟩,
    Laurent.monomial_isHomogeneousOfDegree _ _, ?_⟩
  show AddMonoidAlgebra.mapDomain D.degreeMap (Laurent.monomial (Fin.snoc l K) a) = _
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single, PlusGenerators.degreeMap_snoc D, hK]

theorem exists_plus_of_mem_FF (x : st.algebra) (l : Fin r → ℤ)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) (c : ℤ) (hc : x ∈ D.FF c) :
    ∃ z : D.plus, (z : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (Fin.snoc l (-c)) ((x : Laurent R r).coeff l) := by
  classical
  set a := (x : Laurent R r).coeff l
  have hxa : (x : Laurent R r) = AddMonoidAlgebra.single l a := laurent_eq_monomial hx
  have ha : a ∈ D.plusIdeal (Fin.snoc l (-c)) := by
    refine Submodule.mem_inf.2 ⟨?_, Submodule.mem_comap.2 ?_⟩
    · rw [Fin.init_snoc]
      exact x.2 l
    · rw [Fin.snoc_last, Fin.init_snoc, neg_neg]
      refine Submodule.mem_map.2 ⟨x, hc, ?_⟩
      show (x : Laurent R r) = AddMonoidAlgebra.single l a
      exact hxa
  exact ⟨⟨_, (D.plusStage 1 0 le_rfl).monomial_mem_algebra ha⟩, rfl⟩

theorem single_snoc_mul_plusT_pow (l : Fin r → ℤ) (a : R) (c : ℤ) (k : ℕ) :
    (AddMonoidAlgebra.single (Fin.snoc l c) a : Laurent R (r + 1)) *
        ((D.plusT : D.plus) : Laurent R (r + 1)) ^ k =
      AddMonoidAlgebra.single (Fin.snoc l (c + k)) a := by
  show _ * (Laurent.monomial (Pi.single (Fin.last r) 1) 1 : Laurent R (r + 1)) ^ k = _
  simp only [Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp

theorem coe_includeBase_homog (x : st.algebra) (l : Fin r → ℤ)
    (hx : (x : Laurent R r).IsHomogeneousOfDegree l) :
    ((D.includeBase x : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (Fin.snoc l 0) ((x : Laurent R r).coeff l) := by
  show AddMonoidAlgebra.mapDomain AffineStage.StageFiltration.baseDegree (x : Laurent R r) = _
  conv_lhs => rw [laurent_eq_monomial hx]
  simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
  rfl

theorem toPlus_isHomogeneous (M j : ℕ) (hM : 1 ≤ M) (y : (D.next M j hM).algebra)
    {v : Fin (r + 1) → ℤ} (hy : (y : Laurent R (r + 1)).IsHomogeneousOfDegree v) :
    ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)).IsHomogeneousOfDegree (D.degreeMap v) := by
  have hz : ((D.toPlus M j hM y : D.plus) : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (D.degreeMap v) ((y : Laurent R (r + 1)).coeff v) := by
    show AddMonoidAlgebra.mapDomain D.degreeMap (y : Laurent R (r + 1)) = _
    conv_lhs => rw [laurent_eq_monomial hy]
    simp only [Laurent.monomial, AddMonoidAlgebra.mapDomain_single]
  rw [hz]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

end Filtration

theorem single_snoc_eq_mul (l : Fin r → ℤ) (a : R) (c : ℤ) :
    (AddMonoidAlgebra.single (Fin.snoc l c) a : Laurent R (r + 1)) =
      AddMonoidAlgebra.single (Fin.snoc l 0) a * Laurent.monomial (Pi.single (Fin.last r) c) 1 := by
  simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp

theorem snoc_add' (x y : Fin r → ℤ) (a b : ℤ) :
    (Fin.snoc (x + y) (a + b) : Fin (r + 1) → ℤ) = Fin.snoc x a + Fin.snoc y b := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem snoc_neg' (x : Fin r → ℤ) (a : ℤ) :
    (Fin.snoc (-x) (-a) : Fin (r + 1) → ℤ) = -Fin.snoc x a := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem chi_eq_zero_of_plusT_mem (st : AffineStage R r) [NeZero n] (hS1 : st.S1)
    (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime]
    (hT : (st.chiStageFiltration χ hS1).plusT ∈ qp) :
    ∀ m ∈ degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase), χ m = 0 := by
  by_contra hne
  obtain ⟨l, ⟨x, hx, hxq⟩, hχl⟩ := exists_mem_degreeSet_of_not χ _ hne
  have hlev : (1 : ℤ) ≤ chiLevel χ l := by
    have : chiLevel χ l ≠ 0 := fun h => hχl ((ZMod.val_eq_zero _).1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hx1 : x ∈ (st.chiStageFiltration χ hS1).FF 1 :=
    st.chiFiltration_antitone χ hlev (st.mem_chiFiltration_of_isHomogeneousOfDegree χ hx)
  obtain ⟨z, hz⟩ := exists_plus_of_mem_FF (st.chiStageFiltration χ hS1) x l hx 1 hx1
  have hzT : z * (st.chiStageFiltration χ hS1).plusT ^ 1 =
      (st.chiStageFiltration χ hS1).includeBase x := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hz,
      single_snoc_mul_plusT_pow (st.chiStageFiltration χ hS1),
      coe_includeBase_homog (st.chiStageFiltration χ hS1) x l hx]
    norm_num
  apply hxq
  rw [Ideal.mem_comap, ← hzT]
  exact Ideal.mul_mem_left _ _ (by simpa using hT)

theorem index_lt_of_plusT_mem (st : AffineStage R r) [NeZero n] (hn : 2 ≤ n) (hS1 : st.S1)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime]
    (hT : (st.chiStageFiltration χ hS1).plusT ∈ qp)
    (hq' : ((st.chiStageFiltration χ hS1).next M j hM).IsPoint
      (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
    {e : ℕ} (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ)
    (ht : ∀ k, ((t k : st.algebra) : Laurent R r).IsHomogeneousOfDegree (d k) ∧
      t k ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase))
    (hFF : ∀ i : ℤ, ((st.chiStageFiltration χ hS1).FF i).map (algebraMap st.algebra
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * ((chiLevel χ (d k) : ℕ) : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime
          (qp.comap (st.chiStageFiltration χ hS1).includeBase)) (t k) ^ b k = y})
    (hfin : (degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)).index ≠ 0) :
    0 < (degreeGroup (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))).index ∧
      (degreeGroup (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))).index <
        (degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)).index := by
  classical
  have hχ0 := chi_eq_zero_of_plusT_mem χ st hS1 qp hT
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast NeZero.one_le
  set E : (Fin r → ℤ) → ℤ := fun m => ∑ k, (chiLevel χ (Pi.single k 1) : ℤ) * m k with hE
  have hEadd : ∀ x y, E (x + y) = E x + E y := fun x y => by
    simp only [hE, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hEneg : ∀ x, E (-x) = -E x := fun x => by
    simp only [hE, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hε : ∀ l ∈ degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase),
      (n : ℤ) ∣ E l := fun l hl => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hE]
    simp only
    rw [chiFiltration_cast_eq]
    exact hχ0 l hl
  have hN : ∀ l ∈ degreeSet (qp.comap (st.chiStageFiltration χ hS1).includeBase),
      (Fin.snoc l (E l / n) : Fin (r + 1) → ℤ) ∈
        degreeSet (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    rintro l ⟨x, hx, hxq⟩
    have hdvd := hε l (AddSubgroup.subset_closure ⟨x, hx, hxq⟩)
    have hx0 : x ∈ (st.chiStageFiltration χ hS1).FF 0 := by
      rw [(st.chiStageFiltration χ hS1).FF_of_nonpos 0 le_rfl]
      trivial
    obtain ⟨y, hy, hye⟩ := exists_next_of_mem_FF (st.chiStageFiltration χ hS1) M j hM x l hx 0
      (E l / n) hx0
      (by show (n : ℤ) * (E l / n) - E l = -0; rw [Int.mul_ediv_cancel' hdvd]; simp)
    refine ⟨y, hy, fun hyq => hxq ?_⟩
    have hyx : (st.chiStageFiltration χ hS1).toPlus M j hM y =
        (st.chiStageFiltration χ hS1).includeBase x := by
      apply Subtype.ext
      rw [hye, coe_includeBase_homog (st.chiStageFiltration χ hS1) x l hx, neg_zero]
    rw [Ideal.mem_comap, ← hyx]
    exact Ideal.mem_comap.1 hyq
  have hbase : ∀ l ∈ degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase),
      (Fin.snoc l (E l / n) : Fin (r + 1) → ℤ) ∈
        degreeGroup (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    intro l hl
    induction hl using AddSubgroup.closure_induction with
    | mem x hx => exact AddSubgroup.subset_closure (hN x hx)
    | zero =>
      have : E 0 = 0 := by simp [hE]
      rw [this, Int.zero_ediv]
      have h0 : (Fin.snoc (0 : Fin r → ℤ) (0 : ℤ) : Fin (r + 1) → ℤ) = 0 := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [h0]
      exact zero_mem _
    | add x y hx hy ihx ihy =>
      rw [hEadd, Int.add_ediv_of_dvd_left (hε x hx), snoc_add']
      exact add_mem ihx ihy
    | neg x hx ih =>
      rw [hEneg, Int.neg_ediv_of_dvd (hε x hx), snoc_neg']
      exact neg_mem ih
  obtain ⟨y₀, hy₀, hy₀q⟩ := hq'.2.2
  have hz₀q : (st.chiStageFiltration χ hS1).toPlus M j hM y₀ ∉ qp :=
    fun h => hy₀q (Ideal.mem_comap.2 h)
  have hv : (st.chiStageFiltration χ hS1).degreeMap
      ((st.chiStageFiltration χ hS1).next M j hM).lam (Fin.last r) < 0 := by
    rw [degreeMap_next_lam_last (st.chiStageFiltration χ hS1) M j hM]
    have h1 : (1 : ℤ) ≤ ((st.chiStageFiltration χ hS1).nu : ℤ) := by
      exact_mod_cast (st.chiStageFiltration χ hS1).one_le_nu
    have h2 : (1 : ℤ) ≤ j := by exact_mod_cast hj
    nlinarith
  obtain ⟨k₀, ha₀, hk₀⟩ := PhaseTwoLocal.exists_notMem_of_monomial_presentation
    (st.chiStageFiltration χ hS1) qp t (fun k => chiLevel χ (d k))
    (fun k => st.mem_chiFiltration_of_isHomogeneousOfDegree χ (ht k).1) hFF
    ((st.chiStageFiltration χ hS1).toPlus M j hM y₀) _
    (toPlus_isHomogeneous (st.chiStageFiltration χ hS1) M j hM y₀ hy₀) hv hz₀q
  have hdvd₀ : (n : ℤ) ∣ E (d k₀) - (chiLevel χ (d k₀) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hE]
    simp only
    rw [chiFiltration_cast_eq]
    push_cast
    unfold chiLevel
    rw [ZMod.natCast_zmod_val, sub_self]
  set K₀ := (E (d k₀) - (chiLevel χ (d k₀) : ℤ)) / n
  have hK₀ : (n : ℤ) * K₀ - E (d k₀) = -((chiLevel χ (d k₀) : ℕ) : ℤ) := by
    rw [Int.mul_ediv_cancel' hdvd₀]
    ring
  obtain ⟨w₀, hw₀, hw₀e⟩ := exists_next_of_mem_FF (st.chiStageFiltration χ hS1) M j hM (t k₀)
    (d k₀) (ht k₀).1 (chiLevel χ (d k₀)) K₀
    (st.mem_chiFiltration_of_isHomogeneousOfDegree χ (ht k₀).1) hK₀
  have hw₀q : w₀ ∉ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    intro h
    refine hk₀ ((st.chiStageFiltration χ hS1).toPlus M j hM w₀) ?_ (Ideal.mem_comap.1 h)
    rw [hw₀e, single_snoc_eq_mul,
      ← coe_includeBase_homog (st.chiStageFiltration χ hS1) _ _ (ht k₀).1]
    rfl
  have hw₀M : (Fin.snoc (d k₀) K₀ : Fin (r + 1) → ℤ) ∈
      degreeGroup (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) :=
    AddSubgroup.subset_closure ⟨w₀, hw₀, hw₀q⟩
  have ha₀n : chiLevel χ (d k₀) < n := ZMod.val_lt _
  exact PhaseTwoLocal.index_lt_of_mem
    (degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase))
    (degreeGroup (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) n (by omega)
    (fun k => chiLevel χ (Pi.single k 1)) hε hbase (d k₀) K₀ (chiLevel χ (d k₀)) ha₀ ha₀n hK₀
    hw₀M hfin

private theorem nonunit_of_mem_map_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    (J : Ideal O) (hJ : J ≤ IsLocalRing.maximalIdeal O) {x : O ⧸ J}
    (hx : x ∈ (IsLocalRing.maximalIdeal O).map (Ideal.Quotient.mk J)) : ¬ IsUnit x := by
  obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
  rintro ⟨u, hu⟩
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : O ⧸ J)
  have h1 : Ideal.Quotient.mk J (w * v) = 1 := by
    rw [map_mul, hv, ← hu, Units.mul_inv]
  have h2 : w * v - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]
  have h3 : w * v ∈ IsLocalRing.maximalIdeal O := Ideal.mul_mem_right _ _ hw
  have h4 : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
    have := Ideal.sub_mem _ h3 (hJ h2)
    simpa using this
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h4)

private theorem mem_map_maximalIdeal_of_nonunit {O : Type*} [CommRing O] [IsLocalRing O]
    (J : Ideal O) {x : O ⧸ J} (hx : ¬ IsUnit x) :
    x ∈ (IsLocalRing.maximalIdeal O).map (Ideal.Quotient.mk J) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine Ideal.mem_map_of_mem _ ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact fun hw => hx (hw.map _)

theorem tauElem_last_mem_nonZeroDivisors {S : AffineStage R (r + 1)} :
    S.tauElem (Fin.last r) ∈ nonZeroDivisors S.algebra := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply Subtype.ext
  have h := congrArg (fun y : S.algebra => (y : Laurent R (r + 1)) *
    Laurent.monomial (-(Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)) 1) hx
  simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, zero_mul] at h
  rw [mul_assoc] at h
  have e1 : ((S.tauElem (Fin.last r) : S.algebra) : Laurent R (r + 1)) *
      Laurent.monomial (-(Pi.single (Fin.last r) 1 : Fin (r + 1) → ℤ)) 1 = 1 := by
    show Laurent.monomial _ 1 * Laurent.monomial _ 1 = 1
    simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      AddMonoidAlgebra.one_def]
  rw [e1, mul_one] at h
  exact h

theorem map_maximalIdeal_quotient_eq {O : Type*} [CommRing O] [IsLocalRing O]
    (J : Ideal O) (hJ : J ≤ IsLocalRing.maximalIdeal O) [IsLocalRing (O ⧸ J)] :
    (IsLocalRing.maximalIdeal O).map (Ideal.Quotient.mk J) = IsLocalRing.maximalIdeal (O ⧸ J) := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact ⟨nonunit_of_mem_map_maximalIdeal J hJ, mem_map_maximalIdeal_of_nonunit J⟩

theorem indep_transfer {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (φ : A ≃+* B) {s m : ℕ} (zA : Fin s → A) (zB : Fin m → B) (P : Fin m → Prop)
    [DecidablePred P] (σ : Fin s ≃ {k // P k}) (hzz : ∀ i, φ (zA i) = zB (σ i).1)
    (hB : ∀ α : Fin m → B, (∑ k ∈ Finset.univ.filter P, α k * zB k) ∈
        IsLocalRing.maximalIdeal B ^ 2 → ∀ k, P k → α k ∈ IsLocalRing.maximalIdeal B) :
    ∀ α : Fin s → A, ∑ i, α i * zA i ∈ IsLocalRing.maximalIdeal A ^ 2 →
      ∀ i, α i ∈ IsLocalRing.maximalIdeal A := by
  classical
  intro α hα i
  let α' : Fin m → B := fun k => if h : P k then φ (α (σ.symm ⟨k, h⟩)) else 0
  have hsum : ∑ k ∈ Finset.univ.filter P, α' k * zB k = φ (∑ i, α i * zA i) := by
    rw [map_sum, Finset.sum_subtype _ (p := P) (fun k => by simp), ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [map_mul, hzz]
    simp only [α', dif_pos (σ i').2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hmA : ∀ y : A, y ∈ IsLocalRing.maximalIdeal A ↔ φ y ∈ IsLocalRing.maximalIdeal B := by
    intro y
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff]
    exact ⟨fun h hu => h (by simpa using hu.map φ.symm), fun h hu => h (hu.map φ)⟩
  have hle : IsLocalRing.maximalIdeal A ≤ Ideal.comap φ (IsLocalRing.maximalIdeal B) :=
    fun y hy => (hmA y).1 hy
  have hsq : φ (∑ i, α i * zA i) ∈ IsLocalRing.maximalIdeal B ^ 2 := by
    have h2 := Ideal.mul_mono hle hle
    have h3 := Ideal.le_comap_mul φ (K := IsLocalRing.maximalIdeal B)
      (L := IsLocalRing.maximalIdeal B)
    rw [pow_two] at hα ⊢
    exact h3 (h2 hα)
  rw [← hsum] at hsq
  have hk := hB α' hsq (σ i).1 (σ i).2
  simp only [α', dif_pos (σ i).2, Subtype.coe_eta, Equiv.symm_apply_apply] at hk
  exact (hmA _).2 hk

theorem indep_split {O : Type*} [CommRing O] [IsLocalRing O] {r : ℕ}
    (τ : Fin (r + 1) → O) (P : Fin (r + 1) → Prop) (F : Finset (Fin (r + 1)))
    (hF : ∀ i, i ∈ F ↔ P i) (hlast : P (Fin.last r))
    {s : ℕ} (σ : Fin s ≃ {k : Fin r // P (Fin.castSucc k)})
    (h5 : ∀ (a₀ : O) (a : Fin s → O),
      a₀ * τ (Fin.last r) + ∑ i, a i * τ (Fin.castSucc (σ i).1) ∈ IsLocalRing.maximalIdeal O ^ 2 →
        a₀ ∈ IsLocalRing.maximalIdeal O ∧ ∀ i, a i ∈ IsLocalRing.maximalIdeal O) :
    ∀ a : Fin (r + 1) → O, (∑ i ∈ F, a i * τ i) ∈ IsLocalRing.maximalIdeal O ^ 2 →
      ∀ i, P i → a i ∈ IsLocalRing.maximalIdeal O := by
  classical
  intro a ha i hi
  have hlastF : Fin.last r ∈ F := (hF _).2 hlast
  have hsplit : ∑ i ∈ F, a i * τ i =
      a (Fin.last r) * τ (Fin.last r) +
        ∑ i', a (Fin.castSucc (σ i').1) * τ (Fin.castSucc (σ i').1) := by
    rw [← Finset.add_sum_erase _ _ hlastF]
    congr 1
    rw [Equiv.sum_comp σ (fun x : {k : Fin r // P (Fin.castSucc k)} =>
      a (Fin.castSucc x.1) * τ (Fin.castSucc x.1))]
    symm
    refine Finset.sum_bij (fun x _ => Fin.castSucc x.1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last _, (hF _).2 x.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext (Fin.castSucc_injective _ h)
    · intro i' hi'
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hi'
      refine ⟨⟨i'.castPred hne, ?_⟩, Finset.mem_univ _, ?_⟩
      · rw [Fin.castSucc_castPred]
        exact (hF _).1 hmem
      · exact Fin.castSucc_castPred i' hne
    · intro x _
      rfl
  rw [hsplit] at ha
  obtain ⟨h0, hrest⟩ := h5 _ _ ha
  induction i using Fin.lastCases with
  | last => exact h0
  | cast k =>
    have := hrest (σ.symm ⟨k, hi⟩)
    simpa using this

open Classical in

theorem regular_core {k : Type*} [Field k] [Algebra k R] (st : AffineStage R r) [NeZero n]
    (hS1 : st.S1) (M j : ℕ) (hM : 1 ≤ M)
    (hA : IsNoetherianRing ((st.chiStageFiltration χ hS1).next M j hM).algebra)
    (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime] (hqph : IsHomogeneousIdealOf qp)
    (hT : (st.chiStageFiltration χ hS1).plusT ∈ qp)
    (hreg : IsRegularLocalRing
      (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)))
    {e : ℕ} (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ)
    (ι : ∀ k', st.tauElem k' ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase) → Fin e)
    (ht : ∀ i, ((t i : st.algebra) : Laurent R r).IsHomogeneousOfDegree (d i) ∧
      t i ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase))
    (hspan : Ideal.span (Set.range fun i => algebraMap st.algebra
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)) (t i)) =
      IsLocalRing.maximalIdeal
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)))
    (hdim : ringKrullDim (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)) =
      ((e : ℕ∞) : WithBot ℕ∞))
    (hιτ : ∀ k' (hk : st.tauElem k' ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase)),
      t (ι k' hk) = st.tauElem k')
    (hιinj : ∀ k₁ k₂ (h₁ : st.tauElem k₁ ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase))
      (h₂ : st.tauElem k₂ ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase)),
      ι k₁ h₁ = ι k₂ h₂ → k₁ = k₂)
    (hFF : ∀ i : ℤ, ((st.chiStageFiltration χ hS1).FF i).map (algebraMap st.algebra
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * ((chiLevel χ (d k) : ℕ) : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime
          (qp.comap (st.chiStageFiltration χ hS1).includeBase)) (t k) ^ b k = y}) :
    IsRegularLocalRing
        (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) ∧
      ∀ a : Fin (r + 1) →
          Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)),
        (∑ i ∈ Finset.univ.filter (fun i => ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈
            (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))),
          a i * algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra
            (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
            (((st.chiStageFiltration χ hS1).next M j hM).tauElem i)) ∈
          IsLocalRing.maximalIdeal
            (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) ^ 2 →
        ∀ i, ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈
            (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) →
          a i ∈ IsLocalRing.maximalIdeal
            (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) := by
  have hOq' : IsNoetherianRing (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    IsLocalization.isNoetherianRing (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)).primeCompl _ hA
  have hntR : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply (inferInstance : ((qp.comap (st.chiStageFiltration χ hS1).includeBase)).IsPrime).ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : st.algebra) = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [h1]
    exact Ideal.zero_mem _
  have hιa : ∀ k' (hk : st.tauElem k' ∈ (qp.comap (st.chiStageFiltration χ hS1).includeBase)),
      chiLevel χ (d (ι k' hk)) = (st.chiStageFiltration χ hS1).eps k' := by
    intro k' hk
    have hd : d (ι k' hk) = Pi.single k' 1 := by
      by_contra hne
      have h1 := (ht (ι k' hk)).1 (Pi.single k' 1) (Ne.symm hne)
      rw [hιτ k' hk] at h1
      have h2 : ((st.tauElem k' : st.algebra) : Laurent R r).coeff (Pi.single k' 1) = 1 := by
        show (Laurent.monomial (Pi.single k' 1) (1 : R)).coeff (Pi.single k' 1) = 1
        simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]
      rw [h2] at h1
      exact one_ne_zero h1
    rw [hd]
    rfl
  obtain ⟨hregT, hindT⟩ := AffineStage.StageFiltration.plusTLocal_main (k := k) (st.chiStageFiltration χ hS1) M j hM qp hT
    hreg t (fun k => chiLevel χ (d k)) hspan hdim hFF ι (fun k' hk => ⟨hιτ k' hk, hιa k' hk⟩) hιinj
    (fun O _ _ _ _ t ht hdim a => laurentAdjoinQuotient_equiv t a ht hdim _ rfl)
    (fun A _ _ _ _ t ht hdim _ Q _ hQ =>
      PhaseTwoLocal.isRegularLocalRing_localization_mvPolynomial t ht hdim Q hQ)
  obtain ⟨φ, hφ⟩ := PhaseTwoLocal.exists_quotientEquiv_of_plusT_mem (st.chiStageFiltration χ hS1)
    (fun x l i hx hxi => chiFiltration_mem_of_congr χ st x l i hx hxi) M j hM qp hqph hT
  have := hregT
  have hregS : IsRegularLocalRing ((Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) ⧸ Ideal.span
      {algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r))}) :=
    IsRegularLocalRing.of_ringEquiv φ.symm
  have hlastmem : ((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r) ∈ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)) := by
    rw [Ideal.mem_comap, toPlus_tauElem_last (st.chiStageFiltration χ hS1)]
    exact Ideal.pow_mem_of_mem _ hT _ (by have := (st.chiStageFiltration χ hS1).one_le_nu; omega)
  have hS : algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r)) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) _ _).2 hlastmem
  have hSnz : algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r)) ∈
      nonZeroDivisors (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    IsLocalization.map_nonZeroDivisors_le (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)).primeCompl (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
      ⟨_, tauElem_last_mem_nonZeroDivisors, rfl⟩
  let σ := (Fintype.equivFin {k' : Fin r //
    (st.chiStageFiltration χ hS1).toPlus M j hM (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc k')) ∈ qp}).symm
  have hzm : ∀ i, algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc (σ i).1)) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) :=
    fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) _ _).2
      (Ideal.mem_comap.2 (σ i).2)
  have hTm : Ideal.span {(algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp) (st.chiStageFiltration χ hS1).plusT)} ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime qp) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ qp _).2 hT
  have hmapeq := map_maximalIdeal_quotient_eq
    (Ideal.span {(algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp) (st.chiStageFiltration χ hS1).plusT)}) hTm
  rw [hmapeq] at hindT
  have hz := indep_transfer φ
    (fun i => Ideal.Quotient.mk (Ideal.span {(algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM)))
        (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r)))})
      (algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc (σ i).1))))
    (fun k' => Ideal.Quotient.mk (Ideal.span {(algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp)
        (st.chiStageFiltration χ hS1).plusT)})
      (algebraMap (st.chiStageFiltration χ hS1).plus (Localization.AtPrime qp)
        ((st.chiStageFiltration χ hS1).toPlus M j hM (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc k')))))
    (fun k' => (st.chiStageFiltration χ hS1).toPlus M j hM (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc k')) ∈ qp) σ
    (fun i => hφ _) hindT
  obtain ⟨hreg', hind5⟩ := PhaseTwoLocal.isRegularLocalRing_of_quotient
    (algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.last r))) hS hSnz
    (fun i => algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem (Fin.castSucc (σ i).1))) hzm hz
  refine ⟨hreg', fun a ha i hi => indep_split
    (fun i => algebraMap ((st.chiStageFiltration χ hS1).next M j hM).algebra (Localization.AtPrime (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) (((st.chiStageFiltration χ hS1).next M j hM).tauElem i))
    (fun i => ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ (qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM))) _ (fun i => by simp) hlastmem
    (σ.trans (Equiv.subtypeEquivRight fun k' => Ideal.mem_comap.symm)) ?_ a ha i hi⟩
  intro a₀ a' h
  simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe] at h
  exact hind5 a₀ a' h

end PhaseTwoPlusT

end LargeCharacteristic.CharZero

end
