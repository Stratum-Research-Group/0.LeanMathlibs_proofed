import LargeCharacteristic.Mixed.LogStage.FirstStageChart

noncomputable section

open IsLocalRing

namespace LargeCharacteristic.Mixed

namespace FirstStageGraded

def fsrN (a : ℤ) : ℕ := (1 - a).toNat / 2

theorem fsrN_of_nonneg {a : ℤ} (h : 0 ≤ a) : fsrN a = 0 := by
  unfold fsrN; omega

theorem fsrN_add_le (a b : ℤ) : fsrN (a + b) ≤ fsrN a + fsrN b := by
  unfold fsrN; omega

theorem fsrN_sub_one_of_even {a : ℤ} (h0 : a ≤ 0) (he : Even a) : fsrN (a - 1) = fsrN a + 1 := by
  rw [Int.even_iff] at he; unfold fsrN; omega

theorem fsrN_sub_one_of_not {a : ℤ} (h : ¬ (Even a ∧ a ≤ 0)) : fsrN (a - 1) = fsrN a := by
  rw [Int.even_iff] at h; unfold fsrN; omega

theorem fsrN_add_of_even {a b : ℤ} (ha : Even a ∧ a ≤ 0) (hb : Even b ∧ b ≤ 0) :
    fsrN (a + b) = fsrN a + fsrN b := by
  rw [Int.even_iff] at ha hb; unfold fsrN; omega

theorem fsrN_add_lt {a b : ℤ} (hab : Even (a + b) ∧ a + b ≤ 0)
    (h : ¬ ((Even a ∧ a ≤ 0) ∧ (Even b ∧ b ≤ 0))) : fsrN (a + b) < fsrN a + fsrN b := by
  rw [Int.even_iff] at hab; rw [Int.even_iff, Int.even_iff] at h; unfold fsrN; omega

variable {A : Type*} [CommRing A] {r : ℕ}

def fsrG (T : Finset (Fin r)) (z : Fin r → A) (l : Fin r → ℤ) : A :=
  ∏ j ∈ T, z j ^ fsrN (l j)

theorem fsrG_dvd (T : Finset (Fin r)) (z : Fin r → A) (l m : Fin r → ℤ) :
    fsrG T z (l + m) ∣ fsrG T z l * fsrG T z m := by
  unfold fsrG
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => by
    rw [← pow_add]
    exact pow_dvd_pow _ (by simpa using fsrN_add_le (l j) (m j))

theorem fsrG_of_nonneg (T : Finset (Fin r)) (z : Fin r → A) {l : Fin r → ℤ}
    (hl : ∀ j ∈ T, 0 ≤ l j) : fsrG T z l = 1 :=
  Finset.prod_eq_one fun j hj => by rw [fsrN_of_nonneg (hl j hj), pow_zero]

theorem fsrG_single (T : Finset (Fin r)) (z : Fin r → A) (j : Fin r) (a : ℤ) :
    fsrG T z (Pi.single j a) = if j ∈ T then z j ^ fsrN a else 1 := by
  classical
  unfold fsrG
  have h0 : ∀ k ∈ T, k ≠ j → z k ^ fsrN ((Pi.single j a : Fin r → ℤ) k) = 1 := fun k _ hk => by
    rw [show (Pi.single j a : Fin r → ℤ) k = 0 by simp [hk],
      fsrN_of_nonneg le_rfl, pow_zero]
  split_ifs with hj
  · rw [Finset.prod_eq_single_of_mem j hj h0, Pi.single_eq_same]
  · exact Finset.prod_eq_one fun k hk => h0 k hk (fun h => hj (h ▸ hk))

def fsrPos (T : Finset (Fin r)) (l : Fin r → ℤ) : Prop :=
  ∀ i, i ∉ T → 0 ≤ l i

open Classical in

def fsrJ (T : Finset (Fin r)) (z : Fin r → A) (l : Fin r → ℤ) : Ideal A :=
  if fsrPos T l then Ideal.span {fsrG T z l} else ⊥

def fsrJall (T : Finset (Fin r)) (z : Fin r → A) (l : Fin r → ℤ) : Ideal A :=
  Ideal.span {fsrG T z l}

theorem fsrJall_mul (T : Finset (Fin r)) (z : Fin r → A) (l m : Fin r → ℤ) :
    fsrJall T z l * fsrJall T z m ≤ fsrJall T z (l + m) := by
  unfold fsrJall
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_span_singleton]
  exact fsrG_dvd T z l m

theorem fsrJ_mul (T : Finset (Fin r)) (z : Fin r → A) (l m : Fin r → ℤ) :
    fsrJ T z l * fsrJ T z m ≤ fsrJ T z (l + m) := by
  unfold fsrJ
  by_cases h1 : fsrPos T l
  · by_cases h2 : fsrPos T m
    · have h3 : fsrPos T (l + m) := fun i hi => by
        simpa using add_nonneg (h1 i hi) (h2 i hi)
      rw [if_pos h1, if_pos h2, if_pos h3]
      exact fsrJall_mul T z l m
    · rw [if_neg h2, Ideal.mul_bot]
      exact bot_le
  · rw [if_neg h1, Ideal.bot_mul]
    exact bot_le

theorem fsrJall_zero (T : Finset (Fin r)) (z : Fin r → A) : fsrJall T z 0 = ⊤ := by
  unfold fsrJall
  rw [fsrG_of_nonneg T z (l := 0) (fun j _ => by simp), Ideal.span_singleton_one]

theorem fsrJ_zero (T : Finset (Fin r)) (z : Fin r → A) : fsrJ T z 0 = ⊤ := by
  unfold fsrJ
  rw [if_pos (show fsrPos T 0 from fun i _ => by simp)]
  exact fsrJall_zero T z

def fsrAlgOf (J : (Fin r → ℤ) → Ideal A) (hJ0 : J 0 = ⊤)
    (hJ : ∀ l m, J l * J m ≤ J (l + m)) : Subalgebra A (Laurent A r) where
  carrier := {x | ∀ l, x.coeff l ∈ J l}
  zero_mem' := fun l => by simp
  add_mem' := fun {x y} hx hy l => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Ideal.add_mem _ (hx l) (hy l)
  mul_mem' := fun {x y} hx hy l => by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_
    dsimp only
    split_ifs with h
    · subst h
      exact hJ _ _ (Ideal.mul_mem_mul (hx a) (hy b))
    · exact Ideal.zero_mem _
  algebraMap_mem' := fun c l => by
    classical
    by_cases h : l = 0
    · subst h
      rw [hJ0]
      trivial
    · rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single]
      simp [Ne.symm h]

theorem fsrAlgOf_mem {J : (Fin r → ℤ) → Ideal A} {hJ0 : J 0 = ⊤}
    {hJ : ∀ l m, J l * J m ≤ J (l + m)} {x : Laurent A r} :
    x ∈ fsrAlgOf J hJ0 hJ ↔ ∀ l, x.coeff l ∈ J l :=
  Iff.rfl

theorem fsrAlgOf_monomial_mem {J : (Fin r → ℤ) → Ideal A} {hJ0 : J 0 = ⊤}
    {hJ : ∀ l m, J l * J m ≤ J (l + m)} (k : Fin r → ℤ) (c : A) :
    (Laurent.monomial k c : Laurent A r) ∈ fsrAlgOf J hJ0 hJ ↔ c ∈ J k := by
  classical
  rw [fsrAlgOf_mem]
  constructor
  · intro h
    simpa [Laurent.monomial, AddMonoidAlgebra.coeff_single] using h k
  · intro h m
    by_cases hm : k = m
    · subst hm
      simpa [Laurent.monomial, AddMonoidAlgebra.coeff_single] using h
    · simp [Laurent.monomial, AddMonoidAlgebra.coeff_single, hm]

def fsrPoly (T : Finset (Fin r)) (z : Fin r → A) : Subalgebra A (Laurent A r) :=
  fsrAlgOf (fsrJ T z) (fsrJ_zero T z) (fsrJ_mul T z)

def fsrAll (T : Finset (Fin r)) (z : Fin r → A) : Subalgebra A (Laurent A r) :=
  fsrAlgOf (fsrJall T z) (fsrJall_zero T z) (fsrJall_mul T z)

theorem fsr_monomial_single_mul (k : Fin r) (a b : ℤ) (c d : A) :
    (Laurent.monomial (Pi.single k a) c : Laurent A r) * Laurent.monomial (Pi.single k b) d =
      Laurent.monomial (Pi.single k (a + b)) (c * d) := by
  simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single, Pi.single_add]

theorem fsr_monomial_zero_one : (Laurent.monomial 0 1 : Laurent A r) = 1 := by
  simp [Laurent.monomial, AddMonoidAlgebra.one_def]

theorem fsr_single_z_mem_chart (T : Finset (Fin r)) (z : Fin r → A) (k : Fin r) (a : ℤ) :
    (Laurent.monomial (Pi.single k a) (z k ^ fsrN a) : Laurent A r) ∈ firstStageChart T z := by
  have hτ : (Laurent.monomial (Pi.single k 1) 1 : Laurent A r) ∈ firstStageChart T z :=
    (firstStageChartTau T z k).2
  have hv : (Laurent.monomial (Pi.single k (-2)) (z k) : Laurent A r) ∈ firstStageChart T z :=
    (firstStageChartV T z k).2

  have hpos : ∀ n : ℕ, (Laurent.monomial (Pi.single k (n : ℤ)) (z k ^ fsrN n) : Laurent A r) ∈
      firstStageChart T z := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, Pi.single_zero, fsrN_of_nonneg le_rfl, pow_zero]
      rw [fsr_monomial_zero_one]
      exact Subalgebra.one_mem _
    | succ n ih =>
      have h := Subalgebra.mul_mem _ ih hτ
      rw [fsr_monomial_single_mul, fsrN_of_nonneg (by positivity), pow_zero, one_mul] at h
      rw [fsrN_of_nonneg (by positivity), pow_zero]
      simpa using h

  have hstep : ∀ b : ℤ, b ≤ 1 →
      (Laurent.monomial (Pi.single k b) (z k ^ fsrN b) : Laurent A r) ∈ firstStageChart T z →
      (Laurent.monomial (Pi.single k (b - 2)) (z k ^ fsrN (b - 2)) : Laurent A r) ∈
        firstStageChart T z := by
    intro b hb h
    have h2 := Subalgebra.mul_mem _ h hv
    rw [fsr_monomial_single_mul] at h2
    have hn : fsrN (b - 2) = fsrN b + 1 := by unfold fsrN; omega
    rw [hn, pow_succ]
    simpa [sub_eq_add_neg] using h2
  have hneg : ∀ m : ℕ, (Laurent.monomial (Pi.single k (-2 * (m : ℤ))) (z k ^ fsrN (-2 * (m : ℤ))) :
        Laurent A r) ∈ firstStageChart T z ∧
      (Laurent.monomial (Pi.single k (1 - 2 * (m : ℤ))) (z k ^ fsrN (1 - 2 * (m : ℤ))) :
        Laurent A r) ∈ firstStageChart T z := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using hpos 0, by simpa using hpos 1⟩
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · have := hstep _ (by omega) ih.1
        rwa [show -2 * (m : ℤ) - 2 = -2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at this
      · have := hstep _ (by omega) ih.2
        rwa [show 1 - 2 * (m : ℤ) - 2 = 1 - 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hcases : 0 ≤ a ∨ a = -2 * (fsrN a : ℤ) ∨ a = 1 - 2 * (fsrN a : ℤ) := by
    unfold fsrN; omega
  rcases hcases with h | h | h
  · have := hpos a.toNat
    rwa [Int.toNat_of_nonneg h] at this
  · have := (hneg (fsrN a)).1
    rwa [← h] at this
  · have := (hneg (fsrN a)).2
    rwa [← h] at this

theorem fsr_single_mem_chart_of_not_mem (T : Finset (Fin r)) (z : Fin r → A) {k : Fin r}
    (hk : k ∉ T) (a : ℤ) :
    (Laurent.monomial (Pi.single k a) 1 : Laurent A r) ∈ firstStageChart T z := by
  have hτ : (Laurent.monomial (Pi.single k 1) 1 : Laurent A r) ∈ firstStageChart T z :=
    (firstStageChartTau T z k).2
  have hw : (Laurent.monomial (-(Pi.single k 1 : Fin r → ℤ)) 1 : Laurent A r) ∈
      firstStageChart T z :=
    Algebra.subset_adjoin (Or.inr ⟨k, by simpa using hk, rfl⟩)
  rw [← Pi.single_neg] at hw
  induction a using Int.induction_on with
  | zero =>
    rw [Pi.single_zero, fsr_monomial_zero_one]
    exact Subalgebra.one_mem _
  | succ n ih =>
    have h := Subalgebra.mul_mem _ ih hτ
    rwa [fsr_monomial_single_mul, one_mul] at h
  | pred n ih =>
    have h := Subalgebra.mul_mem _ ih hw
    rwa [fsr_monomial_single_mul, one_mul, ← sub_eq_add_neg] at h

theorem fsr_monomial_g_mem_chart (T : Finset (Fin r)) (z : Fin r → A) (l : Fin r → ℤ) :
    (Laurent.monomial l (fsrG T z l) : Laurent A r) ∈ firstStageChart T z := by
  classical
  have h : (Laurent.monomial l (fsrG T z l) : Laurent A r) =
      ∏ k, Laurent.monomial (Pi.single k (l k)) (if k ∈ T then z k ^ fsrN (l k) else 1) := by
    simp only [Laurent.monomial]
    rw [AddMonoidAlgebra.prod_single, Finset.univ_sum_single, Finset.prod_ite_mem,
      Finset.univ_inter]
    rfl
  rw [h]
  refine Subalgebra.prod_mem _ fun k _ => ?_
  split_ifs with hk
  · exact fsr_single_z_mem_chart T z k (l k)
  · exact fsr_single_mem_chart_of_not_mem T z hk (l k)

theorem fsr_monomial_mem_chart (T : Finset (Fin r)) (z : Fin r → A) (l : Fin r → ℤ) {c : A}
    (hc : c ∈ Ideal.span {fsrG T z l}) :
    (Laurent.monomial l c : Laurent A r) ∈ firstStageChart T z := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  have : (Laurent.monomial l (d * fsrG T z l) : Laurent A r) = d • Laurent.monomial l (fsrG T z l) := by
    simp [Laurent.monomial]
  rw [this]
  exact Subalgebra.smul_mem _ (fsr_monomial_g_mem_chart T z l) d

theorem fsrAll_le_chart (T : Finset (Fin r)) (z : Fin r → A) :
    fsrAll T z ≤ firstStageChart T z := by
  intro x hx
  rw [← AddMonoidAlgebra.sum_coeff_single x]
  unfold Finsupp.sum
  exact Subalgebra.sum_mem _ fun l _ => fsr_monomial_mem_chart T z l (hx l)

theorem chart_le_fsrAll (T : Finset (Fin r)) (z : Fin r → A) :
    firstStageChart T z ≤ fsrAll T z := by
  refine Algebra.adjoin_le ?_
  rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, hi, rfl⟩)
  · show Laurent.monomial (Pi.single j 1) 1 ∈ fsrAll T z
    rw [fsrAll, fsrAlgOf_monomial_mem, fsrJall, fsrG_single]
    split_ifs <;> simp [fsrN]
  · rw [SetLike.mem_coe, fsrAll, fsrAlgOf_monomial_mem, fsrJall, fsrG_single]
    split_ifs
    · simp [fsrN]
    · simp
  · rw [SetLike.mem_coe, fsrAll, fsrAlgOf_monomial_mem, fsrJall, ← Pi.single_neg, fsrG_single,
      if_neg (by simpa using hi)]
    simp

theorem fsrPoly_le_fsrAll (T : Finset (Fin r)) (z : Fin r → A) : fsrPoly T z ≤ fsrAll T z := by
  intro x hx l
  have := hx l
  unfold fsrJ at this
  split_ifs at this
  · exact this
  · rw [Ideal.mem_bot.mp this]
    exact Ideal.zero_mem _

theorem fsrPoly_le_chart (T : Finset (Fin r)) (z : Fin r → A) : fsrPoly T z ≤ firstStageChart T z :=
  (fsrPoly_le_fsrAll T z).trans (fsrAll_le_chart T z)

theorem fsrPoly_tau_mem (T : Finset (Fin r)) (z : Fin r → A) (j : Fin r) :
    (Laurent.tau j : Laurent A r) ∈ fsrPoly T z := by
  show Laurent.monomial (Pi.single j 1) 1 ∈ fsrPoly T z
  rw [fsrPoly, fsrAlgOf_monomial_mem, fsrJ,
    if_pos (show fsrPos T (Pi.single j 1) from fun i _ => by rw [Pi.single_apply]; split_ifs <;> norm_num),
    fsrG_single]
  split_ifs <;> simp [fsrN]

abbrev fsrIdx (T : Finset (Fin r)) := {l : Fin r → ℤ // fsrPos T l}

theorem fsr_g_mem_fsrPoly (T : Finset (Fin r)) (z : Fin r → A) (l : fsrIdx T) :
    (Laurent.monomial l.1 (fsrG T z l.1) : Laurent A r) ∈ fsrPoly T z := by
  rw [fsrPoly, fsrAlgOf_monomial_mem, fsrJ, if_pos l.2]
  exact Ideal.mem_span_singleton_self _

def fsrVec (T : Finset (Fin r)) (z : Fin r → A) (l : fsrIdx T) : fsrPoly T z :=
  ⟨_, fsr_g_mem_fsrPoly T z l⟩

theorem fsrG_ne_zero [IsDomain A] {T : Finset (Fin r)} {z : Fin r → A}
    (hz0 : ∀ j ∈ T, z j ≠ 0) (l : Fin r → ℤ) : fsrG T z l ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hz0 j hj)

theorem fsrVec_linearIndependent [IsDomain A] {T : Finset (Fin r)} {z : Fin r → A}
    (hz0 : ∀ j ∈ T, z j ≠ 0) : LinearIndependent A (fsrVec T z) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h : (∑ x ∈ s, c x • (fsrVec T z x : Laurent A r)).coeff i.1 = 0 := by
    have := congrArg (fun y : fsrPoly T z => (y : Laurent A r).coeff i.1) hs
    simpa using this
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i] at h
  · have h' : c i * fsrG T z i.1 = 0 := by
      simpa [fsrVec, Laurent.monomial] using h
    exact (mul_eq_zero.mp h').resolve_right (fsrG_ne_zero hz0 _)
  · intro x _ hx
    have hne : x.1 ≠ i.1 := fun e => hx (Subtype.ext e)
    simp [fsrVec, Laurent.monomial, hne]
  · intro h'
    exact absurd hi h'

theorem fsrVec_span (T : Finset (Fin r)) (z : Fin r → A) :
    ⊤ ≤ Submodule.span A (Set.range (fsrVec T z)) := by
  classical
  rintro ⟨x, hx⟩ -
  have hmem : ∀ l, (Laurent.monomial l (x.coeff l) : Laurent A r) ∈ fsrPoly T z :=
    fun l => (fsrAlgOf_monomial_mem l _).mpr (hx l)
  have hx' : (⟨x, hx⟩ : fsrPoly T z) = ∑ l ∈ x.coeff.support, (⟨_, hmem l⟩ : fsrPoly T z) := by
    apply Subtype.ext
    change x = _
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
    rfl
  rw [hx']
  refine Submodule.sum_mem _ fun l _ => ?_
  have hl := hx l
  change x.coeff l ∈ fsrJ T z l at hl
  unfold fsrJ at hl
  split_ifs at hl with hp
  · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hl
    have : (⟨_, hmem l⟩ : fsrPoly T z) = d • fsrVec T z ⟨l, hp⟩ := by
      apply Subtype.ext
      simp [fsrVec, Laurent.monomial, ← hd]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have : (⟨_, hmem l⟩ : fsrPoly T z) = 0 := by
      apply Subtype.ext
      simp [Laurent.monomial, Ideal.mem_bot.mp hl]
    rw [this]
    exact Submodule.zero_mem _

def fsrBasis [IsDomain A] {T : Finset (Fin r)} {z : Fin r → A} (hz0 : ∀ j ∈ T, z j ≠ 0) :
    Module.Basis (fsrIdx T) A (fsrPoly T z) :=
  Module.Basis.mk (fsrVec_linearIndependent hz0) (fsrVec_span T z)

theorem fsrBasis_apply [IsDomain A] {T : Finset (Fin r)} {z : Fin r → A} (hz0 : ∀ j ∈ T, z j ≠ 0)
    (l : fsrIdx T) : fsrBasis hz0 l = fsrVec T z l :=
  Module.Basis.mk_apply _ _ _

theorem fsrPoly_free [IsDomain A] {T : Finset (Fin r)} {z : Fin r → A} (hz0 : ∀ j ∈ T, z j ≠ 0) :
    Module.Free A (fsrPoly T z) :=
  Module.Free.of_basis (fsrBasis hz0)

end FirstStageGraded

end LargeCharacteristic.Mixed

end
