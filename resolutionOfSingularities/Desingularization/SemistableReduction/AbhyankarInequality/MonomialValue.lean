import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
import Desingularization.SemistableReduction.AbhyankarInequality.LocalMonomializationProperties
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarMonomialValue
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_sum_eq_sup_of_valuation_ne {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Ω)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j ≠ 0 → w (f i) ≠ w (f j)) :
    w (∑ i ∈ s, f i) = s.sup (fun i => w (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sup_insert]
    have ih' := ih (fun i hi l hl hil => hd i (Finset.mem_insert_of_mem hi) l
      (Finset.mem_insert_of_mem hl) hil)
    by_cases hne : w (f j) = w (∑ i ∈ s, f i)
    · by_cases h0 : f j = 0
      · rw [h0, zero_add, ih', map_zero]; simp
      · exfalso
        have hs : s.Nonempty := by
          rcases s.eq_empty_or_nonempty with rfl | h
          · rw [Finset.sum_empty, map_zero, Valuation.zero_iff] at hne; exact absurd hne h0
          · exact h
        obtain ⟨l, hl, hl'⟩ := Finset.exists_mem_eq_sup s hs (fun i => w (f i))
        have hjl : j ≠ l := fun h => hj (h ▸ hl)
        have hfl : f l ≠ 0 := by
          intro h; apply h0; rw [← Valuation.zero_iff w, hne, ih', hl', h, map_zero]
        exact hd j (Finset.mem_insert_self _ _) l (Finset.mem_insert_of_mem hl) hjl h0 hfl
          (by rw [hne, ih', hl'])
    · rw [Valuation.map_add_of_distinct_val _ hne, ih']

noncomputable def monomialValue (w : Valuation Ω ℝ≥0) {r : ℕ} (x : Fin r → Ω) (e : Fin r → ℤ) : ℝ≥0 :=
  ∏ i, w (x i) ^ e i

variable {r : ℕ}

theorem monomialValue_ne_zero {x : Fin r → Ω} (hx : ∀ i, x i ≠ 0) (e : Fin r → ℤ) : monomialValue w x e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ ((Valuation.ne_zero_iff w).2 (hx i))

theorem monomialValue_add {x : Fin r → Ω} (hx : ∀ i, x i ≠ 0) (e f : Fin r → ℤ) :
    monomialValue w x (e + f) = monomialValue w x e * monomialValue w x f := by
  simp only [monomialValue, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ ((Valuation.ne_zero_iff w).2 (hx i)) _ _

theorem monomialValue_neg (x : Fin r → Ω) (e : Fin r → ℤ) : monomialValue w x (-e) = (monomialValue w x e)⁻¹ := by
  simp [monomialValue, zpow_neg, Finset.prod_inv_distrib]

theorem monomialValue_sub {x : Fin r → Ω} (hx : ∀ i, x i ≠ 0) (e f : Fin r → ℤ) :
    monomialValue w x (e - f) = monomialValue w x e * (monomialValue w x f)⁻¹ := by
  rw [sub_eq_add_neg, monomialValue_add hx, monomialValue_neg]

theorem monomialValue_snoc (x : Fin (r + 1) → Ω) (e : Fin r → ℤ) (n : ℤ) :
    monomialValue w x (Fin.snoc (α := fun _ => ℤ) e n) = monomialValue w (fun i => x i.castSucc) e * w (x (Fin.last r)) ^ n := by
  simp [monomialValue, Fin.prod_univ_castSucc]

theorem monomialValue_zero (x : Fin r → Ω) : monomialValue w x 0 = 1 := by simp [monomialValue]

theorem multiplicativelyIndependentValues_castSucc {x : Fin (r + 1) → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x) :
    Desingularization.MultiplicativelyIndependentValues w (fun i => x i.castSucc) := by
  refine ⟨fun i => hx.1 _, fun a ha => ?_⟩
  have h := hx.2 (Fin.snoc (α := fun _ => ℤ) a 0) (by
    have := monomialValue_snoc (w := w) x a 0
    simp only [monomialValue] at this ha
    rw [this, ha]; simp)
  funext i
  have := congrFun h i.castSucc
  simpa using this

theorem valuation_eval_last_eq_sup {K : IntermediateField k Ω} (x : Fin (r + 1) → Ω) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hK : ∀ z ∈ K, z ≠ 0 → ∃ e, w z = monomialValue w (fun i => x i.castSucc) e)
    (G : Polynomial Ω) (hG : ∀ i, G.coeff i ∈ K) :
    w (G.eval (x (Fin.last r))) =
      (Finset.range (G.natDegree + 1)).sup (fun i => w (G.coeff i * x (Fin.last r) ^ i)) := by
  rw [eval_eq_sum_range]
  apply valuation_sum_eq_sup_of_valuation_ne
  intro i _ j _ hij hi hj heq
  have hci : G.coeff i ≠ 0 := left_ne_zero_of_mul hi
  have hcj : G.coeff j ≠ 0 := left_ne_zero_of_mul hj
  obtain ⟨e, he⟩ := hK _ (hG i) hci
  obtain ⟨f, hf⟩ := hK _ (hG j) hcj
  set a := x (Fin.last r)
  have ha : w a ≠ 0 := (Valuation.ne_zero_iff w).2 (hx.1 _)
  rw [map_mul, map_mul, map_pow, map_pow, he, hf] at heq
  have hx' : ∀ i, x (Fin.castSucc i) ≠ 0 := fun i => hx.1 _
  have hmf := monomialValue_ne_zero (w := w) hx' f
  have h1 : monomialValue w x (Fin.snoc (α := fun _ => ℤ) (e - f) ((i : ℤ) - j)) = 1 := by
    rw [monomialValue_snoc, monomialValue_sub hx', zpow_sub₀ ha, zpow_natCast, zpow_natCast]
    have : monomialValue w (fun i => x i.castSucc) e * (monomialValue w (fun i => x i.castSucc) f)⁻¹ *
        (w a ^ i / w a ^ j) = (monomialValue w (fun i => x i.castSucc) e * w a ^ i) *
        (monomialValue w (fun i => x i.castSucc) f * w a ^ j)⁻¹ := by
      rw [mul_inv, div_eq_mul_inv]; ring
    rw [this, heq, mul_inv_cancel₀ (mul_ne_zero hmf (pow_ne_zero _ ha))]
  have h2 := congrFun (hx.2 _ h1) (Fin.last r)
  simp only [Fin.snoc_last, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at h2
  exact hij h2

theorem isGaussVariable_last {K : IntermediateField k Ω} (x : Fin (r + 1) → Ω) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hK : ∀ z ∈ K, z ≠ 0 → ∃ e, w z = monomialValue w (fun i => x i.castSucc) e) :
    IsGaussVariable w K (x (Fin.last r)) := by
  refine ⟨hx.1 _, fun G hG i => ?_⟩
  rw [valuation_eval_last_eq_sup x hx hK G hG]
  by_cases hi : i ≤ G.natDegree
  · rw [← map_pow, ← map_mul]
    exact Finset.le_sup (f := fun i => w (G.coeff i * x (Fin.last r) ^ i))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), map_zero, zero_mul]; exact zero_le

theorem exists_valuation_aeval_last_eq_monomialValue {K : IntermediateField k Ω} (x : Fin (r + 1) → Ω) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hK : ∀ z ∈ K, z ≠ 0 → ∃ e, w z = monomialValue w (fun i => x i.castSucc) e) (P : K[X])
    (hP : aeval (x (Fin.last r)) P ≠ 0) : ∃ e, w (aeval (x (Fin.last r)) P) = monomialValue w x e := by
  set G := P.map (algebraMap K Ω)
  have hG : ∀ i, G.coeff i ∈ K := fun i => by simp [G, coeff_map]
  have hev : aeval (x (Fin.last r)) P = G.eval (x (Fin.last r)) := by
    rw [aeval_def, eval_map]
  rw [hev] at hP ⊢
  rw [valuation_eval_last_eq_sup x hx hK G hG]
  obtain ⟨J, -, hJ⟩ := Finset.exists_mem_eq_sup (Finset.range (G.natDegree + 1)) ⟨0, by simp⟩
    (fun i => w (G.coeff i * x (Fin.last r) ^ i))
  have hne : w (G.coeff J * x (Fin.last r) ^ J) ≠ 0 := by
    rw [← hJ, ← valuation_eval_last_eq_sup x hx hK G hG]; exact (Valuation.ne_zero_iff w).2 hP
  have hc : G.coeff J ≠ 0 := fun h => hne (by rw [h, zero_mul, map_zero])
  obtain ⟨e, he⟩ := hK _ (hG J) hc
  refine ⟨Fin.snoc (α := fun _ => ℤ) e J, ?_⟩
  rw [hJ, monomialValue_snoc, map_mul, map_pow, he, zpow_natCast]

theorem exists_valuation_eq_monomialValue_of_mem_sup_last {K : IntermediateField k Ω} (x : Fin (r + 1) → Ω) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hK : ∀ z ∈ K, z ≠ 0 → ∃ e, w z = monomialValue w (fun i => x i.castSucc) e) :
    ∀ z ∈ (K ⊔ k⟮x (Fin.last r)⟯ : IntermediateField k Ω), z ≠ 0 → ∃ e, w z = monomialValue w x e := by
  intro z hz h0
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars, mem_adjoin_simple_iff] at hz
  obtain ⟨P, Q, rfl⟩ := hz
  have hP : aeval (x (Fin.last r)) P ≠ 0 := fun h => h0 (by rw [h, zero_div])
  have hQ : aeval (x (Fin.last r)) Q ≠ 0 := fun h => h0 (by rw [h, div_zero])
  obtain ⟨e, he⟩ := exists_valuation_aeval_last_eq_monomialValue x hx hK P hP
  obtain ⟨f, hf⟩ := exists_valuation_aeval_last_eq_monomialValue x hx hK Q hQ
  exact ⟨e - f, by rw [map_div₀, he, hf, monomialValue_sub hx.1, div_eq_mul_inv]⟩

theorem range_eq_range_castSucc_union_last (x : Fin (r + 1) → Ω) :
    Set.range x = Set.range (fun i : Fin r => x i.castSucc) ∪ {x (Fin.last r)} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr rfl
    | cast j => exact Or.inl ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | h)
    · exact ⟨_, rfl⟩
    · rw [Set.mem_singleton_iff] at h; exact ⟨_, h.symm⟩

theorem essFiniteType_sup_adjoin_simple (L : IntermediateField k Ω) (z : Ω) (hL : Algebra.EssFiniteType k L) :
    Algebra.EssFiniteType k (L ⊔ k⟮z⟯ : IntermediateField k Ω) := by
  rw [IntermediateField.essFiniteType_iff] at hL ⊢
  exact IntermediateField.fg_sup hL ⟨{z}, by simp⟩

theorem essFiniteType_hasLocalMonomialization_sup_adjoin (hTriv : Charts.LocalUniformizationOfTrivial k Ω w) (hG : LocalMonomialization.LocalMonomializationGaussExtension k Ω w) (κ₀ : IntermediateField k Ω)
    (hκ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hfin : Algebra.EssFiniteType k κ₀) :
    ∀ (r : ℕ) (x : Fin r → Ω), Desingularization.MultiplicativelyIndependentValues w x →
      Algebra.EssFiniteType k (κ₀ ⊔ adjoin k (Set.range x) : IntermediateField k Ω) ∧
      HasLocalMonomialization w (κ₀ ⊔ adjoin k (Set.range x)) ∧
      ∀ z ∈ (κ₀ ⊔ adjoin k (Set.range x) : IntermediateField k Ω), z ≠ 0 → ∃ e, w z = monomialValue w x e
  | 0, x, _ => by
    have : (κ₀ ⊔ adjoin k (Set.range x)) = κ₀ := by
      rw [Set.range_eq_empty, adjoin_empty, sup_bot_eq]
    rw [this]
    exact ⟨hfin, hTriv κ₀ hfin (fun f hf h0 => hκ f hf h0),
      fun z hz h0 => ⟨0, by rw [monomialValue_zero, hκ z hz h0]⟩⟩
  | r + 1, x, hx => by
    obtain ⟨h1, h2, h3⟩ := essFiniteType_hasLocalMonomialization_sup_adjoin hTriv hG κ₀ hκ hfin r (fun i => x i.castSucc) (multiplicativelyIndependentValues_castSucc hx)
    have heq : (κ₀ ⊔ adjoin k (Set.range x)) =
        (κ₀ ⊔ adjoin k (Set.range fun i : Fin r => x i.castSucc)) ⊔ k⟮x (Fin.last r)⟯ := by
      rw [sup_assoc, ← adjoin_union, range_eq_range_castSucc_union_last]
    rw [heq]
    exact ⟨essFiniteType_sup_adjoin_simple _ _ h1, (hG _ _ h1 (isGaussVariable_last x hx h3) h2).1, exists_valuation_eq_monomialValue_of_mem_sup_last x hx h3⟩

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarMonomialValue
