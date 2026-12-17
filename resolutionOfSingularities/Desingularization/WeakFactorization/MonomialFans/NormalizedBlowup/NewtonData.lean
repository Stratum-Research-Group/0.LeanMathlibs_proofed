import Desingularization.WeakFactorization.RegularSchemesAndFans
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.WeakFactorization

variable {m : ℕ}

def intPairing (c v : Fin m → ℤ) : ℤ := ∑ l, c l * v l

def pairing (c : Fin m → ℤ) (w : Fin m → ℚ) : ℚ := ∑ l, (c l : ℚ) * w l

noncomputable def supportFunction (Γ : Finset (Fin m → ℤ)) (w : Fin m → ℚ) : ℚ :=
  if h : Γ.Nonempty then Γ.inf' h (fun g => pairing g w) else 0

def unitVectors (S : Finset (Fin m)) : Finset (Fin m → ℤ) := S.image (fun i => Pi.single i 1)

def SupportedIn (S : Finset (Fin m)) (c : Fin m → ℤ) : Prop := ∀ i, i ∉ S → c i = 0

def vertexMonoid (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) : Set (Fin m → ℤ) :=
  {c | ∃ n : ℕ, 0 < n ∧ n • c ∈ AddSubmonoid.closure ((unitVectors S : Set (Fin m → ℤ)) ∪ (fun γ => γ - g) '' (Γ : Set (Fin m → ℤ)))}

def IsPointedAt (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) : Prop :=
  ∀ c, c ∈ vertexMonoid S Γ g → -c ∈ vertexMonoid S Γ g → c = 0

structure IsUnimodularVertex (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) (r u : Fin m → Fin m → ℤ) : Prop where
  ray_supportedIn : ∀ i ∈ S, SupportedIn S (r i)
  dualRay_supportedIn : ∀ i ∈ S, SupportedIn S (u i)
  dual_pairing : ∀ i ∈ S, ∀ j ∈ S, intPairing (u i) (r j) = if i = j then 1 else 0
  expand : ∀ y, SupportedIn S y → y = ∑ i ∈ S, intPairing y (r i) • u i
  mem_vertexMonoid_iff : ∀ c, SupportedIn S c → (c ∈ vertexMonoid S Γ g ↔ ∀ i ∈ S, 0 ≤ intPairing c (r i))

structure NewtonData (m : ℕ) where
  strata : Finset (Finset (Fin m))
  down : ∀ S ∈ strata, ∀ T, T ⊆ S → T ∈ strata
  exponents : Finset (Fin m) → Finset (Fin m → ℤ)
  exponents_nonempty : ∀ S ∈ strata, (exponents S).Nonempty
  exponents_supportedIn_nonneg : ∀ S ∈ strata, ∀ g ∈ exponents S, SupportedIn S g ∧ ∀ i, 0 ≤ g i
  supportFunction_compat : ∀ S ∈ strata, ∀ T, T ⊆ S → ∀ w : Fin m → ℚ, (∀ i, 0 ≤ w i) → (∀ i, i ∉ T → w i = 0) →
    supportFunction (exponents S) w = supportFunction (exponents T) w
  ray : Finset (Fin m) → (Fin m → ℤ) → Fin m → Fin m → ℤ
  dualRay : Finset (Fin m) → (Fin m → ℤ) → Fin m → Fin m → ℤ
  isUnimodularVertex : ∀ S ∈ strata, ∀ g ∈ exponents S, IsPointedAt S (exponents S) g → IsUnimodularVertex S (exponents S) g (ray S g) (dualRay S g)

def NewtonData.vertexRays (F : NewtonData m) (S : Finset (Fin m)) (g : Fin m → ℤ) : Finset (Fin m → ℤ) := S.image (F.ray S g)

theorem single_one_injective {i j : Fin m} (h : (Pi.single i 1 : Fin m → ℤ) = Pi.single j 1) : i = j := by
  by_contra hne
  have h' := congrFun h i
  simp [Pi.single_apply, hne] at h'

theorem sum_unitVectors {M : Type*} [AddCommMonoid M] (S : Finset (Fin m)) (f : (Fin m → ℤ) → M) :
    ∑ v ∈ unitVectors S, f v = ∑ i ∈ S, f (Pi.single i 1) := by
  unfold unitVectors
  rw [Finset.sum_image]
  intro i _ j _ hij
  exact single_one_injective hij

theorem mem_cone_unitVectors (S : Finset (Fin m)) (x : Fin m → ℚ) :
    x ∈ rationalCone (unitVectors S) ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, i ∉ S → x i = 0 := by
  unfold rationalCone
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [sum_unitVectors]
    refine ⟨fun l => ?_, fun l hl => ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Int.cast_ite, Int.cast_one,
        Int.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs
      · exact hc _
      · exact le_rfl
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Int.cast_ite, Int.cast_one,
        Int.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_neg hl]
  · rintro ⟨hx0, hxS⟩
    refine ⟨fun v => max 0 (pairing v x), fun v => le_max_left _ _, ?_⟩
    rw [sum_unitVectors]
    funext l
    have hp : ∀ i, pairing (Pi.single i 1) x = x i := by
      intro i
      simp [pairing, Pi.single_apply]
    simp only [hp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Int.cast_ite, Int.cast_one,
      Int.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases hl : l ∈ S
    · rw [if_pos hl, max_eq_right (hx0 l)]
    · rw [if_neg hl, hxS l hl]

theorem single_mem_vertexMonoid (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) {i : Fin m} (hi : i ∈ S) :
    (Pi.single i 1 : Fin m → ℤ) ∈ vertexMonoid S Γ g := by
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [one_smul]
  apply AddSubmonoid.subset_closure
  left
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

theorem sub_mem_vertexMonoid (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) {γ : Fin m → ℤ} (hγ : γ ∈ Γ) :
    γ - g ∈ vertexMonoid S Γ g := by
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [one_smul]
  apply AddSubmonoid.subset_closure
  right
  exact ⟨γ, Finset.mem_coe.mpr hγ, rfl⟩

theorem vertexMonoid_subset_of (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) (P : AddSubmonoid (Fin m → ℤ))
    (hsat : ∀ c : Fin m → ℤ, ∀ n : ℕ, 0 < n → n • c ∈ P → c ∈ P)
    (he : ∀ i ∈ S, (Pi.single i 1 : Fin m → ℤ) ∈ P) (hΓ : ∀ γ ∈ Γ, γ - g ∈ P) :
    ∀ c ∈ vertexMonoid S Γ g, c ∈ P := by
  rintro c ⟨n, hn, hc⟩
  apply hsat c n hn
  refine (AddSubmonoid.closure_le.mpr ?_) hc
  rintro x (hx | ⟨γ, hγ, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact he i hi
  · exact hΓ γ (Finset.mem_coe.mp hγ)

def LexPositive (c : Fin m → ℤ) : Prop := ∃ i, 0 < c i ∧ ∀ j, j < i → c j = 0

theorem lexPositive_add {a b : Fin m → ℤ} (ha : a = 0 ∨ LexPositive a) (hb : b = 0 ∨ LexPositive b) :
    a + b = 0 ∨ LexPositive (a + b) := by
  rcases ha with rfl | ⟨i, hi, hi'⟩
  · simpa using hb
  rcases hb with rfl | ⟨j, hj, hj'⟩
  · rw [add_zero]
    exact Or.inr ⟨i, hi, hi'⟩
  right
  rcases lt_trichotomy i j with h | rfl | h
  · refine ⟨i, ?_, fun l hl => ?_⟩
    · rw [Pi.add_apply, hj' i h]; omega
    · rw [Pi.add_apply, hi' l hl, hj' l (hl.trans h)]; rfl
  · refine ⟨i, ?_, fun l hl => ?_⟩
    · rw [Pi.add_apply]; omega
    · rw [Pi.add_apply, hi' l hl, hj' l hl]; rfl
  · refine ⟨j, ?_, fun l hl => ?_⟩
    · rw [Pi.add_apply, hi' j h]; omega
    · rw [Pi.add_apply, hi' l (hl.trans h), hj' l hl]; rfl

theorem lexPositive_antisymm {c : Fin m → ℤ} (h1 : c = 0 ∨ LexPositive c) (h2 : -c = 0 ∨ LexPositive (-c)) : c = 0 := by
  rcases h1 with h | ⟨i, hi, hi'⟩
  · exact h
  rcases h2 with h | ⟨k, hk, hk'⟩
  · exact neg_eq_zero.mp h
  exfalso
  simp only [Pi.neg_apply] at hk hk'
  rcases lt_trichotomy i k with h | rfl | h
  · have := hk' i h; omega
  · omega
  · have := hi' k h; omega

theorem lexPositive_total {a b : Fin m → ℤ} (h : a ≠ b) : LexPositive (a - b) ∨ LexPositive (b - a) := by
  classical
  set s := Finset.univ.filter (fun i => a i ≠ b i) with hs
  have hne : s.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    exact h (funext fun i => by simpa using hc (Finset.mem_univ i))
  have hi : a (s.min' hne) ≠ b (s.min' hne) := by
    have := s.min'_mem hne
    exact (Finset.mem_filter.mp this).2
  have hlt : ∀ j, j < s.min' hne → a j = b j := by
    intro j hj
    by_contra hc
    exact absurd (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)) (not_le.mpr hj)
  rcases lt_or_gt_of_ne hi with h' | h'
  · right
    refine ⟨s.min' hne, ?_, fun j hj => ?_⟩
    · rw [Pi.sub_apply]; omega
    · rw [Pi.sub_apply, hlt j hj, sub_self]
  · left
    refine ⟨s.min' hne, ?_, fun j hj => ?_⟩
    · rw [Pi.sub_apply]; omega
    · rw [Pi.sub_apply, hlt j hj, sub_self]

theorem lexPositive_trans {a b c : Fin m → ℤ} (h1 : LexPositive (b - a)) (h2 : LexPositive (c - b)) : LexPositive (c - a) := by
  have key := lexPositive_add (Or.inr h2) (Or.inr h1)
  rw [sub_add_sub_cancel] at key
  rcases key with h0 | h0
  · exfalso
    have hca : c = a := sub_eq_zero.mp h0
    rw [hca] at h2
    have hba : b - a = 0 := lexPositive_antisymm (Or.inr h1) (Or.inr (by rw [neg_sub]; exact h2))
    obtain ⟨i, hi, -⟩ := h1
    rw [hba] at hi
    exact lt_irrefl _ hi
  · exact h0

theorem exists_lex_least (s : Finset (Fin m → ℤ)) (hs : s.Nonempty) :
    ∃ g ∈ s, ∀ x ∈ s, x = g ∨ LexPositive (x - g) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨a, Finset.mem_insert_self a ∅, fun x hx => Or.inl ?_⟩
      simpa using hx
    obtain ⟨g, hg, hmin⟩ := ih hne
    have hag : a ≠ g := fun h => ha (h ▸ hg)
    rcases lexPositive_total hag with h | h
    · refine ⟨g, Finset.mem_insert_of_mem hg, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inr h
      · exact hmin x hx
    · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inl rfl
      · rcases hmin x hx with rfl | hx'
        · exact Or.inr h
        · exact Or.inr (lexPositive_trans h hx')

theorem exists_minimal_of_total (Γ : Finset (Fin m → ℤ)) (hne : Γ.Nonempty) (P : AddSubmonoid (Fin m → ℤ))
    (htot : ∀ c : Fin m → ℤ, c ∈ P ∨ -c ∈ P) : ∃ g ∈ Γ, ∀ γ ∈ Γ, γ - g ∈ P := by
  classical
  induction Γ using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, Finset.mem_insert_self a ∅, fun γ hγ => ?_⟩
      simp at hγ
      rw [hγ, sub_self]
      exact P.zero_mem
    obtain ⟨g, hg, hmin⟩ := ih hs
    rcases htot (a - g) with h | h
    · refine ⟨g, Finset.mem_insert_of_mem hg, fun γ hγ => ?_⟩
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · exact h
      · exact hmin γ hγ
    · rw [neg_sub] at h
      refine ⟨a, Finset.mem_insert_self a s, fun γ hγ => ?_⟩
      rcases Finset.mem_insert.mp hγ with rfl | hγ
      · rw [sub_self]; exact P.zero_mem
      · have := P.add_mem (hmin γ hγ) h
        rwa [sub_add_sub_cancel] at this

theorem exists_pointed_vertex (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (hne : Γ.Nonempty) (P : AddSubmonoid (Fin m → ℤ))
    (htot : ∀ c : Fin m → ℤ, c ∈ P ∨ -c ∈ P) (hsat : ∀ c : Fin m → ℤ, ∀ n : ℕ, 0 < n → n • c ∈ P → c ∈ P)
    (he : ∀ i ∈ S, (Pi.single i 1 : Fin m → ℤ) ∈ P) :
    ∃ g ∈ Γ, (∀ γ ∈ Γ, γ - g ∈ P) ∧ IsPointedAt S Γ g := by
  obtain ⟨Q, hQ⟩ : ∃ Q : AddSubmonoid (Fin m → ℤ),
      ∀ c, c ∈ Q ↔ (c ∈ P ∧ (-c ∈ P → c = 0 ∨ LexPositive c)) :=
    ⟨{ carrier := {c | c ∈ P ∧ (-c ∈ P → c = 0 ∨ LexPositive c)}
       zero_mem' := ⟨P.zero_mem, fun _ => Or.inl rfl⟩
       add_mem' := by
         rintro a b ⟨haP, ha⟩ ⟨hbP, hb⟩
         refine ⟨P.add_mem haP hbP, fun hneg => lexPositive_add (ha ?_) (hb ?_)⟩
         · have e : -a = b + -(a + b) := by abel
           rw [e]; exact P.add_mem hbP hneg
         · have e : -b = a + -(a + b) := by abel
           rw [e]; exact P.add_mem haP hneg },
     fun c => Iff.rfl⟩
  have hlex_smul : ∀ (c : Fin m → ℤ) (n : ℕ), 0 < n → (n • c = 0 ∨ LexPositive (n • c)) → c = 0 ∨ LexPositive c := by
    intro c n hn h
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hcomp : ∀ l, (n • c) l = (n : ℤ) * c l := fun l => by
      rw [Pi.smul_apply, nsmul_eq_mul]
    rcases h with h | ⟨i, hi, hi'⟩
    · left
      funext l
      have := congrFun h l
      rw [hcomp, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hn'.ne'
    · right
      refine ⟨i, ?_, fun j hj => ?_⟩
      · rw [hcomp] at hi
        exact pos_of_mul_pos_right hi hn'.le
      · have := hi' j hj
        rw [hcomp] at this
        exact (mul_eq_zero.mp this).resolve_left hn'.ne'
  have htotQ : ∀ c : Fin m → ℤ, c ∈ Q ∨ -c ∈ Q := by
    intro c
    simp only [hQ, neg_neg]
    by_cases hc : c ∈ P
    · by_cases hnc : -c ∈ P
      · by_cases h0 : c = 0
        · exact Or.inl ⟨hc, fun _ => Or.inl h0⟩
        · rcases lexPositive_total h0 with h | h
          · rw [sub_zero] at h
            exact Or.inl ⟨hc, fun _ => Or.inr h⟩
          · rw [zero_sub] at h
            exact Or.inr ⟨hnc, fun _ => Or.inr h⟩
      · exact Or.inl ⟨hc, fun h => absurd h hnc⟩
    · rcases htot c with h | h
      · exact absurd h hc
      · exact Or.inr ⟨h, fun h' => absurd h' hc⟩
  have hsatQ : ∀ c : Fin m → ℤ, ∀ n : ℕ, 0 < n → n • c ∈ Q → c ∈ Q := by
    intro c n hn hc
    rw [hQ] at hc ⊢
    refine ⟨hsat c n hn hc.1, fun hneg => hlex_smul c n hn (hc.2 ?_)⟩
    rw [← smul_neg]
    exact P.nsmul_mem hneg n
  have heQ : ∀ i ∈ S, (Pi.single i 1 : Fin m → ℤ) ∈ Q := by
    intro i hi
    rw [hQ]
    refine ⟨he i hi, fun _ => Or.inr ⟨i, by simp, fun j hj => ?_⟩⟩
    rw [Pi.single_apply, if_neg hj.ne]
  obtain ⟨g, hg, hmin⟩ := exists_minimal_of_total Γ hne Q htotQ
  refine ⟨g, hg, fun γ hγ => ((hQ _).mp (hmin γ hγ)).1, ?_⟩
  intro c hc hnc
  have h1 := (hQ c).mp (vertexMonoid_subset_of S Γ g Q hsatQ heQ hmin c hc)
  have h2 := (hQ (-c)).mp (vertexMonoid_subset_of S Γ g Q hsatQ heQ hmin (-c) hnc)
  exact lexPositive_antisymm (h1.2 h2.1) (h2.2 (by rw [neg_neg]; exact h1.1))

private theorem intPairing_sum {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℤ) (v : Fin m → ℤ) :
    intPairing (∑ i ∈ s, f i) v = ∑ i ∈ s, intPairing (f i) v := by
  unfold intPairing
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem exists_face_cutting_functional (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) (r u : Fin m → Fin m → ℤ)
    (hF : IsUnimodularVertex S Γ g r u) (τ : Finset (Fin m → ℤ)) (hτ : τ ⊆ S.image r) :
    ∃ c, SupportedIn S c ∧ c ∈ vertexMonoid S Γ g ∧ (∀ v ∈ τ, intPairing c v = 0) ∧ ∀ i ∈ S, r i ∉ τ → 1 ≤ intPairing c (r i) := by
  classical
  set T := S.filter (fun i => r i ∉ τ) with hT
  refine ⟨∑ i ∈ T, u i, ?_⟩
  have hsupp : SupportedIn S (∑ i ∈ T, u i) := by
    intro l hl
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => hF.dualRay_supportedIn i (Finset.mem_filter.mp hi).1 l hl
  have hpair : ∀ j ∈ S, intPairing (∑ i ∈ T, u i) (r j) = if r j ∉ τ then 1 else 0 := by
    intro j hj
    rw [intPairing_sum, Finset.sum_congr rfl fun i hi => hF.dual_pairing i (Finset.mem_filter.mp hi).1 j hj,
      Finset.sum_ite_eq']
    simp only [hT, Finset.mem_filter, hj, true_and]
  refine ⟨hsupp, (hF.mem_vertexMonoid_iff _ hsupp).mpr fun j hj => ?_, fun v hv => ?_, fun i hi hri => ?_⟩
  · rw [hpair j hj]
    split_ifs <;> norm_num
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hτ hv)
    rw [hpair j hj, if_neg (not_not.mpr hv)]
  · rw [hpair i hi, if_pos hri]

theorem ray_supportedIn_and_nonneg (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) (r u : Fin m → Fin m → ℤ)
    (hF : IsUnimodularVertex S Γ g r u) : ∀ i ∈ S, SupportedIn S (r i) ∧ ∀ l, 0 ≤ r i l := by
  intro i hi
  refine ⟨hF.ray_supportedIn i hi, fun l => ?_⟩
  by_cases hl : l ∈ S
  · have hs : SupportedIn S (Pi.single l 1 : Fin m → ℤ) := by
      intro k hk
      rw [Pi.single_apply, if_neg (fun h : k = l => hk (h ▸ hl))]
    have h := (hF.mem_vertexMonoid_iff _ hs).mp (single_mem_vertexMonoid S Γ g hl) i hi
    simpa [intPairing, Pi.single_apply] using h
  · rw [hF.ray_supportedIn i hi l hl]

end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
