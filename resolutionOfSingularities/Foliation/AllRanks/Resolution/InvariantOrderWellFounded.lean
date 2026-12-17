import Foliation.AllRanks.Resolution.ActionAndReesIdeals

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.InvariantOrder

open Resolution

def padTop (v : List ℚ) : List (WithTop ℚ) := v.map ((↑) : ℚ → WithTop ℚ) ++ [⊤]

lemma invariantLexLt_iff_padTop_lt {v w : List ℚ} : InvariantLexLt v w ↔ padTop v < padTop w := Iff.rfl

lemma eq_of_padTop_eq {v w : List ℚ} (h : padTop v = padTop w) : v = w := by
  have h1 : (padTop v).dropLast = (padTop w).dropLast := by rw [h]
  simp only [padTop, List.dropLast_concat] at h1
  exact List.map_injective_iff.mpr WithTop.coe_injective h1

lemma invariantLexLt_irrefl (v : List ℚ) : ¬ InvariantLexLt v v := lt_irrefl (padTop v)

lemma invariantLexLt_trans {u v w : List ℚ} (h1 : InvariantLexLt u v) (h2 : InvariantLexLt v w) : InvariantLexLt u w :=
  lt_trans (invariantLexLt_iff_padTop_lt.mp h1) (invariantLexLt_iff_padTop_lt.mp h2)

lemma invariantLexLe_iff_padTop_le {v w : List ℚ} : InvariantLexLe v w ↔ padTop v ≤ padTop w := by
  constructor
  · rintro (rfl | h)
    · exact le_rfl
    · exact le_of_lt h
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inr h
    · exact Or.inl (eq_of_padTop_eq h)

lemma invariantLexLe_refl (v : List ℚ) : InvariantLexLe v v := Or.inl rfl

lemma invariantLexLe_trans {u v w : List ℚ} (h1 : InvariantLexLe u v) (h2 : InvariantLexLe v w) : InvariantLexLe u w :=
  invariantLexLe_iff_padTop_le.mpr (le_trans (invariantLexLe_iff_padTop_le.mp h1) (invariantLexLe_iff_padTop_le.mp h2))

lemma invariantLexLe_of_invariantLexLt {v w : List ℚ} (h : InvariantLexLt v w) : InvariantLexLe v w := Or.inr h

lemma not_invariantLexLe_iff_invariantLexLt {v w : List ℚ} : ¬ InvariantLexLe v w ↔ InvariantLexLt w v := by
  rw [invariantLexLe_iff_padTop_le, not_le]; exact Iff.rfl

lemma invariantLexLe_total (v w : List ℚ) : InvariantLexLe v w ∨ InvariantLexLe w v := by
  rcases le_total (padTop v) (padTop w) with h | h
  · exact Or.inl (invariantLexLe_iff_padTop_le.mpr h)
  · exact Or.inr (invariantLexLe_iff_padTop_le.mpr h)

lemma padTop_cons (a : ℚ) (v : List ℚ) : padTop (a :: v) = (a : WithTop ℚ) :: padTop v := rfl

lemma padTop_nil : padTop [] = [⊤] := rfl

lemma invariantLexLt_cons_cons {a b : ℚ} {v w : List ℚ} :
    InvariantLexLt (a :: v) (b :: w) ↔ a < b ∨ (a = b ∧ InvariantLexLt v w) := by
  rw [invariantLexLt_iff_padTop_lt, padTop_cons, padTop_cons, List.cons_lt_cons_iff, WithTop.coe_lt_coe, WithTop.coe_inj]
  exact Iff.rfl

lemma not_invariantLexLt_nil_cons (b : ℚ) (w : List ℚ) : ¬ InvariantLexLt [] (b :: w) := by
  rw [invariantLexLt_iff_padTop_lt, padTop_nil, padTop_cons, List.cons_lt_cons_iff]
  rintro (h | ⟨h, _⟩)
  · exact absurd h (not_lt.mpr le_top)
  · exact WithTop.top_ne_coe h

lemma invariantLexLt_cons_nil (a : ℚ) (v : List ℚ) : InvariantLexLt (a :: v) [] := by
  rw [invariantLexLt_iff_padTop_lt, padTop_nil, padTop_cons, List.cons_lt_cons_iff]
  exact Or.inl (WithTop.coe_lt_top a)

lemma invariantLexLt_append_left_iff {L v w : List ℚ} : InvariantLexLt (L ++ v) (L ++ w) ↔ InvariantLexLt v w := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.cons_append, List.cons_append, invariantLexLt_cons_cons]; simp [ih]

def nextDegreeSet (D : Set ℚ) (a : ℚ) : Set ℚ := {d | ∃ b ∈ D, ∃ m : ℕ, d = b - m * (1 / a) ∧ 0 < d}

def candidateOrders (D : Set ℚ) : Set ℚ := {ρ | ∃ b ∈ D, ∃ m : ℕ, ρ = m / b}

def IsFinitePositive (D : Set ℚ) : Prop := D.Finite ∧ ∀ b ∈ D, 0 < b

lemma isFinitePositive_singleton_one : IsFinitePositive {1} := ⟨Set.finite_singleton 1, by simp⟩

lemma candidateOrders_nonneg {D : Set ℚ} (hD : IsFinitePositive D) : ∀ ρ ∈ candidateOrders D, 0 ≤ ρ := by
  rintro ρ ⟨b, hb, m, rfl⟩
  have := hD.2 b hb
  positivity

lemma isFinitePositive_nextDegreeSet {D : Set ℚ} (hD : IsFinitePositive D) {a : ℚ} (ha : 0 ≤ a) : IsFinitePositive (nextDegreeSet D a) := by
  refine ⟨?_, fun d ⟨_, _, _, _, h⟩ => h⟩
  have hι0 : 0 ≤ 1 / a := by positivity
  rcases hι0.lt_or_eq with hι0 | hι0
  · refine (hD.1.biUnion (fun b _ => (Finset.finite_toSet (Finset.range ⌈b / (1 / a)⌉₊)).image
      (fun m : ℕ => b - m * (1 / a)))).subset ?_
    rintro d ⟨b, hb, m, rfl, hpos⟩
    simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    refine ⟨b, hb, m, ?_, rfl⟩
    rw [Nat.lt_ceil, lt_div_iff₀ hι0]
    linarith
  · refine hD.1.subset ?_
    rintro d ⟨b, hb, m, rfl, _⟩
    rw [← hι0]
    simpa using hb

lemma isWF_biUnion_finset (s : Finset ℚ) (f : ℚ → Set ℚ) (h : ∀ b ∈ s, (f b).IsWF) :
    (⋃ b ∈ s, f b).IsWF := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma isWF_candidateOrders {D : Set ℚ} (hD : IsFinitePositive D) : (candidateOrders D).IsWF := by
  have e : candidateOrders D = ⋃ b ∈ hD.1.toFinset, (fun m : ℕ => (m : ℚ) / b) '' Set.univ := by
    ext ρ
    simp only [candidateOrders, Set.mem_setOf_eq, Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_image,
      Set.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨b, hb, m, rfl⟩; exact ⟨b, hb, m, rfl⟩
    · rintro ⟨b, hb, m, rfl⟩; exact ⟨b, hb, m, rfl⟩
  rw [e]
  refine isWF_biUnion_finset _ _ fun b hb => ?_
  have hb0 : 0 < b := hD.2 b ((Set.Finite.mem_toFinset hD.1).mp hb)
  have hN : (Set.univ : Set ℕ).IsPWO := (Set.isWF_univ_iff.mpr inferInstance).isPWO
  refine (hN.image_of_monotone ?_).isWF
  intro m n hmn
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) hb0.le

def degreeSetOfOrders (v : List ℚ) : Set ℚ := v.foldl nextDegreeSet {1}

lemma degreeSetOfOrders_concat (v : List ℚ) (a : ℚ) : degreeSetOfOrders (v ++ [a]) = nextDegreeSet (degreeSetOfOrders v) a := by
  simp [degreeSetOfOrders, List.foldl_append]

def IsAdmissibleOrders : Set ℚ → List ℚ → Prop
  | _, [] => True
  | D, a :: v => a ∈ candidateOrders D ∧ IsAdmissibleOrders (nextDegreeSet D a) v

lemma isAdmissibleOrders_concat_iff : ∀ (D : Set ℚ) (v : List ℚ) (a : ℚ),
    IsAdmissibleOrders D (v ++ [a]) ↔ IsAdmissibleOrders D v ∧ a ∈ candidateOrders (v.foldl nextDegreeSet D)
  | D, [], a => by simp [IsAdmissibleOrders]
  | D, b :: v, a => by
    simp only [List.cons_append, IsAdmissibleOrders, List.foldl_cons]
    rw [isAdmissibleOrders_concat_iff (nextDegreeSet D b) v a, and_assoc]

def IsBoundedAdmissible (n : ℕ) (D : Set ℚ) (v : List ℚ) : Prop := v.length ≤ n ∧ IsAdmissibleOrders D v

def BoundedInvLt (n : ℕ) (D : Set ℚ) (v w : List ℚ) : Prop := InvariantLexLt v w ∧ IsBoundedAdmissible n D v ∧ IsBoundedAdmissible n D w

theorem wellFounded_boundedInvLt : ∀ (n : ℕ) (D : Set ℚ), IsFinitePositive D → WellFounded (BoundedInvLt n D)
  | 0, D, _ => by
    refine ⟨fun w => Acc.intro w ?_⟩
    rintro y ⟨h, ⟨hy, _⟩, ⟨hw, _⟩⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hy),
      List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)] at h
    exact absurd h (invariantLexLt_irrefl [])
  | n + 1, D, hD => by
    have outer : ∀ a ∈ candidateOrders D, ∀ v, IsBoundedAdmissible n (nextDegreeSet D a) v → Acc (BoundedInvLt (n + 1) D) (a :: v) := by
      intro a ha
      refine Set.WellFoundedOn.induction (isWF_candidateOrders hD) ha
        (P := fun a => ∀ v, IsBoundedAdmissible n (nextDegreeSet D a) v → Acc (BoundedInvLt (n + 1) D) (a :: v)) ?_
      intro a ha IH v hv
      have hwf := wellFounded_boundedInvLt n (nextDegreeSet D a) (isFinitePositive_nextDegreeSet hD (candidateOrders_nonneg hD a ha))
      refine hwf.induction (C := fun v => IsBoundedAdmissible n (nextDegreeSet D a) v → Acc (BoundedInvLt (n + 1) D) (a :: v)) v ?_ hv
      intro v IHv hv
      refine Acc.intro _ ?_
      rintro y ⟨hlt, ⟨hyl, hyv⟩, _⟩
      cases y with
      | nil => exact absurd hlt (not_invariantLexLt_nil_cons a v)
      | cons b w =>
        have hb : b ∈ candidateOrders D := hyv.1
        have hw : IsBoundedAdmissible n (nextDegreeSet D b) w := ⟨Nat.le_of_succ_le_succ hyl, hyv.2⟩
        rcases invariantLexLt_cons_cons.mp hlt with hba | ⟨hba, hwv⟩
        · exact IH b hb hba w hw
        · subst hba
          exact IHv w ⟨hwv, hw, hv⟩ hw
    have hnil : Acc (BoundedInvLt (n + 1) D) [] := by
      refine Acc.intro _ ?_
      rintro y ⟨hlt, ⟨hyl, hyv⟩, _⟩
      cases y with
      | nil => exact absurd hlt (invariantLexLt_irrefl [])
      | cons b w => exact outer b hyv.1 w ⟨Nat.le_of_succ_le_succ hyl, hyv.2⟩
    refine ⟨fun w => ?_⟩
    cases w with
    | nil => exact hnil
    | cons a v =>
      by_cases hs : IsBoundedAdmissible (n + 1) D (a :: v)
      · exact outer a hs.2.1 v ⟨Nat.le_of_succ_le_succ hs.1, hs.2.2⟩
      · exact Acc.intro _ (fun y hy => absurd hy.2.2 hs)

section datum

variable {M : Type*} [CommRing M] (Δ : DerivationDatum M)

lemma recipWithTop_eq_one_div_fin (a : WithTop ℚ) : recipWithTop a = 1 / untopOrZero a := by
  induction a using WithTop.recTopCoe with
  | top => exact (div_zero (1 : ℚ)).symm
  | coe a => rfl

lemma nextInvariant_eq_least_or_top (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (q : Ideal M) :
    (∃ ρ, IsLeast (Δ.orderRatios G S q) ρ ∧ Δ.nextInvariant G S q = ρ) ∨
      ((¬ ∃ ρ, IsLeast (Δ.orderRatios G S q) ρ) ∧ Δ.nextInvariant G S q = ⊤) := by
  unfold DerivationDatum.nextInvariant
  split_ifs with h
  · exact Or.inl ⟨_, Classical.choose_spec h, rfl⟩
  · exact Or.inr ⟨h, rfl⟩

lemma positiveDegreeGens_s (q : Ideal M) : ∀ xs : List M, PositiveDegreeGens (Δ.stageGens q xs)
  | [] => by rintro p ⟨_, h⟩; rw [h]; norm_num
  | x :: xs => by rintro p ⟨g, b, m, _, _, _, h⟩; exact h

lemma invariantList_cons (q : Ideal M) (x : M) (xs : List M) :
    Δ.invariantList q (x :: xs) = Δ.invariantList q xs ++ [untopOrZero (Δ.nextStageInvariant q xs)] := rfl

lemma invariantList_length (q : Ideal M) : ∀ xs : List M, (Δ.invariantList q xs).length = xs.length
  | [] => rfl
  | x :: xs => by rw [invariantList_cons, List.length_append, invariantList_length q xs]; simp

lemma fin_nextStageInvariant_nonneg (q : Ideal M) (xs : List M) : 0 ≤ untopOrZero (Δ.nextStageInvariant q xs) := by
  show 0 ≤ untopOrZero (Δ.nextInvariant (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q)
  rcases nextInvariant_eq_least_or_top Δ (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q with ⟨ρ, hρ, he⟩ | ⟨_, he⟩
  · rw [he]
    obtain ⟨g, b, m, hgb, _, hρm⟩ := hρ.1
    have := positiveDegreeGens_s Δ q xs _ hgb
    show 0 ≤ ρ
    rw [hρm]
    positivity
  · rw [he]; exact le_rfl

lemma degree_mem_degreeSetOfOrders (q : Ideal M) : ∀ xs : List M, ∀ p ∈ Δ.stageGens q xs, p.2 ∈ degreeSetOfOrders (Δ.invariantList q xs)
  | [] => by rintro p ⟨_, h⟩; exact h
  | x :: xs => by
    rintro p ⟨g, b, m, hgb, _, hp2, hpos⟩
    rw [invariantList_cons, degreeSetOfOrders_concat]
    refine ⟨b, degree_mem_degreeSetOfOrders q xs _ hgb, m, ?_, hpos⟩
    show p.2 = b - m * (1 / untopOrZero (Δ.nextInvariant (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q))
    rw [hp2, recipWithTop_eq_one_div_fin]

lemma isFinitePositive_degreeSetOfOrders (q : Ideal M) : ∀ xs : List M, IsFinitePositive (degreeSetOfOrders (Δ.invariantList q xs))
  | [] => isFinitePositive_singleton_one
  | x :: xs => by
    rw [invariantList_cons, degreeSetOfOrders_concat]
    exact isFinitePositive_nextDegreeSet (isFinitePositive_degreeSetOfOrders q xs) (fin_nextStageInvariant_nonneg Δ q xs)

lemma orderRatios_subset_candidateOrders (q : Ideal M) (xs : List M) :
    Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q ⊆ candidateOrders (degreeSetOfOrders (Δ.invariantList q xs)) := by
  rintro ρ ⟨g, b, m, hgb, _, rfl⟩
  exact ⟨b, degree_mem_degreeSetOfOrders Δ q xs _ hgb, m, rfl⟩

lemma exists_isLeast_orderRatios (q : Ideal M) (xs : List M)
    (hne : (Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q).Nonempty) :
    ∃ ρ, IsLeast (Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q) ρ := by
  have hwf := (isWF_candidateOrders (isFinitePositive_degreeSetOfOrders Δ q xs)).mono (orderRatios_subset_candidateOrders Δ q xs)
  exact ⟨hwf.min hne, hwf.min_mem hne, fun y hy => not_lt.mp (hwf.not_lt_min hne hy)⟩

lemma nextStageInvariant_le_of_mem_orderRatios (q : Ideal M) (xs : List M) {ρ : ℚ}
    (hρ : ρ ∈ Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q) : Δ.nextStageInvariant q xs ≤ ρ := by
  show Δ.nextInvariant (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q ≤ ρ
  rcases nextInvariant_eq_least_or_top Δ (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q with ⟨ρ', hρ', he⟩ | ⟨hn, _⟩
  · rw [he]; exact WithTop.coe_le_coe.mpr (hρ'.2 hρ)
  · exact absurd (exists_isLeast_orderRatios Δ q xs ⟨ρ, hρ⟩) hn

lemma exists_isLeast_orderRatios_of_nextStageInvariant_ne_top {q : Ideal M} {xs : List M} (h : Δ.nextStageInvariant q xs ≠ ⊤) :
    ∃ ρ, IsLeast (Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q) ρ ∧ Δ.nextStageInvariant q xs = ρ := by
  rcases nextInvariant_eq_least_or_top Δ (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q with h1 | ⟨_, he⟩
  · exact h1
  · exact absurd he h

lemma isAdmissibleOrders_invariantList (q : Ideal M) : ∀ xs : List M, Δ.IsContactSystem q xs → IsAdmissibleOrders {1} (Δ.invariantList q xs)
  | [] => fun _ => trivial
  | x :: xs => fun h => by
    rw [invariantList_cons, isAdmissibleOrders_concat_iff]
    refine ⟨isAdmissibleOrders_invariantList q xs h.1, ?_⟩
    obtain ⟨ρ, hρ, he⟩ := exists_isLeast_orderRatios_of_nextStageInvariant_ne_top Δ h.2.1
    rw [he]
    exact orderRatios_subset_candidateOrders Δ q xs hρ.1

end datum

theorem invariantValuesWellOrdered_of_contactsLeRankAndRunExists (hRD1 : AnyUniverse.ContactsLeRankAndRunExists.{u}) : AnyUniverse.InvariantValuesWellOrdered.{u} := by
  intro r
  refine ⟨{v | IsBoundedAdmissible r {1} v}, ?_, ?_⟩
  · rw [Set.wellFoundedOn_iff]
    exact wellFounded_boundedInvLt r {1} isFinitePositive_singleton_one
  · intro M _ Δ q hr hD hq hR
    unfold DerivationDatum.invariantAt
    split_ifs with h
    · have hrun := Classical.choose_spec h
      refine ⟨?_, isAdmissibleOrders_invariantList Δ q _ hrun.1⟩
      rw [invariantList_length, ← hr]
      exact ((hRD1 Δ q hD hq hR).1 _ hrun.1).1
    · exact ⟨Nat.zero_le _, trivial⟩

end Foliation.AllRanks.Resolution.InvariantOrder

end
