import Foliation.AllRanks.Resolution.ActionAndReesIdeals

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ContactStages

open Resolution

variable {M : Type*} [CommRing M]

@[simp] lemma recipWithTop_top : recipWithTop ⊤ = 0 := rfl

@[simp] lemma recipWithTop_coe (x : ℚ) : recipWithTop (x : WithTop ℚ) = 1 / x := rfl

lemma recipWithTop_nonneg {a : WithTop ℚ} (ha : 0 ≤ a) : 0 ≤ recipWithTop a := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe x =>
    have : (0 : ℚ) ≤ x := by exact_mod_cast ha
    simp only [recipWithTop_coe]; positivity

lemma recipWithTop_anti {a b : WithTop ℚ} (ha : 0 < a) (hab : a ≤ b) : recipWithTop b ≤ recipWithTop a := by
  induction b using WithTop.recTopCoe with
  | top => simpa using recipWithTop_nonneg ha.le
  | coe y =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd hab (by simp)
    | coe x =>
      have hx : (0 : ℚ) < x := by exact_mod_cast ha
      have hxy : x ≤ y := by exact_mod_cast hab
      simp only [recipWithTop_coe]
      exact one_div_le_one_div_of_le hx hxy

lemma sub_mul_recipWithTop_pos_iff {a : WithTop ℚ} (ha : 0 < a) {b : ℚ} (hb : 0 < b) (m : ℕ) :
    0 < b - m * recipWithTop a ↔ (((m : ℚ) / b : ℚ) : WithTop ℚ) < a := by
  induction a using WithTop.recTopCoe with
  | top => simp [hb]
  | coe x =>
    have hx : (0 : ℚ) < x := by exact_mod_cast ha
    rw [WithTop.coe_lt_coe, recipWithTop_coe, sub_pos, mul_one_div, div_lt_iff₀ hx, div_lt_iff₀ hb,
      mul_comm]

section
variable (Δ : DerivationDatum M)

lemma nextInvariant_eq_of_isLeast {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)} {q : Ideal M} {ρ : ℚ}
    (h : IsLeast (Δ.orderRatios G S q) ρ) : Δ.nextInvariant G S q = ρ := by
  unfold DerivationDatum.nextInvariant
  rw [dif_pos ⟨ρ, h⟩]
  congr 1
  exact IsLeast.unique (Classical.choose_spec (⟨ρ, h⟩ : ∃ ρ, IsLeast (Δ.orderRatios G S q) ρ)) h

lemma nextInvariant_eq_top_of_orderRatios_eq_empty {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)} {q : Ideal M}
    (h : Δ.orderRatios G S q = ∅) : Δ.nextInvariant G S q = ⊤ := by
  unfold DerivationDatum.nextInvariant
  rw [dif_neg]
  rintro ⟨ρ, hρ⟩
  rw [h] at hρ
  exact hρ.1

lemma nonneg_of_mem_orderRatios {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)} {q : Ideal M} (hS : PositiveDegreeGens S)
    {ρ : ℚ} (hρ : ρ ∈ Δ.orderRatios G S q) : 0 ≤ ρ := by
  obtain ⟨g, b, m, hgb, -, rfl⟩ := hρ
  have := hS _ hgb
  positivity

lemma nextInvariant_nonneg {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)} {q : Ideal M} (hS : PositiveDegreeGens S) :
    0 ≤ Δ.nextInvariant G S q := by
  unfold DerivationDatum.nextInvariant
  split_ifs with h
  · exact_mod_cast nonneg_of_mem_orderRatios Δ hS (Classical.choose_spec h).1
  · exact le_top

lemma positiveDegreeGens_coeffGens (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (ι : ℚ) : PositiveDegreeGens (Δ.coeffGens G S ι) := by
  rintro p ⟨g, b, m, -, -, -, hp⟩
  exact hp

lemma finite_degrees_coeffGens (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) {ι : ℚ} (hι : 0 ≤ ι)
    (hD : (Prod.snd '' S).Finite) : (Prod.snd '' Δ.coeffGens G S ι).Finite := by
  rcases hι.eq_or_lt with h0 | hpos
  · refine hD.subset ?_
    rintro _ ⟨p, ⟨g, b, m, hgb, -, hp2, -⟩, rfl⟩
    exact ⟨(g, b), hgb, by simp [hp2, ← h0]⟩
  · obtain ⟨B, hB⟩ := hD.bddAbove
    let K : ℕ := ⌈B / ι⌉₊ + 1
    refine ((hD.prod (Set.finite_Iio K)).image (fun bm : ℚ × ℕ => bm.1 - bm.2 * ι)).subset ?_
    rintro _ ⟨p, ⟨g, b, m, hgb, -, hp2, hpos'⟩, rfl⟩
    refine ⟨(b, m), ⟨⟨(g, b), hgb, rfl⟩, ?_⟩, hp2.symm⟩
    have hbB : b ≤ B := hB ⟨(g, b), hgb, rfl⟩
    have hm : (m : ℚ) < B / ι + 1 := by
      rw [hp2] at hpos'
      have : (m : ℚ) * ι < B := by linarith
      have : (m : ℚ) < B / ι := by rw [lt_div_iff₀ hpos]; exact this
      linarith
    show m < K
    have h1 : B / ι ≤ (⌈B / ι⌉₊ : ℚ) := Nat.le_ceil _
    have : (m : ℚ) < ((⌈B / ι⌉₊ + 1 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

theorem positiveDegreeGens_and_finite_degrees_S (q : Ideal M) : ∀ xs : List M, PositiveDegreeGens (Δ.stageGens q xs) ∧ (Prod.snd '' Δ.stageGens q xs).Finite
  | [] => by
    refine ⟨?_, (Set.finite_singleton (1 : ℚ)).subset ?_⟩
    · rintro p ⟨-, hp⟩; rw [hp]; exact one_pos
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩; exact hp
  | _ :: xs => by
    obtain ⟨hpos, hfin⟩ := positiveDegreeGens_and_finite_degrees_S q xs
    refine ⟨positiveDegreeGens_coeffGens Δ _ _ _, finite_degrees_coeffGens Δ _ _ ?_ hfin⟩
    exact recipWithTop_nonneg (nextInvariant_nonneg Δ hpos)

lemma orderRatios_eq_empty_or_exists_isLeast (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (q : Ideal M) (hS : PositiveDegreeGens S)
    (hD : (Prod.snd '' S).Finite) :
    Δ.orderRatios G S q = ∅ ∨ ∃ ρ, IsLeast (Δ.orderRatios G S q) ρ := by
  rcases Set.eq_empty_or_nonempty (Δ.orderRatios G S q) with h | ⟨ρ0, hρ0⟩
  · exact Or.inl h
  right
  have h0 : 0 ≤ ρ0 := nonneg_of_mem_orderRatios Δ hS hρ0
  obtain ⟨B, hB⟩ := hD.bddAbove
  let K : ℕ := ⌈ρ0 * B⌉₊
  have hT : (Δ.orderRatios G S q ∩ Set.Iic ρ0).Finite := by
    refine ((hD.prod (Set.finite_Iic K)).image (fun bm : ℚ × ℕ => (bm.2 : ℚ) / bm.1)).subset ?_
    rintro _ ⟨⟨g, b, m, hgb, -, rfl⟩, hle⟩
    refine ⟨(b, m), ⟨⟨(g, b), hgb, rfl⟩, ?_⟩, rfl⟩
    have hb : 0 < b := hS _ hgb
    have hbB : b ≤ B := hB ⟨(g, b), hgb, rfl⟩
    have h1 : (m : ℚ) ≤ ρ0 * b := by
      have := (div_le_iff₀ hb).mp (Set.mem_Iic.mp hle); linarith
    have h2 : ρ0 * b ≤ ρ0 * B := mul_le_mul_of_nonneg_left hbB h0
    have h3 : ρ0 * B ≤ (⌈ρ0 * B⌉₊ : ℚ) := Nat.le_ceil _
    show m ≤ K
    exact_mod_cast (show (m : ℚ) ≤ (K : ℚ) by linarith)
  obtain ⟨ρ, ⟨hρ, hρle⟩, hmin⟩ := Set.exists_min_image _ id hT ⟨ρ0, hρ0, Set.mem_Iic.mpr le_rfl⟩
  refine ⟨ρ, hρ, fun σ hσ => ?_⟩
  by_cases hσ0 : σ ≤ ρ0
  · exact hmin σ ⟨hσ, hσ0⟩
  · exact le_trans hρle (le_of_lt (lt_of_not_ge hσ0))

theorem orderRatios_eq_empty_or_exists_isLeast_at_stage (q : Ideal M) (xs : List M) :
    Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q = ∅ ∨ ∃ ρ, IsLeast (Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q) ρ :=
  orderRatios_eq_empty_or_exists_isLeast Δ _ _ q (positiveDegreeGens_and_finite_degrees_S Δ q xs).1 (positiveDegreeGens_and_finite_degrees_S Δ q xs).2

lemma nextStageInvariant_eq_top_or_eq_least_ratio (q : Ideal M) (xs : List M) :
    (Δ.nextStageInvariant q xs = ⊤ ∧ Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q = ∅) ∨
      ∃ ρ : ℚ, Δ.nextStageInvariant q xs = (ρ : WithTop ℚ) ∧ IsLeast (Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q) ρ := by
  rcases orderRatios_eq_empty_or_exists_isLeast_at_stage Δ q xs with h | ⟨ρ, hρ⟩
  · exact Or.inl ⟨nextInvariant_eq_top_of_orderRatios_eq_empty Δ h, h⟩
  · exact Or.inr ⟨ρ, nextInvariant_eq_of_isLeast Δ hρ, hρ⟩

lemma nextStageInvariant_le_of_mem_orderRatios (q : Ideal M) (xs : List M) {ρ : ℚ}
    (hρ : ρ ∈ Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q) : Δ.nextStageInvariant q xs ≤ ρ := by
  rcases nextStageInvariant_eq_top_or_eq_least_ratio Δ q xs with ⟨-, h⟩ | ⟨σ, h1, h2⟩
  · rw [h] at hρ; exact absurd hρ (Set.notMem_empty _)
  · rw [h1]; exact_mod_cast h2.2 hρ

lemma nextStageInvariant_nonneg (q : Ideal M) (xs : List M) : 0 ≤ Δ.nextStageInvariant q xs :=
  nextInvariant_nonneg Δ (positiveDegreeGens_and_finite_degrees_S Δ q xs).1

lemma mem_of_mem_coeffGens_of_le_nextStageInvariant (q : Ideal M) (xs : List M) {a : WithTop ℚ} (ha : 0 < a) (haN : a ≤ Δ.nextStageInvariant q xs)
    {p : M × ℚ} (hp : p ∈ Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop a)) : p.1 ∈ q := by
  obtain ⟨g, b, m, hgb, hy, hp2, hpos⟩ := hp
  by_contra hyq
  have hb : 0 < b := (positiveDegreeGens_and_finite_degrees_S Δ q xs).1 _ hgb
  have hlt := (sub_mul_recipWithTop_pos_iff ha hb m).mp (hp2 ▸ hpos)
  have hle := nextStageInvariant_le_of_mem_orderRatios Δ q xs ⟨g, b, m, hgb, ⟨p.1, hy, hyq⟩, rfl⟩
  exact absurd (lt_of_le_of_lt (le_trans haN hle) hlt) (lt_irrefl _)

theorem filtrationNontrivialAt_cof_iff_le_nextStageInvariant (q : Ideal M) (xs : List M) {a : WithTop ℚ} (ha : 0 < a) :
    FiltrationNontrivialAt q (Δ.stageCoeffRees q xs a) ↔ a ≤ Δ.nextStageInvariant q xs := by
  constructor
  · intro hN
    by_contra hlt
    rw [not_le] at hlt
    rcases nextStageInvariant_eq_top_or_eq_least_ratio Δ q xs with ⟨h, -⟩ | ⟨ρ, h1, h2⟩
    · rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    · obtain ⟨g, b, m, hgb, ⟨y, hy, hyq⟩, hρ⟩ := h2.1
      have hb : 0 < b := (positiveDegreeGens_and_finite_degrees_S Δ q xs).1 _ hgb
      have hpos : 0 < b - m * recipWithTop a := by
        rw [sub_mul_recipWithTop_pos_iff ha hb m, ← hρ, ← h1]; exact hlt
      have hmem : y ∈ Δ.stageCoeffRees q xs a (b - m * recipWithTop a) :=
        fst_mem_rees_of_mem_gens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop a)) (p := (y, b - m * recipWithTop a))
          ⟨g, b, m, hgb, hy, rfl, hpos⟩ le_rfl
      exact hyq (hN _ hpos hmem)
  · intro haN e he
    exact rees_le_of_forall_gen_mem _ q (fun p hp => mem_of_mem_coeffGens_of_le_nextStageInvariant Δ q xs ha haN hp) he

end

end Foliation.AllRanks.Resolution.ContactStages
