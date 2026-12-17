import Foliation.AllRanks.Resolution.StabilityTransferBetweenContacts

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ContactIndependence

open Resolution

section gen
variable {M : Type*} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M) [hq : q.IsPrime]
  {G : Set (Fin Δ.rank → M)}

lemma filtrationNontrivialAt_rees_iff {T : Set (M × ℚ)} (hT : PositiveDegreeGens T) :
    FiltrationNontrivialAt q (reesOfGens T) ↔ ∀ p ∈ T, p.1 ∈ q := by
  constructor
  · intro h p hp; exact h p.2 (hT p hp) (mem_rees_of_mem hp)
  · intro h e he
    apply Ideal.span_le.mpr
    rintro y ⟨l, hl, hs, rfl⟩
    cases l with
    | nil => simp at hs; linarith
    | cons p l =>
      simp only [List.map_cons, List.prod_cons]
      exact Ideal.mul_mem_right _ _ (h p (hl p (by simp)))

lemma positiveDegreeGens_coeffGens {S : Set (M × ℚ)} (ι : ℚ) : PositiveDegreeGens (Δ.coeffGens G S ι) := by
  rintro p ⟨_g, _b, _m, _, _, _, h⟩; exact h

lemma orderRatios_nonneg {S : Set (M × ℚ)} (hS : PositiveDegreeGens S) : ∀ ρ ∈ Δ.orderRatios G S q, 0 ≤ ρ := by
  rintro ρ ⟨g, b, m, hgb, -, rfl⟩
  have : 0 < b := hS _ hgb
  positivity

lemma filtrationNontrivialAt_rees_coeffGens_iff {S : Set (M × ℚ)} (hS : PositiveDegreeGens S) (a : WithTop ℚ) (ha : 0 < a) :
    FiltrationNontrivialAt q (reesOfGens (Δ.coeffGens G S (recipWithTop a))) ↔ ∀ ρ ∈ Δ.orderRatios G S q, a ≤ ρ := by
  rw [filtrationNontrivialAt_rees_iff q (positiveDegreeGens_coeffGens Δ _)]
  constructor
  · rintro h ρ ⟨g, b, m, hgb, ⟨y, hy, hyq⟩, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    have hb : 0 < b := hS _ hgb
    apply hyq
    apply h (y, b - m * recipWithTop a)
    refine ⟨g, b, m, hgb, hy, rfl, ?_⟩
    cases a using WithTop.recTopCoe with
    | top => show 0 < b - m * 0; simpa using hb
    | coe s =>
      rw [recipWithTop_coe]
      have hs : (m : ℚ) / b < s := by exact_mod_cast hlt
      have hs0 : 0 < s := by exact_mod_cast ha
      rw [div_lt_iff₀ hb] at hs
      have : (m : ℚ) * (1 / s) < b := by rw [mul_one_div, div_lt_iff₀ hs0]; linarith
      linarith
  · rintro h p ⟨g, b, m, hgb, hw, hp, hpos⟩
    by_contra hpq
    have hle := h (m / b) ⟨g, b, m, hgb, ⟨p.1, hw, hpq⟩, rfl⟩
    have hb : 0 < b := hS _ hgb
    cases a using WithTop.recTopCoe with
    | top => simp at hle
    | coe s =>
      have hs0 : 0 < s := by exact_mod_cast ha
      have hle' : s ≤ (m : ℚ) / b := by exact_mod_cast hle
      rw [hp, recipWithTop_coe] at hpos
      rw [le_div_iff₀ hb] at hle'
      have : b ≤ (m : ℚ) * (1 / s) := by rw [mul_one_div, le_div_iff₀ hs0]; linarith
      linarith

lemma exists_isLeast_orderRatios {S : Set (M × ℚ)} (hS : PositiveDegreeGens S) (hfin : (Prod.snd '' S).Finite)
    (hne : (Δ.orderRatios G S q).Nonempty) : ∃ ρ, IsLeast (Δ.orderRatios G S q) ρ := by
  obtain ⟨ρ0, h0⟩ := hne
  have hY : {ρ ∈ Δ.orderRatios G S q | ρ ≤ ρ0}.Finite := by
    apply Set.Finite.subset (hfin.biUnion
      (fun b _ => (Set.finite_Iic ⌊ρ0 * b⌋₊).image (fun m : ℕ => (m : ℚ) / b)))
    rintro ρ ⟨⟨g, b, m, hgb, -, rfl⟩, hle⟩
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iic]
    have hb : 0 < b := hS _ hgb
    refine ⟨b, ⟨(g, b), hgb, rfl⟩, m, ?_, rfl⟩
    apply Nat.le_floor
    rw [div_le_iff₀ hb] at hle; exact hle
  obtain ⟨ρ, hρY, hmin⟩ := Set.exists_min_image _ id hY ⟨ρ0, h0, le_rfl⟩
  refine ⟨ρ, hρY.1, fun x hx => ?_⟩
  by_cases hx0 : x ≤ ρ0
  · exact hmin x ⟨hx, hx0⟩
  · exact le_trans hρY.2 (le_of_lt (not_le.mp hx0))

lemma nextInvariant_eq_of_isLeast {S : Set (M × ℚ)} {ρ : ℚ} (h : IsLeast (Δ.orderRatios G S q) ρ) :
    Δ.nextInvariant G S q = ρ := by
  have hex : ∃ ρ, IsLeast (Δ.orderRatios G S q) ρ := ⟨ρ, h⟩
  rw [DerivationDatum.nextInvariant, dif_pos hex]
  congr 1
  exact (Classical.choose_spec hex).unique h

lemma nextInvariant_eq_top_of_orderRatios_eq_empty {S : Set (M × ℚ)} (h : Δ.orderRatios G S q = ∅) : Δ.nextInvariant G S q = ⊤ := by
  rw [DerivationDatum.nextInvariant, dif_neg]
  rintro ⟨ρ, hρ⟩
  have := hρ.1
  rw [h] at this
  exact this

end gen

theorem invariantIndependentOfGenerators : AnyUniverse.InvariantIndependentOfGenerators.{u} := by
  intro M _ Δ q G S S' hq hS hS' hfin hfin' hrees
  have le1 : ∀ {S S' : Set (M × ℚ)}, PositiveDegreeGens S' → (∀ e, reesOfGens S e = reesOfGens S' e) →
      ∀ ι : ℚ, 0 ≤ ι → ∀ e, reesOfGens (Δ.coeffGens G S ι) e ≤ reesOfGens (Δ.coeffGens G S' ι) e := by
    intro S S' hS' hr ι hι e
    apply rees_coeffGens_le_of_gens_mem Δ (isReesFiltration_rees _) _ (hasDegree_rees_coeffGens Δ hι) e
    intro p hp
    have h1 : p.1 ∈ reesOfGens S' p.2 := by rw [← hr p.2]; exact mem_rees_of_mem hp
    exact rees_le_rees_coeffGens Δ hS' G ι p.2 h1
  have hC : ∀ ι : ℚ, 0 ≤ ι → ∀ e, reesOfGens (Δ.coeffGens G S ι) e = reesOfGens (Δ.coeffGens G S' ι) e :=
    fun ι hι e => le_antisymm (le1 hS' hrees ι hι e) (le1 hS (fun e => (hrees e).symm) ι hι e)
  refine ⟨?_, hC⟩
  have hlb : ∀ a : WithTop ℚ, 0 < a →
      ((∀ ρ ∈ Δ.orderRatios G S q, a ≤ ρ) ↔ (∀ ρ ∈ Δ.orderRatios G S' q, a ≤ ρ)) := by
    intro a ha
    rw [← filtrationNontrivialAt_rees_coeffGens_iff Δ q hS a ha, ← filtrationNontrivialAt_rees_coeffGens_iff Δ q hS' a ha]
    have : reesOfGens (Δ.coeffGens G S (recipWithTop a)) = reesOfGens (Δ.coeffGens G S' (recipWithTop a)) :=
      funext (hC _ (recipWithTop_nonneg a ha.le))
    rw [this]
  have side : ∀ {S S' : Set (M × ℚ)}, PositiveDegreeGens S → PositiveDegreeGens S' →
      (∀ a : WithTop ℚ, 0 < a → (∀ ρ ∈ Δ.orderRatios G S' q, a ≤ ρ) → (∀ ρ ∈ Δ.orderRatios G S q, a ≤ ρ)) →
      ∀ ρ ρ', IsLeast (Δ.orderRatios G S q) ρ → IsLeast (Δ.orderRatios G S' q) ρ' → ρ' ≤ ρ := by
    intro S S' hS hS' hl ρ ρ' h h'
    rcases (orderRatios_nonneg Δ q hS' ρ' h'.1).lt_or_eq with hpos | hzero
    · have := hl ρ' (by exact_mod_cast hpos) (fun x hx => by exact_mod_cast h'.2 hx) ρ h.1
      exact_mod_cast this
    · rw [← hzero]; exact orderRatios_nonneg Δ q hS ρ h.1
  by_cases hne : (Δ.orderRatios G S q).Nonempty
  · have hne' : (Δ.orderRatios G S' q).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨ρ, hρ⟩ := hne
      have := (hlb ⊤ (by simp)).mpr (by rw [hemp]; intro x hx; exact absurd hx (Set.notMem_empty x)) ρ hρ
      simp at this
    obtain ⟨ρ, hρ⟩ := exists_isLeast_orderRatios Δ q hS hfin hne
    obtain ⟨ρ', hρ'⟩ := exists_isLeast_orderRatios Δ q hS' hfin' hne'
    rw [nextInvariant_eq_of_isLeast Δ q hρ, nextInvariant_eq_of_isLeast Δ q hρ']
    congr 1
    exact le_antisymm (side hS' hS (fun a ha => (hlb a ha).mp) ρ' ρ hρ' hρ)
      (side hS hS' (fun a ha => (hlb a ha).mpr) ρ ρ' hρ hρ')
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hemp' : Δ.orderRatios G S' q = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨ρ, hρ⟩
      have := (hlb ⊤ (by simp)).mp (by rw [hne]; intro x hx; exact absurd hx (Set.notMem_empty x)) ρ hρ
      simp at this
    rw [nextInvariant_eq_top_of_orderRatios_eq_empty Δ q hne, nextInvariant_eq_top_of_orderRatios_eq_empty Δ q hemp']

end Foliation.AllRanks.Resolution.ContactIndependence
