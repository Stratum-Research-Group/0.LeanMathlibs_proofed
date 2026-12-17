import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CompletelyIntegrallyClosedDvd

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace LogRegularNormality
open AddMonoidAlgebra
open scoped Pointwise

section
variable {Ob : Type*} [CommRing Ob] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

def toLexExponent (q : Q) : Lex (Fin r → ℤ) := toLex (q : Fin r → ℤ)

theorem toLexExponent_injective : Function.Injective (toLexExponent (Q := Q)) := fun a b h => Subtype.ext (toLex.injective h)

theorem toLexExponent_add (a b : Q) : toLexExponent (a + b) = toLexExponent a + toLexExponent b := by
  simp only [toLexExponent, AddSubmonoid.coe_add, toLex_add]

def IsLexLeadingExponent (X : AddMonoidAlgebra Ob Q) (a0 : Q) : Prop :=
  a0 ∈ X.coeff.support ∧ ∀ q ∈ X.coeff.support, toLexExponent q ≤ toLexExponent a0

theorem exists_isLexLeadingExponent {X : AddMonoidAlgebra Ob Q} (hX : X ≠ 0) : ∃ a0, IsLexLeadingExponent X a0 := by
  have hne : X.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h => hX (coeff_eq_zero.1 h)
  obtain ⟨a0, ha0, hmax⟩ := Finset.exists_max_image _ toLexExponent hne
  exact ⟨a0, ha0, hmax⟩

theorem IsLexLeadingExponent.unique {X : AddMonoidAlgebra Ob Q} {a b : Q} (ha : IsLexLeadingExponent X a) (hb : IsLexLeadingExponent X b) : a = b :=
  toLexExponent_injective (le_antisymm (hb.2 a ha.1) (ha.2 b hb.1))

theorem IsLexLeadingExponent.mul [IsDomain Ob] {X Y : AddMonoidAlgebra Ob Q} {a0 b0 : Q} (ha : IsLexLeadingExponent X a0)
    (hb : IsLexLeadingExponent Y b0) :
    IsLexLeadingExponent (X * Y) (a0 + b0) ∧ (X * Y).coeff (a0 + b0) = X.coeff a0 * Y.coeff b0 := by
  classical
  have hU : UniqueAdd X.coeff.support Y.coeff.support a0 b0 := by
    intro a b ha' hb' he
    have h1 := ha.2 a ha'
    have h2 := hb.2 b hb'
    have he' : toLexExponent a + toLexExponent b = toLexExponent a0 + toLexExponent b0 := by rw [← toLexExponent_add, ← toLexExponent_add, he]
    have hka : toLexExponent a = toLexExponent a0 := by
      by_contra hne
      have hlt : toLexExponent a + toLexExponent b < toLexExponent a0 + toLexExponent b0 := add_lt_add_of_lt_of_le (lt_of_le_of_ne h1 hne) h2
      exact hlt.ne he'
    have : a = a0 := toLexExponent_injective hka
    subst this
    exact ⟨rfl, add_left_cancel he⟩
  have hc := coeff_mul_add_of_uniqueAdd hU
  refine ⟨⟨?_, fun q hq => ?_⟩, hc⟩
  · rw [Finsupp.mem_support_iff, hc]
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha.1) (Finsupp.mem_support_iff.1 hb.1)
  · obtain ⟨a, ha', b, hb', rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset X Y hq)
    rw [toLexExponent_add, toLexExponent_add]
    exact add_le_add (ha.2 a ha') (hb.2 b hb')

theorem IsLexLeadingExponent.pow [IsDomain Ob] {X : AddMonoidAlgebra Ob Q} {a0 : Q} (ha : IsLexLeadingExponent X a0) (n : ℕ) :
    IsLexLeadingExponent (X ^ n) (n • a0) ∧ (X ^ n).coeff (n • a0) = X.coeff a0 ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_smul]
    have h1 : (1 : AddMonoidAlgebra Ob Q).coeff = Finsupp.single 0 1 := by
      rw [one_def, coeff_single]
    refine ⟨⟨?_, fun q hq => ?_⟩, ?_⟩
    · rw [h1, Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact one_ne_zero
    · rw [h1, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hq
      rw [hq]
    · rw [h1, Finsupp.single_eq_same]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih.1.mul ha
    rw [pow_succ, succ_nsmul]
    exact ⟨h1, by rw [h2, ih.2, pow_succ]⟩

end

theorem exists_eq_mul_of_forall_pow_dvd_mul_pow {Ob : Type*} [CommRing Ob] [IsDomain Ob] (hdiv : IsCompletelyIntegrallyClosedDvd Ob) {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : Q.FG) (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) (lam : Q →+ ℕ)
    (hlam : ∀ q, lam q = 0 → q = 0) (N s : ℕ) {B D : AddMonoidAlgebra Ob Q}
    (hB : ∀ q ∈ B.coeff.support, lam q = s) (hB0 : B ≠ 0) (hD0 : D ≠ 0) :
    ∀ A : AddMonoidAlgebra Ob Q, (∀ q ∈ A.coeff.support, lam q = N) → (∀ n : ℕ, B ^ n ∣ D * A ^ n) →
      ∃ F : AddMonoidAlgebra Ob Q, (∀ q ∈ F.coeff.support, lam q + s = N) ∧ A = B * F := by
  classical
  set L := (setOf_apply_eq_finite hQ lam hlam N).toFinset
  obtain ⟨b0, hb0⟩ := exists_isLexLeadingExponent hB0
  obtain ⟨d0, hd0⟩ := exists_isLexLeadingExponent hD0
  suffices H : ∀ m, ∀ A : AddMonoidAlgebra Ob Q,
      (L.filter fun q => ∃ q' ∈ A.coeff.support, toLexExponent q ≤ toLexExponent q').card = m →
      (∀ q ∈ A.coeff.support, lam q = N) → (∀ n : ℕ, B ^ n ∣ D * A ^ n) →
      ∃ F : AddMonoidAlgebra Ob Q, (∀ q ∈ F.coeff.support, lam q + s = N) ∧ A = B * F from
    fun A => H _ A rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A hm hA hdv
  by_cases hA0 : A = 0
  · exact ⟨0, by simp, by simp [hA0]⟩
  obtain ⟨a0, ha0⟩ := exists_isLexLeadingExponent hA0
  have key : ∀ n : ℕ, ((d0 : Fin r → ℤ) + n • ((a0 : Fin r → ℤ) - b0) ∈ Q) ∧
      B.coeff b0 ^ n ∣ D.coeff d0 * A.coeff a0 ^ n := by
    intro n
    obtain ⟨G, hG⟩ := hdv n
    have hL := hd0.mul (ha0.pow n).1
    have hG0 : G ≠ 0 := by
      rintro rfl
      have := hL.1.1
      rw [hG, mul_zero] at this
      simp at this
    obtain ⟨g0, hg0⟩ := exists_isLexLeadingExponent hG0
    have hR := (hb0.pow n).1.mul hg0
    rw [hG] at hL
    have he : d0 + n • a0 = n • b0 + g0 := hL.1.unique hR.1
    constructor
    · have hv : (d0 : Fin r → ℤ) + n • (a0 : Fin r → ℤ) = n • (b0 : Fin r → ℤ) + g0 := by
        have := congrArg Subtype.val he
        push_cast at this
        exact this
      have : (d0 : Fin r → ℤ) + n • ((a0 : Fin r → ℤ) - b0) = g0 := by
        calc (d0 : Fin r → ℤ) + n • ((a0 : Fin r → ℤ) - b0)
            = ((d0 : Fin r → ℤ) + n • (a0 : Fin r → ℤ)) - n • (b0 : Fin r → ℤ) := by
              rw [smul_sub]; abel
          _ = g0 := by rw [hv]; abel
      rw [this]; exact g0.2
    · refine ⟨G.coeff g0, ?_⟩
      calc D.coeff d0 * A.coeff a0 ^ n = D.coeff d0 * (A ^ n).coeff (n • a0) := by rw [(ha0.pow n).2]
        _ = (B ^ n * G).coeff (d0 + n • a0) := hL.2.symm
        _ = (B ^ n * G).coeff (n • b0 + g0) := by rw [he]
        _ = B.coeff b0 ^ n * G.coeff g0 := by rw [hR.2, (hb0.pow n).2]
  have hwQ : (a0 : Fin r → ℤ) - b0 ∈ Q := mem_of_forall_add_nsmul_mem hQ hsat (fun n => (key n).1)
  set w : Q := ⟨_, hwQ⟩ with hw
  obtain ⟨e, he⟩ := hdiv (A.coeff a0) (B.coeff b0) (D.coeff d0) (Finsupp.mem_support_iff.1 hb0.1)
    (Finsupp.mem_support_iff.1 hd0.1) (fun n => (key n).2)
  have hab : a0 = b0 + w := Subtype.ext (by simp [hw])
  have hlw : lam w + s = N := by
    have := hA a0 ha0.1
    rw [hab, map_add, hB b0 hb0.1] at this
    omega
  set A' := A - B * single w e with hA'
  have hsupp : ∀ q ∈ A'.coeff.support, q ∈ A.coeff.support ∨ ∃ b ∈ B.coeff.support, q = b + w := by
    intro q hq
    rw [hA', coeff_sub] at hq
    rcases Finset.mem_union.1 (Finsupp.support_sub hq) with h | h
    · exact Or.inl h
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (support_coeff_mul_single_subset B e w h)
      exact Or.inr ⟨b, hb, rfl⟩
  have hcoef : A'.coeff a0 = 0 := by
    rw [hA', coeff_sub, Finsupp.sub_apply]
    conv_lhs => rw [hab, coeff_mul_single_add]
    rw [← hab, he, sub_self]
  have hlt : ∀ q ∈ A'.coeff.support, toLexExponent q < toLexExponent a0 := by
    intro q hq
    have hne : q ≠ a0 := fun h => (Finsupp.mem_support_iff.1 hq) (h ▸ hcoef)
    refine lt_of_le_of_ne ?_ (fun h => hne (toLexExponent_injective h))
    rcases hsupp q hq with h | ⟨b, hb, rfl⟩
    · exact ha0.2 q h
    · rw [hab, toLexExponent_add, toLexExponent_add]
      exact add_le_add_left (hb0.2 b hb) _
  have hA'N : ∀ q ∈ A'.coeff.support, lam q = N := by
    intro q hq
    rcases hsupp q hq with h | ⟨b, hb, rfl⟩
    · exact hA q h
    · rw [map_add, hB b hb]; omega
  have hsub : (L.filter fun q => ∃ q' ∈ A'.coeff.support, toLexExponent q ≤ toLexExponent q') ⊆
      (L.filter fun q => ∃ q' ∈ A.coeff.support, toLexExponent q ≤ toLexExponent q') := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    obtain ⟨hqL, q', hq', hle⟩ := hq
    exact ⟨hqL, a0, ha0.1, hle.trans (hlt q' hq').le⟩
  have hlt2 : (L.filter fun q => ∃ q' ∈ A'.coeff.support, toLexExponent q ≤ toLexExponent q').card < m := by
    rw [← hm]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨a0, ?_, ?_⟩)
    · rw [Finset.mem_filter]
      exact ⟨(Set.Finite.mem_toFinset _).2 (hA a0 ha0.1), a0, ha0.1, le_rfl⟩
    · rw [Finset.mem_filter]
      rintro ⟨_, q', hq', hle⟩
      exact absurd (hlt q' hq') (not_lt.2 hle)
  obtain ⟨F', hF', hAF'⟩ := ih _ hlt2 A' rfl hA'N (fun n => pow_dvd_mul_sub_mul_pow hdv _ n)
  refine ⟨F' + single w e, fun q hq => ?_, ?_⟩
  · rw [coeff_add, coeff_single] at hq
    rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
    · exact hF' q h
    · have := Finsupp.support_single_subset h
      rw [Finset.mem_singleton] at this
      rw [this]; exact hlw
  · rw [mul_add, ← hAF', hA']; ring

end LogRegularNormality
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
