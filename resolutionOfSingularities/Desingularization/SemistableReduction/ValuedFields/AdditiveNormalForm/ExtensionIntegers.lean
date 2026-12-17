import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FramedPullbackData
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable abbrev extensionIntegers (E : Type u) [NormedField E] [IsUltrametricDist E] : ValuationSubring E :=
  (NormedField.valuation (K := E)).valuationSubring

lemma mem_integers {x : E} : x ∈ extensionIntegers E ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma coe_sub_integers (a : extensionIntegers E) : (extensionIntegers E).subtype a = (a : E) := rfl

lemma isUnit_integers_iff (a : extensionIntegers E) : IsUnit a ↔ ‖(a : E)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ‖((w : extensionIntegers E) : E)‖ ≤ 1 := mem_integers.1 (w : extensionIntegers E).2
    have h2 : ‖(((w⁻¹ : (extensionIntegers E)ˣ) : extensionIntegers E) : E)‖ ≤ 1 := mem_integers.1 ((w⁻¹ : (extensionIntegers E)ˣ) : extensionIntegers E).2
    have h3 : ((w : extensionIntegers E) : E) * (((w⁻¹ : (extensionIntegers E)ˣ) : extensionIntegers E) : E) = 1 := by
      calc _ = (((w : extensionIntegers E) * ((w⁻¹ : (extensionIntegers E)ˣ) : extensionIntegers E) : extensionIntegers E) : E) := rfl
        _ = ((1 : extensionIntegers E) : E) := by rw [Units.mul_inv]
        _ = 1 := rfl
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg ((w : extensionIntegers E) : E), norm_nonneg (((w⁻¹ : (extensionIntegers E)ˣ) : extensionIntegers E) : E)]
  · intro h
    have ha : (a : E) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hb : (a : E)⁻¹ ∈ extensionIntegers E := mem_integers.2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hb⟩, Subtype.ext (by simp [ha])⟩

lemma residue_eq_zero_iff_norm_lt_one (a : extensionIntegers E) : IsLocalRing.residue (extensionIntegers E) a = 0 ↔ ‖(a : E)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_integers_iff]
  have := mem_integers.1 a.2
  exact ⟨fun h => lt_of_le_of_ne this h, fun h => ne_of_lt h⟩

lemma residue_ne_zero_iff_norm_eq_one (a : extensionIntegers E) : IsLocalRing.residue (extensionIntegers E) a ≠ 0 ↔ ‖(a : E)‖ = 1 := by
  rw [Ne, residue_eq_zero_iff_norm_lt_one]
  have := mem_integers.1 a.2
  constructor
  · intro h; exact le_antisymm this (not_lt.1 h)
  · intro h; rw [h]; exact lt_irrefl 1

lemma charP_residueField (p : ℕ) [hp : Fact p.Prime] [CharP E p] : CharP (residue E) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have : ((p : extensionIntegers E)) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue (extensionIntegers E)), this, map_zero]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] (p : ℕ) [hp : Fact p.Prime]

lemma norm_expansion_le {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → E} (h : IsOrthogonalBasis p u) (s : σ) :
    ‖u s‖ ≤ 1 :=
  (h.2 0 (fun _ => ⟨0, hp.out.pos⟩)).2 s

def ringUnit {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → E} (h : IsOrthogonalBasis p u) : σ → extensionIntegers E :=
  fun s => ⟨u s, mem_integers.2 (norm_expansion_le p h s)⟩

lemma norm_le_one_of_pow {x : E} (h : ‖x‖ ^ p ≤ 1) : ‖x‖ ≤ 1 :=
  (pow_le_one_iff_of_nonneg (norm_nonneg x) hp.out.ne_zero).1 h

lemma coe_sum_integers {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → extensionIntegers E) (a : (σ → Fin p) → extensionIntegers E) :
    (((∑ I, (∏ s, w s ^ (I s : ℕ)) * a I ^ p : extensionIntegers E)) : E) =
      ∑ I, (∏ s, (w s : E) ^ (I s : ℕ)) * (a I : E) ^ p := by
  rw [← coe_sub_integers, map_sum]
  simp only [map_mul, map_prod, map_pow, coe_sub_integers]

theorem isBounded_residue [CharP E p] {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → E}
    (h : IsOrthogonalBasis p u) : IsPullback p (fun s => IsLocalRing.residue (extensionIntegers E) (ringUnit p h s)) := by
  have := charP_residueField (E := E) p
  intro x
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨a, ha⟩ := h.1 (x : E)
  have hx1 : ‖(x : E)‖ ≤ 1 := mem_integers.1 x.2
  have haI : ∀ I, ‖a I‖ ≤ 1 := fun I =>
    norm_le_one_of_pow p (le_trans (h.2 a I).1 (ha ▸ hx1))
  let aR : (σ → Fin p) → extensionIntegers E := fun I => ⟨a I, mem_integers.2 (haI I)⟩
  have hxR : x = ∑ I, (∏ s, ringUnit p h s ^ (I s : ℕ)) * aR I ^ p := by
    apply Subtype.ext
    rw [coe_sum_integers]
    exact ha
  refine ⟨fun I => IsLocalRing.residue (extensionIntegers E) (aR I), ?_, ?_⟩
  · simp only
    rw [hxR, map_sum]
    simp only [map_mul, map_prod, map_pow]
  · intro b hb
    funext J
    let B : (σ → Fin p) → extensionIntegers E := fun I => Function.surjInv IsLocalRing.residue_surjective (b I)
    have hB : ∀ I, IsLocalRing.residue (extensionIntegers E) (B I) = b I := fun I =>
      Function.surjInv_eq IsLocalRing.residue_surjective (b I)
    let c : (σ → Fin p) → extensionIntegers E := fun I => B I - aR I
    have hc0 : IsLocalRing.residue (extensionIntegers E) (∑ I, (∏ s, ringUnit p h s ^ (I s : ℕ)) * c I ^ p) = 0 := by
      have e1 : IsLocalRing.residue (extensionIntegers E) x = ∑ I, (∏ s, IsLocalRing.residue (extensionIntegers E) (ringUnit p h s) ^
          (I s : ℕ)) * IsLocalRing.residue (extensionIntegers E) (aR I) ^ p := by
        rw [hxR, map_sum]; simp only [map_mul, map_prod, map_pow]
      simp only at hb
      simp only [c, map_sum, map_mul, map_prod, map_pow, map_sub, hB, sub_pow_char, mul_sub,
        Finset.sum_sub_distrib]
      rw [← hb, e1, sub_self]
    rw [residue_eq_zero_iff_norm_lt_one, coe_sum_integers] at hc0
    have hcJ : ‖(c J : E)‖ < 1 := by
      have h1 := (h.2 (fun I => (c I : E)) J).1
      have h2 : ‖(c J : E)‖ ^ p < 1 := lt_of_le_of_lt h1 hc0
      by_contra hn
      push Not at hn
      exact absurd h2 (not_lt.2 (one_le_pow₀ hn))
    have := (residue_eq_zero_iff_norm_lt_one (c J)).2 hcJ
    simp only [c, map_sub, hB, sub_eq_zero] at this
    exact this
end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension
