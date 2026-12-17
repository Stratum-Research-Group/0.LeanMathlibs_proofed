import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RefinedStandardForm
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion

namespace ResidueRoots

theorem residue_dvd {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] {Q P : F[X]} {u : F}
    (hu : u ≠ 0) {e m n : ℕ} (hp : p ∣ e) (hP : P ≠ 0)
    (h : X ^ m * expand F e Q = C u * X ^ n * P) :
    Q ≠ 0 ∧ p * rootMultiplicity 1 Q ≤ rootMultiplicity 1 P := by
  have hQ : Q ≠ 0 := by
    rintro rfl
    have hne : C u * X ^ n * P ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.2 hu) (pow_ne_zero _ X_ne_zero)) hP
    exact hne (by simpa using h.symm)
  refine ⟨hQ, ?_⟩
  obtain ⟨R, hR⟩ := pow_rootMultiplicity_dvd Q 1
  obtain ⟨e', rfl⟩ := hp
  have h1 : (X - C 1 : F[X]) ^ p ∣ X ^ (p * e') - C 1 := by
    have h2 : (X ^ (p * e') - C 1 : F[X]) = (X ^ e' - 1) ^ p := by
      rw [sub_pow_char, ← pow_mul, mul_comm e' p]
      simp
    rw [h2]
    refine pow_dvd_pow_of_dvd ?_ p
    simpa using sub_dvd_pow_sub_pow (X : F[X]) 1 e'
  have h3 : (X - C 1 : F[X]) ^ (p * rootMultiplicity 1 Q) ∣ expand F (p * e') Q := by
    conv_rhs => rw [hR]
    rw [map_mul, map_pow, map_sub, expand_X, expand_C, pow_mul]
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 _) _
  have h4 : (X - C 1 : F[X]) ^ (p * rootMultiplicity 1 Q) ∣ (C u * P) * X ^ n := by
    have : (C u * P) * X ^ n = X ^ m * expand F (p * e') Q := by rw [h]; ring
    rw [this]
    exact Dvd.dvd.mul_left h3 _
  have hc : IsCoprime (X - C 1 : F[X]) X := ⟨-1, 1, by simp⟩
  have h5 := (hc.pow (m := p * rootMultiplicity 1 Q) (n := n)).dvd_of_dvd_mul_right h4
  have h6 : (X - C 1 : F[X]) ^ (p * rootMultiplicity 1 Q) ∣ P :=
    ((isUnit_C.2 (isUnit_iff_ne_zero.2 hu)).dvd_mul_left).1 h5
  exact (le_rootMultiplicity_iff hP).2 h6

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

noncomputable abbrev roots : w.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring :=
  IsLocalRing.residue _

theorem isUnit_iff_residue_ne_zero (a : w.valuationSubring) : IsUnit a ↔ w (a : Ω) = 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    have h1 : w ((b : w.valuationSubring) : Ω) ≤ 1 := (b : w.valuationSubring).2
    have h2 : w (((b⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : Ω) ≤ 1 :=
      ((b⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring).2
    have h3 : w ((b : w.valuationSubring) : Ω) *
        w (((b⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : Ω) = 1 := by
      rw [← map_mul, ← Subring.coe_mul]
      simp
    refine le_antisymm h1 ?_
    calc (1 : ℝ≥0) = _ := h3.symm
      _ ≤ w ((b : w.valuationSubring) : Ω) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have h0 : (a : Ω) ≠ 0 := by
      intro h0
      rw [h0] at h
      simp at h
    have hi : w (a : Ω)⁻¹ ≤ 1 := by rw [map_inv₀, h]; simp
    refine IsUnit.of_mul_eq_one (⟨(a : Ω)⁻¹, hi⟩ : w.valuationSubring) ?_
    ext
    simp [h0]

theorem residue_eq_zero_iff (a : w.valuationSubring) : roots w a = 0 ↔ w (a : Ω) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_residue_ne_zero]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, fun h => h.ne⟩

theorem exists_lift (P : Polynomial Ω) (h : ∀ i, w (P.coeff i) ≤ 1) :
    ∃ P₀ : Polynomial w.valuationSubring, P₀.map w.valuationSubring.subtype = P := by
  have : P ∈ lifts w.valuationSubring.subtype :=
    (lifts_iff_coeff_lifts P).2 fun i => ⟨⟨P.coeff i, h i⟩, rfl⟩
  exact (mem_lifts _).1 this

theorem count_eq (hNP : ValuedFieldExtensions.NewtonPolygon Ω w) (P₀ : Polynomial w.valuationSubring) (hb : P₀.map (roots w) ≠ 0) :
    count (P₀.map w.valuationSubring.subtype) (fun τ => w (1 - τ) < 1) =
      rootMultiplicity 1 (P₀.map (roots w)) := by
  classical
  set P := P₀.map w.valuationSubring.subtype with hPdef
  set G₀ := taylor 1 P₀ with hG₀
  have hGm : taylor 1 P = G₀.map w.valuationSubring.subtype := by
    rw [hG₀, map_taylor, map_one]
  have hGb : taylor 1 (P₀.map (roots w)) = G₀.map (roots w) := by
    rw [hG₀, map_taylor, map_one]
  have hn : rootMultiplicity 1 (P₀.map (roots w)) = (G₀.map (roots w)).natTrailingDegree := by
    rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply, hGb]
  have hbar : G₀.map (roots w) ≠ 0 := by
    rw [← hGb]
    exact fun h => hb ((taylor_eq_zero _ _).1 h)
  set n := (G₀.map (roots w)).natTrailingDegree with hndef
  have hc : ∀ i, (taylor 1 P).coeff i = ((G₀.coeff i : w.valuationSubring) : Ω) := by
    intro i
    rw [hGm, coeff_map]
    rfl
  have h1 : ∀ i, w ((taylor 1 P).coeff i) ≤ 1 := fun i => by
    rw [hc]
    exact (G₀.coeff i).2
  have hn1 : w ((taylor 1 P).coeff n) = 1 := by
    rw [hc]
    refine le_antisymm (G₀.coeff n).2 (not_lt.1 fun h => ?_)
    have h2 := (residue_eq_zero_iff w _).2 h
    have h3 : (G₀.map (roots w)).trailingCoeff ≠ 0 := trailingCoeff_nonzero_iff_nonzero.2 hbar
    apply h3
    rw [trailingCoeff, ← hndef, coeff_map]
    exact h2
  have hlt : ∀ i, i < n → w ((taylor 1 P).coeff i) < 1 := by
    intro i hi
    rw [hc, ← residue_eq_zero_iff, ← coeff_map]
    exact coeff_eq_zero_of_lt_natTrailingDegree hi
  have hP : P ≠ 0 := by
    intro h0
    have h2 : P₀ = 0 := by
      apply map_injective _ w.valuationSubring.subtype_injective
      simpa using h0
    exact hb (by simp [h2])
  have hG : taylor 1 P ≠ 0 := fun h => hP ((taylor_eq_zero _ _).1 h)
  have hcard := (hNP (taylor 1 P) 1 n hG one_pos (fun i => by simp [hn1, h1 i])).2
    (fun i hi => by simp [hn1, hlt i hi])
  have hroots : (taylor 1 P).roots = P.roots.map (fun x => x - 1) := by
    have := roots_comp_C_mul_X_add_C P 1 1 isUnit_one
    simpa [taylor_apply] using this
  unfold count
  rw [hn, ← hcard, hroots, Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro x _
  simp [Valuation.map_sub_swap w x 1]

end ResidueRoots

open Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots in
theorem exists_lift_of_residue {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] (hNP : ValuedFieldExtensions.NewtonPolygon Ω w) : RootCondition Ω w p := by
  intro P Q u e m n hpe he hu hP hQ ⟨i, hi⟩ hD
  have hCh : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨P₀, rfl⟩ := exists_lift w P hP
  obtain ⟨Q₀, rfl⟩ := exists_lift w Q hQ
  let u₀ : w.valuationSubring := ⟨u, hu.le⟩
  have hPb : P₀.map (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w) ≠ 0 := by
    intro h0
    have h1 : Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w (P₀.coeff i) = 0 := by
      rw [← coeff_map, h0, coeff_zero]
    have h2 := (residue_eq_zero_iff w _).1 h1
    rw [coeff_map] at hi
    exact h2.ne hi
  have hub : Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w u₀ ≠ 0 := fun h => ((residue_eq_zero_iff w u₀).1 h).ne hu
  have hmap : (X ^ m * expand w.valuationSubring e Q₀ - C u₀ * X ^ n * P₀).map
      w.valuationSubring.subtype = X ^ m * expand Ω e (Q₀.map w.valuationSubring.subtype) -
        C u * X ^ n * P₀.map w.valuationSubring.subtype := by
    simp [Polynomial.map_sub, Polynomial.map_mul, map_expand, u₀]
  have hD0 : (X ^ m * expand w.valuationSubring e Q₀ - C u₀ * X ^ n * P₀).map (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w) = 0 := by
    ext j
    rw [coeff_map, coeff_zero, residue_eq_zero_iff]
    have := hD j
    rw [← hmap, coeff_map] at this
    exact this
  have heq : X ^ m * expand _ e (Q₀.map (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w)) = C (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w u₀) * X ^ n * P₀.map (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w) := by
    have h2 := sub_eq_zero.1 (by simpa [Polynomial.map_sub, Polynomial.map_mul, map_expand] using hD0)
    exact h2
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField w.valuationSubring) = 0 := by
    have h1 : ((p : w.valuationSubring) : Ω) = 0 := by simp
    have h2 : (p : w.valuationSubring) = 0 := Subtype.ext h1
    rw [← map_natCast (Desingularization.SemistableReduction.RegularModels.ChartExpansion.ResidueRoots.roots w), h2, map_zero]
  have hCr : CharP (IsLocalRing.ResidueField w.valuationSubring) p :=
    (CharP.ringChar_of_prime_eq_zero hpf.out hp0) ▸ ringChar.charP _
  obtain ⟨hQb, hle⟩ := residue_dvd hub hpe hPb heq
  refine ⟨?_, ?_⟩
  · intro h0
    have h2 : Q₀ = 0 := by
      apply map_injective _ w.valuationSubring.subtype_injective
      simpa using h0
    exact hQb (by simp [h2])
  · rw [count_eq w hNP P₀ hPb, count_eq w hNP Q₀ hQb]
    exact hle

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
