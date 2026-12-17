import Mathlib
import Foliation.CodimOne.ClosedForms.TorusBasisAndJacobian

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries Polynomial

namespace Foliation.CodimOne.ClosedForms

theorem exists_lt_count_of_mul_lt_length {q E : ℕ} (l : List (Fin q)) (hl : q * E < l.length) : ∃ j, E < l.count j := by
  by_contra h
  push_neg at h
  have h1 := List.sum_map_count_dedup_eq_length l
  have h2 : (l.dedup.map fun x => l.count x).sum ≤ (l.dedup.map fun x => l.count x).length • E :=
    List.sum_le_card_nsmul _ E (by
      intro x hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact h a)
  have h3 : l.dedup.length ≤ q := by simpa using (List.nodup_dedup l).length_le_card
  rw [List.length_map, smul_eq_mul, h1] at h2
  have : l.dedup.length * E ≤ q * E := Nat.mul_le_mul_right E h3
  omega

theorem prod_map_eq_pow_count_mul_prod_filter {M : Type*} [Monoid M] {q : ℕ} (ν : Fin q → M) (hc : ∀ i j, Commute (ν i) (ν j))
    (j : Fin q) (l : List (Fin q)) :
    (l.map ν).prod = ν j ^ l.count j * ((l.filter (fun a => a ≠ j)).map ν).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = j
    · subst h
      simp only [List.map_cons, List.prod_cons, List.count_cons_self, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, ih, pow_succ', _root_.mul_assoc]
    · have hc' : List.count j (a :: l) = List.count j l := by
        simp [List.count_cons, Ne.symm h, h]
      rw [hc', List.filter_cons_of_pos (by simpa using h)]
      simp only [List.map_cons, List.prod_cons, ih]
      rw [← _root_.mul_assoc, ((hc a j).pow_right _).eq, _root_.mul_assoc]

theorem prod_map_eq_zero_of_pow_eq_zero {M : Type*} [MonoidWithZero M] {q E : ℕ} (ν : Fin q → M)
    (hc : ∀ i j, Commute (ν i) (ν j)) (hE : ∀ j, ν j ^ E = 0) (l : List (Fin q)) (hl : q * E < l.length) :
    (l.map ν).prod = 0 := by
  obtain ⟨j, hj⟩ := exists_lt_count_of_mul_lt_length l hl
  rw [prod_map_eq_pow_count_mul_prod_filter ν hc j, show l.count j = E + (l.count j - E) by omega, pow_add, hE, MulZeroClass.zero_mul, MulZeroClass.zero_mul]

section Ld

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

local notation "𝓡" => MvPowerSeries σ K
local notation "𝓓" => Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)
local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries σ K)

theorem list_prod_subquotientEnd (V W : Submodule K 𝓡) {q : ℕ} (T : Fin q → Module.End K 𝓡) (hV : ∀ j, ∀ v ∈ V, T j v ∈ V)
    (hW : ∀ j, ∀ v ∈ W, T j v ∈ W) (l : List (Fin q)) (x : V) :
    ∃ h : (l.map T).prod x ∈ V,
      (l.map fun j => subquotientEnd V W (T j) (hV j) (hW j)).prod (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨_, h⟩ := by
  induction l with
  | nil => exact ⟨by simpa using x.2, by simp⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simpa only [List.map_cons, List.prod_cons, Module.End.mul_apply] using hV a _ h1, ?_⟩
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [h2]
    exact subquotientEnd_mk V W (T a) (hV a) (hW a) _ _ rfl

theorem exists_length_prod_raises_order [IsAlgClosed K] [CharZero K] {q : ℕ} (N : Fin q → 𝓓) (hNm : ∀ j, ∀ f ∈ 𝔪, N j f ∈ 𝔪)
    (hnil : ∀ j, IsNilpotent (linearPartMatrix K (N j)))
    (hcomm : ∀ i j (d : ℕ), ∀ f ∈ 𝔪 ^ d, ⁅N i, N j⁆ f ∈ 𝔪 ^ (d + 1)) (d : ℕ) :
    ∃ L : ℕ, ∀ js : Fin L → Fin q, ∀ f ∈ 𝔪 ^ d,
      (List.ofFn fun l => (N (js l)).toLinearMap).prod f ∈ 𝔪 ^ (d + 1) := by

  have hexp : ∀ j, ∃ e : ℕ, ∀ f : 𝓡, ((N j).toLinearMap ^ e) f ∈ 𝔪 ^ (d + 1) := by
    intro j
    have hτ := PowerSeriesAdic.inducesOnQuotient_inducedQuotEnd (𝔪 ^ (d + 1)) (N j).toLinearMap (Foliation.CodimOne.ClosedForms.derivation_apply_mem_maximalIdeal_pow_of_apply_mem_maximalIdeal (N j) (hNm j) (d + 1))
    obtain ⟨e, he⟩ := isNilpotent_induced_of_isNilpotent_linearPartMatrix K σ (N j) (hNm j) (hnil j) (d + 1) _ hτ
    refine ⟨e, fun f => ?_⟩
    have h1 := inducesOnQuotient_aeval (N j).toLinearMap _ hτ (Polynomial.X ^ e) f
    rw [_root_.map_pow, aeval_X, _root_.map_pow, aeval_X, he, LinearMap.zero_apply] at h1
    exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm
  choose e he using hexp
  set E := ∑ j, e j with hEdef
  refine ⟨q * E + 1, fun js f hf => ?_⟩
  set V := (𝔪 ^ d).restrictScalars K with hV
  set W := (𝔪 ^ (d + 1)).restrictScalars K with hW
  have hNV : ∀ j, ∀ v ∈ V, (N j).toLinearMap v ∈ V := fun j v hv => Foliation.CodimOne.ClosedForms.derivation_apply_mem_maximalIdeal_pow_of_apply_mem_maximalIdeal (N j) (hNm j) d v hv
  have hNW : ∀ j, ∀ v ∈ W, (N j).toLinearMap v ∈ W := fun j v hv => Foliation.CodimOne.ClosedForms.derivation_apply_mem_maximalIdeal_pow_of_apply_mem_maximalIdeal (N j) (hNm j) (d + 1) v hv
  set ν : Fin q → Module.End K (V ⧸ W.comap V.subtype) := fun j => subquotientEnd V W _ (hNV j) (hNW j) with hν
  have hνc : ∀ i j, Commute (ν i) (ν j) := by
    intro i j
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [Module.End.mul_apply, hν]
    rw [subquotientEnd_mk V W _ (hNV j) (hNW j) x ⟨_, hNV j x x.2⟩ rfl,
      subquotientEnd_mk V W _ (hNV i) (hNW i) _ ⟨_, hNV i _ (hNV j x x.2)⟩ rfl,
      subquotientEnd_mk V W _ (hNV i) (hNW i) x ⟨_, hNV i x x.2⟩ rfl,
      subquotientEnd_mk V W _ (hNV j) (hNW j) _ ⟨_, hNV j _ (hNV i x x.2)⟩ rfl, Submodule.Quotient.eq]
    show (N i) ((N j) (x : 𝓡)) - (N j) ((N i) (x : 𝓡)) ∈ 𝔪 ^ (d + 1)
    have := hcomm i j d x x.2
    rwa [Derivation.commutator_apply] at this
  have hνE : ∀ j, ν j ^ E = 0 := by
    intro j
    have hle : e j ≤ E := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hν, subquotientEnd_pow_mk V W _ (hNV j) (hNW j) E x ⟨_, pow_apply_mem_of_stable V _ (hNV j) E x x.2⟩ rfl, LinearMap.zero_apply,
      subquotient_mk_eq_zero_iff]
    show ((N j).toLinearMap ^ E) (x : 𝓡) ∈ 𝔪 ^ (d + 1)
    rw [show E = (E - e j) + e j by omega, pow_add ((N j).toLinearMap), Module.End.mul_apply]
    exact pow_apply_mem_of_stable W _ (hNW j) (E - e j) _ (he j x)
  have hl : q * E < (List.ofFn js).length := by rw [List.length_ofFn]; omega
  have h0 := prod_map_eq_zero_of_pow_eq_zero ν hνc hνE (List.ofFn js) hl
  obtain ⟨hmem, hprod⟩ := list_prod_subquotientEnd V W (fun j => (N j).toLinearMap) hNV hNW (List.ofFn js) ⟨f, hf⟩
  have hfun : (List.ofFn js).map (fun j => subquotientEnd V W ((fun j => (N j).toLinearMap) j) (hNV j) (hNW j)) =
      (List.ofFn js).map ν := rfl
  rw [hfun, h0, LinearMap.zero_apply] at hprod
  have := (subquotient_mk_eq_zero_iff V W _).1 hprod.symm
  have hL : (List.ofFn fun l => (N (js l)).toLinearMap) = (List.ofFn js).map (fun j => (N j).toLinearMap) := by
    rw [List.map_ofFn]; rfl
  rw [hL]
  exact this

end Ld

end Foliation.CodimOne.ClosedForms
