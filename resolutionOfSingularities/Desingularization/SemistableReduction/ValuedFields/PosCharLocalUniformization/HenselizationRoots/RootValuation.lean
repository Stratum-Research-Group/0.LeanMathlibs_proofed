import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootConstruction
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.RegularCompatibility
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

def exponent {Ω : Type u} [Field Ω] (C : Subfield Ω) : Prop :=
  ∀ (r s : ℕ) (x' : Fin r → Ω) (W : Fin s → Ω) (θ' : Ω) (n : ℕ) (x'' : Fin r → Ω), 0 < n →
    (∀ i, x'' i ^ n = x' i) → ∀ b ∈ grothendieckGroup C x'' W θ', ∃ c : (Fin r → Fin n) → Ω,
      (∀ α, c α ∈ grothendieckGroup C x' W θ') ∧ b = ∑ α, c α * ∏ i, x'' i ^ (α i : ℕ)

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s n : ℕ}
  {x' x'' : Fin r → Ω} {W : Fin s → Ω} {θ' : Ω}

theorem root_independent (hsh : IsSemistableShape w C x' W θ') (hn0 : 0 < n) (hx : ∀ i, x'' i ^ n = x' i)
    (a : Fin r → ℤ) (γ : C) (hγ : γ ≠ 0) (h : ∏ i, w (x'' i) ^ a i = w (γ : Ω)) : a = 0 := by
  have h2 : (∏ i, w (x'' i) ^ a i) ^ n = w ((γ ^ n : C) : Ω) := by
    rw [h, ← map_pow]; norm_cast
  rw [← Finset.prod_pow] at h2
  have h3 : ∀ i, (w (x'' i) ^ a i) ^ n = w (x' i) ^ a i := fun i => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm (a i), zpow_mul, zpow_natCast, ← map_pow, hx i]
  simp_rw [h3] at h2
  exact hsh.1.2 a (γ ^ n) (pow_ne_zero _ hγ) h2

theorem variable_ne_zero (hsh : IsSemistableShape w C x' W θ') (hn0 : 0 < n) (hx : ∀ i, x'' i ^ n = x' i) (i : Fin r) :
    w (x'' i) ≠ 0 := by
  rw [Ne, Valuation.zero_iff]
  intro h
  exact hsh.1.1 i (by rw [← hx i, h, zero_pow hn0.ne'])

theorem valuation_term (hsh : IsSemistableShape w C x' W θ') (hn0 : 0 < n) (hx : ∀ i, x'' i ^ n = x' i) {c : Ω}
    (hc : c ∈ grothendieckGroup C x' W θ') (hc0 : c ≠ 0) (α : Fin r → Fin n) :
    ∃ (γ : C) (a : Fin r → ℤ), γ ≠ 0 ∧ w (c * ∏ i, x'' i ^ (α i : ℕ)) =
      w (γ : Ω) * ∏ i, w (x'' i) ^ ((n : ℤ) * a i + ((α i : ℕ) : ℤ)) := by
  obtain ⟨γ, a, hγ, hca⟩ := hsh.2.2.2.1 c hc hc0
  refine ⟨γ, a, hγ, ?_⟩
  rw [map_mul, hca, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hx i, map_pow, map_pow, ← zpow_natCast (w (x'' i)) n, ← zpow_mul,
    zpow_add₀ (variable_ne_zero hsh hn0 hx i), zpow_natCast]

theorem term_injective (hsh : IsSemistableShape w C x' W θ') (hn0 : 0 < n) (hx : ∀ i, x'' i ^ n = x' i) {c c' : Ω}
    (hc : c ∈ grothendieckGroup C x' W θ') (hc0 : c ≠ 0) (hc' : c' ∈ grothendieckGroup C x' W θ') (hc'0 : c' ≠ 0)
    {α β : Fin r → Fin n}
    (h : w (c * ∏ i, x'' i ^ (α i : ℕ)) = w (c' * ∏ i, x'' i ^ (β i : ℕ))) : α = β := by
  obtain ⟨γ, A, hγ, h1⟩ := valuation_term hsh hn0 hx hc hc0 α
  obtain ⟨γ', B, hγ', h2⟩ := valuation_term hsh hn0 hx hc' hc'0 β
  rw [h1, h2] at h
  have hx0 := variable_ne_zero hsh hn0 hx
  have hwγ : w (γ : Ω) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact_mod_cast hγ
  set P1 := ∏ i, w (x'' i) ^ ((n : ℤ) * A i + ((α i : ℕ) : ℤ)) with hP1
  set P2 := ∏ i, w (x'' i) ^ ((n : ℤ) * B i + ((β i : ℕ) : ℤ)) with hP2
  have hP2' : P2 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
  have key : ∏ i, w (x'' i) ^ (((α i : ℕ) : ℤ) - ((β i : ℕ) : ℤ) + (n : ℤ) * (A i - B i)) =
      w ((γ' / γ : C) : Ω) := by
    have ht : ∀ i, w (x'' i) ^ (((α i : ℕ) : ℤ) - ((β i : ℕ) : ℤ) + (n : ℤ) * (A i - B i)) =
        w (x'' i) ^ ((n : ℤ) * A i + ((α i : ℕ) : ℤ)) / w (x'' i) ^ ((n : ℤ) * B i + ((β i : ℕ) : ℤ)) :=
      fun i => by rw [← zpow_sub₀ (hx0 i)]; congr 1; ring
    rw [Finset.prod_congr rfl (fun i _ => ht i), Finset.prod_div_distrib, ← hP1, ← hP2,
      show ((γ' / γ : C) : Ω) = (γ' : Ω) / (γ : Ω) by norm_cast, map_div₀,
      div_eq_div_iff hP2' hwγ, mul_comm P1, h]
  have h0 := root_independent hsh hn0 hx _ (γ' / γ) (div_ne_zero hγ' hγ) key
  funext i
  exact Fin.ext (int_eq_of_dvd_of_lt (α i).isLt (β i).isLt (congrFun h0 i))

theorem term_dominates {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Ω) (hb : ∑ i, f i ≠ 0)
    (hd : ∀ a b, f a ≠ 0 → f b ≠ 0 → w (f a) = w (f b) → a = b) :
    ∃ a0, f a0 ≠ 0 ∧ w (∑ i, f i - f a0) < w (f a0) ∧ w (∑ i, f i) = w (f a0) := by
  classical
  set S := Finset.univ.filter fun i => f i ≠ 0
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hb
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra h
    have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    rw [hne] at this
    exact absurd this (Finset.notMem_empty _)
  obtain ⟨a0, ha0, hmax⟩ := S.exists_max_image (fun i => w (f i)) hS
  have hf0 : f a0 ≠ 0 := (Finset.mem_filter.1 ha0).2
  have hw0 : w (f a0) ≠ 0 := (w.ne_zero_iff).2 hf0
  have hlt : w (∑ i, f i - f a0) < w (f a0) := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ a0)]
    refine w.map_sum_lt hw0 fun i hi => ?_
    by_cases hfi : f i = 0
    · rw [hfi, map_zero]; exact pos_iff_ne_zero.2 hw0
    · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hfi⟩
      exact lt_of_le_of_ne (hmax i hiS) fun he => Finset.ne_of_mem_erase hi (hd i a0 hfi hf0 he)
  exact ⟨a0, hf0, hlt, Valuation.map_eq_of_sub_lt w hlt⟩

end

theorem valuation_root_of_isRoot (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (he : exponent C) : rootValue p w C := by
  classical
  intro hp hS r s x' W θ' hsh n hn0 hn x'' hx b hb hb0
  obtain ⟨c, hcK, hbc⟩ := he r s x' W θ' n x'' hn0 hx b hb
  set f : (Fin r → Fin n) → Ω := fun α => c α * ∏ i, x'' i ^ (α i : ℕ) with hf
  have hne : ∀ α, f α ≠ 0 → c α ≠ 0 := fun α h hc => h (by rw [hf]; simp [hc])
  obtain ⟨α0, hf0, -, hwb⟩ := term_dominates (w := w) f (by rw [← hbc]; exact hb0)
    (fun a b ha hb' h => term_injective hsh hn0 hx (hcK a) (hne a ha) (hcK b) (hne b hb') h)
  obtain ⟨γ, A, hγ, hv⟩ := valuation_term hsh hn0 hx (hcK α0) (hne α0 hf0) α0
  exact ⟨γ, fun i => (n : ℤ) * A i + ((α0 i : ℕ) : ℤ), hγ, by rw [hbc, hwb]; exact hv⟩

theorem isRoot_residue_of_isRoot (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (he : exponent C) : rootRingElement p w C := by
  classical
  intro hp hS r s x' W θ' hsh n hn0 hn x'' hx u hu hu1
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  obtain ⟨c, hcK, huc⟩ := he r s x' W θ' n x'' hn0 hx u hu
  set f : (Fin r → Fin n) → Ω := fun α => c α * ∏ i, x'' i ^ (α i : ℕ) with hf
  have hne : ∀ α, f α ≠ 0 → c α ≠ 0 := fun α h hc => h (by rw [hf]; simp [hc])
  obtain ⟨α0, hf0, hlt, hwu⟩ := term_dominates (w := w) f (by rw [← huc]; exact hu0)
    (fun a b ha hb' h => term_injective hsh hn0 hx (hcK a) (hne a ha) (hcK b) (hne b hb') h)
  set β : Fin r → Fin n := fun _ => ⟨0, hn0⟩ with hβ
  have hfβ : ∀ c0 : Ω, c0 * ∏ i, x'' i ^ (β i : ℕ) = c0 := fun c0 => by simp [hβ]
  have hα0 : α0 = β := by
    refine term_injective hsh hn0 hx (hcK α0) (hne α0 hf0) (grothendieckGroup C x' W θ').one_mem one_ne_zero ?_
    rw [hfβ, map_one]
    have : w (f α0) = 1 := by rw [← hwu, ← huc, hu1]
    exact this
  have hc0 : f α0 = c β := by rw [hα0]; exact hfβ (c β)
  have hw1 : w (c β) = 1 := by rw [← hc0, ← hwu, ← huc, hu1]
  obtain ⟨Q, D, hQ, hD, hDw, happ⟩ := hsh.2.2.2.2 (c β) (hcK β) hw1
  refine ⟨Q, D, hQ, hD, hDw, ?_⟩
  have h1 : w (u - c β) < 1 := by
    rw [← hc0, huc]; exact hlt.trans_eq (by rw [← hwu, ← huc, hu1])
  have : u - (Q.map (evalWeight C W)).eval θ' / evalWeight C W D =
      (u - c β) + (c β - (Q.map (evalWeight C W)).eval θ' / evalWeight C W D) := by ring
  rw [this]
  exact w.map_add_lt h1 happ

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
