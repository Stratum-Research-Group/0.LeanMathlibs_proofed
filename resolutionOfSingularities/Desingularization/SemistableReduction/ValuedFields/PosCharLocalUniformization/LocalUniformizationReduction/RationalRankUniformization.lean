import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.SeparableResidueChart
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem prod_zpow_eq_zpow_sum {ι : Type*} (t : Finset ι) {a : ℝ≥0} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ j ∈ t, a ^ f j = a ^ ∑ j ∈ t, f j := by
  classical
  refine Finset.induction_on t (by simp) ?_
  intro j t hj ih
  rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ ha]

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω}

theorem le_of_isValueIndependent (hsh : IsSemistableShape w C x W θ) {m : ℕ} (y : Fin m → grothendieckGroup C x W θ)
    (hy : Desingularization.SemistableReduction.RegularModels.IsValueIndependent C (restrict w (grothendieckGroup C x W θ)) y) : m ≤ r := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hxw : ∀ i, w (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hsh.1.1 i)
  have hcl : ∀ j, ∃ (γ : C) (a : Fin r → ℤ), γ ≠ 0 ∧ w (y j : Ω) = w (γ : Ω) * ∏ i, w (x i) ^ a i :=
    fun j => hsh.2.2.2.1 (y j) (y j).2 (fun h => hy.1 j (Subtype.ext h))
  choose Γ A hΓ hA using hcl
  have hli : ¬ LinearIndependent ℚ (fun j i => (A j i : ℚ)) := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨t, g, hg, j₀, hj₀t, hj₀⟩ := not_linearIndependent_iff.1 hli
  obtain ⟨G, hG⟩ : ∃ G : Fin m → ℚ, ∀ j, G j = if j ∈ t then g j else 0 := ⟨_, fun _ => rfl⟩
  have hGsum : ∀ i, ∑ j, G j * (A j i : ℚ) = 0 := fun i => by
    have h1 := congr_fun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← Finset.sum_subset (Finset.subset_univ t) (fun j _ hj => by rw [hG, if_neg hj, zero_mul]), ← h1]
    exact Finset.sum_congr rfl fun j hj => by rw [hG, if_pos hj]
  obtain ⟨n, hn⟩ : ∃ n : Fin m → ℤ, ∀ j, n j = (G j).num * ∏ j' ∈ Finset.univ.erase j, ((G j').den : ℤ) :=
    ⟨_, fun _ => rfl⟩
  have hnq : ∀ j, (n j : ℚ) = G j * ∏ j', ((G j').den : ℚ) := fun j => by
    rw [hn, ← Finset.mul_prod_erase Finset.univ (fun j' => ((G j').den : ℚ)) (Finset.mem_univ j)]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hrel : ∀ i, ∑ j, n j * A j i = 0 := fun i => by
    have : ((∑ j, n j * A j i : ℤ) : ℚ) = 0 := by
      push_cast
      simp only [hnq]
      rw [show ∑ j, G j * (∏ j', ((G j').den : ℚ)) * (A j i : ℚ) =
          (∏ j', ((G j').den : ℚ)) * ∑ j, G j * (A j i : ℚ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      rw [hGsum i, mul_zero]
    exact_mod_cast this
  have hn0 : n j₀ ≠ 0 := by
    have : (n j₀ : ℚ) ≠ 0 := by
      rw [hnq]
      refine mul_ne_zero (by rw [hG, if_pos hj₀t]; exact hj₀) (Finset.prod_ne_zero_iff.2 fun j' _ => ?_)
      exact_mod_cast (G j').den_nz
    exact_mod_cast this
  have key := hy.2 n (∏ j, Γ j ^ n j) (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hΓ j)) (by
    show ∏ j, w (y j : Ω) ^ n j = w ((∏ j, Γ j ^ n j : C) : Ω)
    simp only [hA, mul_zpow, Finset.prod_mul_distrib]
    have hinner : ∏ j, (∏ i, w (x i) ^ A j i) ^ n j = 1 := by
      rw [Finset.prod_congr rfl fun j _ => (Finset.prod_zpow _ _ _).symm]
      simp only [← zpow_mul]
      rw [Finset.prod_comm]
      rw [Finset.prod_congr rfl fun i _ => prod_zpow_eq_zpow_sum _ (hxw i) _]
      simp only [mul_comm (A _ _), hrel, zpow_zero, Finset.prod_const_one]
    rw [hinner, mul_one]
    push_cast
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => by
      rw [← map_zpow₀ w]
      congr 1)
  exact hn0 (congr_fun key j₀)

theorem rationalRank_eq (hsh : IsSemistableShape w C x W θ) : r = rationalRank C (restrict w (grothendieckGroup C x W θ)) := by
  have hxK : ∀ i, x i ∈ grothendieckGroup C x W θ := fun i => IntermediateField.subset_adjoin C _ (Or.inl (Or.inl ⟨i, rfl⟩))
  have hx : Desingularization.SemistableReduction.RegularModels.IsValueIndependent C (restrict w (grothendieckGroup C x W θ)) (fun i => (⟨x i, hxK i⟩ : grothendieckGroup C x W θ)) :=
    ⟨fun i h => hsh.1.1 i (congrArg Subtype.val h), fun a γ hγ h => hsh.1.2 a γ hγ h⟩
  have hbdd : BddAbove {m | ∃ y : Fin m → grothendieckGroup C x W θ, Desingularization.SemistableReduction.RegularModels.IsValueIndependent C (restrict w (grothendieckGroup C x W θ)) y} :=
    ⟨r, fun m ⟨y, hy⟩ => le_of_isValueIndependent hsh y hy⟩
  show r = sSup {m | ∃ y : Fin m → grothendieckGroup C x W θ, Desingularization.SemistableReduction.RegularModels.IsValueIndependent C (restrict w (grothendieckGroup C x W θ)) y}
  exact le_antisymm (le_csSup hbdd ⟨_, hx⟩) (csSup_le ⟨r, _, hx⟩ fun m ⟨y, hy⟩ => le_of_isValueIndependent hsh y hy)

end

def LocalUniformizationOfResidueTranscendenceDegree (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → s = residueTranscendenceDegree C (restrict w (grothendieckGroup C x W θ))

def LocalUniformizationOfTranscendenceDegree (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ → ((r + 0 + s : ℕ) : Cardinal.{u}) = Algebra.trdeg C (grothendieckGroup C x W θ)

theorem exists_inverse_of {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}
    (h1 : LocalUniformizationOfResidueTranscendenceDegree p w C) (h2 : LocalUniformizationOfTranscendenceDegree p w C) : LocalUniformizationOfInvariantEquality p w C :=
  fun hp hS r s x W θ hsh ho => ⟨rationalRank_eq hsh, h1 hp hS r s x W θ hsh ho, h2 hp hS r s x W θ hsh ho⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
