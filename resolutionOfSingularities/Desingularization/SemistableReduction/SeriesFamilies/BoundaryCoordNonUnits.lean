import Desingularization.SemistableReduction.SeriesFamilies.ComposeListPair
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  induction n with
  | zero => simpa using isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

theorem mem_spanIn_nonUnits_inter_boundaryCoords (hSncLogCoordProperties : SncLogCoordProperties k) {R ξ : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR)
    (hE : IsEssentiallyFiniteType R) (hS : IsSncLogCoord C) (hRξ : R ≤ ξ) {m : K} (hm : m ∈ R) (hm0 : m ≠ 0) (hmπ : πR ⊆ Desingularization.LogRegularModels.radical R {m})
    (hmξ : m ∈ Desingularization.LogRegularModels.nonUnits ξ) : m ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : K)) := by
  classical
  obtain ⟨a, hu⟩ := hSncLogCoordProperties.mono C hE hS m hm hm0 hmπ
  have hmem := (hSncLogCoordProperties.mem C hE hS).1
  have hP0 : (∏ i, (C.e i : K) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (C.e i).ne_zero)
  have hm_eq : m = (m / ∏ i, (C.e i : K) ^ a i) * ∏ i, (C.e i : K) ^ a i := by field_simp
  set u := m / ∏ i, (C.e i : K) ^ a i with hudef
  clear_value u
  by_cases hex : ∃ i, 0 < a i ∧ (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits ξ
  · obtain ⟨i, hai, hei⟩ := hex
    have hsplit : (∏ j, (C.e j : K) ^ a j) =
        ((C.e i : K) ^ (a i - 1) * ∏ j ∈ Finset.univ.erase i, (C.e j : K) ^ a j) * (C.e i : K) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      conv_lhs => rw [show a i = (a i - 1) + 1 by omega, pow_succ]
      ring
    rw [hm_eq, hsplit, ← mul_assoc]
    apply mul_mem_spanIn
    · exact R.mul_mem hu.1
        (R.mul_mem (R.pow_mem (hmem i).1 _) (R.prod_mem fun j _ => R.pow_mem (hmem j).1 _))
    · exact mem_spanIn_of_mem R ⟨hei, i, rfl⟩
  · exfalso
    push Not at hex
    have hPu : Desingularization.LogRegularModels.IsUnitIn ξ (∏ i, (C.e i : K) ^ a i) := by
      apply Finset.prod_induction _ (fun x => Desingularization.LogRegularModels.IsUnitIn ξ x) (fun _ _ hx hy => isUnitIn_mul hx hy) (isUnitIn_one ξ)
      intro i _
      by_cases hai : a i = 0
      · rw [hai, pow_zero]; exact isUnitIn_one ξ
      · have : Desingularization.LogRegularModels.IsUnitIn ξ (C.e i : K) := by
          by_contra hn; exact hex i (Nat.pos_of_ne_zero hai) ⟨hRξ (hmem i).1, hn⟩
        exact isUnitIn_pow this _
    have : Desingularization.LogRegularModels.IsUnitIn ξ m := by rw [hm_eq]; exact isUnitIn_mul (isUnitIn_mono hRξ hu) hPu
    exact hmξ.2 this

theorem nonUnits_eq_spanIn_boundaryCoords (hBase : SubalgebraSpectrumProperties k) (hSncLogCoordProperties : SncLogCoordProperties k) {R ξ : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR)
    (hE : IsEssentiallyFiniteType R) (hS : IsSncLogCoord C) (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) {MM : Set K} (hMM : ∀ m ∈ MM, m ∈ R ∧ m ≠ 0 ∧ πR ⊆ Desingularization.LogRegularModels.radical R {m})
    (hmono : closureIdeal ξ R ⊆ Desingularization.LogRegularModels.spanIn R (closureIdeal ξ R ∩ MM)) :
    Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : K)) := by
  obtain ⟨hL, hRξ, hloc⟩ := (hBase.spec_iff.mp hξ)
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc f hf.1
    have hb0 := hbu.2.1
    have haξ : a ∈ Desingularization.LogRegularModels.nonUnits ξ := by
      refine ⟨hRξ ha, fun hau => hf.2 ?_⟩
      rw [div_eq_mul_inv]; exact isUnitIn_mul hau (isUnitIn_inv hbu)
    have hacl : a ∈ closureIdeal ξ R := ⟨ha, fun _ => haξ⟩
    have h1 : closureIdeal ξ R ∩ MM ⊆ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : K)) := by
      rintro m ⟨hmc, hmM⟩
      obtain ⟨hmR, hm0, hmπ⟩ := hMM m hmM
      exact mem_spanIn_nonUnits_inter_boundaryCoords hSncLogCoordProperties C hE hS hRξ hmR hm0 hmπ (hmc.2 hRξ)
    have h2 := spanIn_mono_subalgebra hRξ _ (spanIn_subset_spanIn h1 (hmono hacl))
    rw [div_eq_mul_inv, mul_comm]
    exact mul_mem_spanIn hbu.2.2 h2
  · intro x hx
    have := spanIn_mono (R := ξ) (Set.inter_subset_left (t := Set.range fun i => (C.e i : K))) hx
    rwa [hBase.nonU_add hL] at this
end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem eq_of_closureIdeal_eq (hBase : SubalgebraSpectrumProperties k) {R ξ ξ₁ : Subalgebra k K} (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (hξ₁ : ξ₁ ∈ Desingularization.LogRegularModels.spec R)
    (h : closureIdeal ξ R = closureIdeal ξ₁ R) : ξ = ξ₁ := by
  have hle := (hBase.spec_iff.mp hξ).2.1
  have hle₁ := (hBase.spec_iff.mp hξ₁).2.1
  obtain ⟨p, _, hp, hξp, -⟩ := hBase.atPrime hle hξ
  obtain ⟨p₁, _, hp₁, hξp₁, -⟩ := hBase.atPrime hle₁ hξ₁
  have hpp : p = p₁ := by
    ext a
    rw [hp, hp₁]
    have e1 : ¬ Desingularization.LogRegularModels.IsUnitIn ξ (a : K) ↔ (a : K) ∈ closureIdeal ξ R :=
      ⟨fun h => ⟨a.2, fun _ => ⟨hle a.2, h⟩⟩, fun h => (h.2 hle).2⟩
    have e2 : ¬ Desingularization.LogRegularModels.IsUnitIn ξ₁ (a : K) ↔ (a : K) ∈ closureIdeal ξ₁ R :=
      ⟨fun h => ⟨a.2, fun _ => ⟨hle₁ a.2, h⟩⟩, fun h => (h.2 hle₁).2⟩
    rw [e1, e2, h]
  rw [hξp, hξp₁, hpp]

theorem cardinal_eq_natCast_sub_of_eq_add {n m : ℕ} {t : Cardinal.{u}} (h : (n : Cardinal.{u}) = (m : Cardinal.{u}) + t) :
    t = ((n - m : ℕ) : Cardinal.{u}) := by
  have ht : t < Cardinal.aleph0 := by
    have h1 : t ≤ (n : Cardinal.{u}) := by rw [h]; exact le_add_self
    exact lt_of_le_of_lt h1 (Cardinal.natCast_lt_aleph0 (n := n))
  obtain ⟨t', rfl⟩ := Cardinal.lt_aleph0.mp ht
  have : n = m + t' := by exact_mod_cast h
  subst this
  simp

theorem trdeg_eq_of_isResidueMap (hBase : SubalgebraSpectrumProperties k) (hSncLogCoordProperties : SncLogCoordProperties k) {R ξ : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR)
    (hE : IsEssentiallyFiniteType R) (hS : IsSncLogCoord C) (hξ : ξ ∈ Desingularization.LogRegularModels.spec R)
    (hcl : closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : K))) (ρ : ξ →ₐ[k] K') (hρ : IsResidueMap ξ ρ) :
    Algebra.trdeg k K' = ((Nat.card {i // Desingularization.LogRegularModels.IsUnitIn ξ (C.e i : K)} + C.c + C.d : ℕ) : Cardinal.{u}) := by
  classical
  have hRξ := (hBase.spec_iff.mp hξ).2.1
  have hmem := (hSncLogCoordProperties.mem C hE hS).1
  let A : Finset (Fin C.r) := Finset.univ.filter fun i => ¬ Desingularization.LogRegularModels.IsUnitIn ξ (C.e i : K)
  obtain ⟨ξ₁, hξ₁, hcl₁, -, -, htr⟩ := hSncLogCoordProperties.face C hE hS A ∅
  have hseq : ((fun i => (C.e i : K)) '' (A : Set (Fin C.r)) ∪
      C.y '' ((∅ : Finset (Fin C.c)) : Set (Fin C.c))) =
      (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : K)) := by
    ext x
    simp only [Finset.coe_empty, Set.image_empty, Set.union_empty, Set.mem_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_range, A]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨hRξ (hmem i).1, hi⟩, i, rfl⟩
    · rintro ⟨hx, i, rfl⟩; exact ⟨i, hx.2, rfl⟩
  have hcleq : closureIdeal ξ R = closureIdeal ξ₁ R := by rw [hcl, hcl₁, hseq]
  have := eq_of_closureIdeal_eq hBase hξ hξ₁ hcleq
  subst this
  have h1 := htr K' ρ hρ
  rw [C.dim] at h1
  have h2 := cardinal_eq_natCast_sub_of_eq_add h1
  rw [h2]
  congr 1
  have hc : (Finset.univ.filter fun i => Desingularization.LogRegularModels.IsUnitIn ξ (C.e i : K)).card + A.card = C.r := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => Desingularization.LogRegularModels.IsUnitIn ξ (C.e i : K))
    simpa [A] using this
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_empty, add_zero]
  omega
end

end Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
