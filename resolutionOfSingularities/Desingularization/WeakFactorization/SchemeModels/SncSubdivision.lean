import Desingularization.WeakFactorization.SchemeModels.BoundaryIdealSheaves
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordOfRegularParameters
import Desingularization.SemistableReduction.SncBlowups.LogCoordinateMonomials
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SingularLocusIdeals
open scoped BigOperators

universe u

private lemma coe_prod_zpow_of_nonneg {K : Type*} [Field K] {n : ℕ} (e : Fin n → Kˣ)
    (a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i) :
    ((∏ i, e i ^ a i : Kˣ) : K) = ∏ i, (e i : K) ^ (a i).toNat := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_lhs => rw [← Int.toNat_of_nonneg (ha i)]
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

private lemma coe_prod_single {K : Type*} [Field K] {n : ℕ} (e : Fin n → Kˣ) (i : Fin n) :
    ((∏ j, e j ^ (Pi.single i (1 : ℤ) : Fin n → ℤ) j : Kˣ) : K) = e i := by
  rw [Fintype.prod_eq_single i (fun j hj => by simp [Pi.single_apply, hj])]
  simp

private lemma monomial_eq_mul {k K : Type*} [Field k] [Field K] [Algebra k K]
    (R : Subalgebra k K) {n : ℕ} (e : Fin n → Kˣ) (he : ∀ i, (e i : K) ∈ R)
    (a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i) (hne : a ≠ 0) :
    ∃ i, ∃ m ∈ R, ((∏ i, e i ^ a i : Kˣ) : K) = m * e i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hi' : a i ≠ 0 := hi
  have hpos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi')
  obtain ⟨t, ht⟩ : ∃ t, (a i).toNat = t + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  refine ⟨i, (e i : K) ^ t * ∏ j ∈ Finset.univ.erase i, (e j : K) ^ (a j).toNat, ?_, ?_⟩
  · exact mul_mem (pow_mem (he i) _) (prod_mem fun j _ => pow_mem (he j) _)
  · rw [coe_prod_zpow_of_nonneg e a ha,
      ← Finset.mul_prod_erase Finset.univ (fun j => (e j : K) ^ (a j).toNat) (Finset.mem_univ i)]
    beta_reduce
    rw [ht, pow_succ]
    ring

theorem snc_subdivision : SncOfRadicalEqMonomial.{u} := by
  intro k K _ _ _ R D D' Cd
  obtain ⟨r, c, d, e, Q, y, W, -, -, -, hmaxl, hres, hsep, htr, -⟩ := Cd
  intro hQ _ hS
  try dsimp only at hQ hS
  obtain ⟨S, hS⟩ := hS
  have hsingle : ∀ i, (Pi.single i (1 : ℤ) : Fin r → ℤ) ∈ Q := fun i => (hQ _).2 fun j => by
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  have hsingle_ne : ∀ i, (Pi.single i (1 : ℤ) : Fin r → ℤ) ≠ 0 := fun i h => by
    simpa using congrFun h i
  have he_old : ∀ i, (e i : K) ∈ Submodule.span R
      ({f | ∃ a ∈ Q, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)} ∪ Set.range y) :=
    fun i => Submodule.subset_span (Or.inl ⟨_, hsingle i, hsingle_ne i, (coe_prod_single e i).symm⟩)
  have heR : ∀ i, (e i : K) ∈ R := fun i => by
    have h : (e i : K) ∈ LogRegularModels.nonUnits R := by
      rw [hmaxl]; exact he_old i
    exact (show (e i : K) ∈ R ∧ _ from h).1
  let σ : Fin S.card → Fin r := fun j => (S.equivFin.symm j : Fin r)
  let τ : Fin Sᶜ.card → Fin r := fun j => (Sᶜ.equivFin.symm j : Fin r)
  let e' : Fin S.card → Kˣ := fun j => e (σ j)
  let y' : Fin (c + Sᶜ.card) → K := Fin.append y (fun j => (e (τ j) : K))
  let Q' : AddSubmonoid (Fin S.card → ℤ) :=
    { carrier := {a | ∀ i, 0 ≤ a i}
      add_mem' := fun ha hb i => add_nonneg (ha i) (hb i)
      zero_mem' := fun _ => le_refl 0 }
  have hQ' : ∀ a, a ∈ Q' ↔ ∀ i, 0 ≤ a i := fun _ => Iff.rfl
  have he_new : ∀ i, (e i : K) ∈ Submodule.span R
      ({f | ∃ a ∈ Q', a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)} ∪ Set.range y') := by
    intro i
    by_cases hi : i ∈ S
    · let j := S.equivFin ⟨i, hi⟩
      refine Submodule.subset_span (Or.inl ⟨Pi.single j 1, (hQ' _).2 fun l => ?_, ?_, ?_⟩)
      · by_cases h : l = j <;> simp [Pi.single_apply, h]
      · intro h; simpa using congrFun h j
      · rw [coe_prod_single]; simp [e', σ, j]
    · have hi' : i ∈ Sᶜ := Finset.mem_compl.2 hi
      let j := Sᶜ.equivFin ⟨i, hi'⟩
      exact Submodule.subset_span (Or.inr ⟨Fin.natAdd c j, by simp [y', τ, j]⟩)
  refine ⟨⟨S.card, c + Sᶜ.card, d, e', Q', y', W, ?_, ?_, ?_, ?_, hres, hsep, ?_, ?_⟩, hQ'⟩
  · 
    refine (AddSubmonoid.fg_iff Q').2 ⟨Set.range (fun i => (Pi.single i (1 : ℤ) : Fin S.card → ℤ)), ?_,
      Set.finite_range _⟩
    refine le_antisymm (AddSubmonoid.closure_le.2 ?_) fun a ha => ?_
    · rintro _ ⟨i, rfl⟩
      refine (hQ' _).2 fun l => ?_
      by_cases h : l = i <;> simp [Pi.single_apply, h]
    · have ha' : ∀ i, 0 ≤ a i := (hQ' a).1 ha
      have hsum : a = ∑ i, (a i).toNat • (Pi.single i (1 : ℤ) : Fin S.card → ℤ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply, Int.toNat_of_nonneg (ha' j), ha' j]
      rw [hsum]
      exact AddSubmonoid.sum_mem _ fun i _ =>
        AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
  · 
    intro a n hn h
    refine (hQ' a).2 fun i => ?_
    have h1 : 0 ≤ (n • a) i := (hQ' _).1 h i
    rw [Pi.smul_apply, nsmul_eq_mul] at h1
    by_contra hc
    replace hc := not_le.mp hc
    have : (n : ℤ) * a i < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) hc
    linarith
  · 
    refine eq_top_iff.2 fun a _ => ?_
    have hsplit : a = (fun i => ((a i).toNat : ℤ)) - (fun i => ((-a i).toNat : ℤ)) := by
      funext i
      simp [Int.toNat_sub_toNat_neg]
    rw [hsplit]
    exact AddSubgroup.sub_mem _
      (AddSubgroup.subset_closure ((hQ' _).2 fun i => Int.natCast_nonneg _))
      (AddSubgroup.subset_closure ((hQ' _).2 fun i => Int.natCast_nonneg _))
  · 
    rw [hmaxl]
    unfold LogRegularModels.spanIn
    congr 1
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro f (⟨a, ha, hne, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨i, m, hm, heq⟩ := monomial_eq_mul R e heR a ((hQ a).1 ha) hne
        rw [heq]
        exact Submodule.smul_mem _ (⟨m, hm⟩ : R) (he_new i)
      · exact Submodule.subset_span (Or.inr ⟨Fin.castAdd _ j, by simp [y']⟩)
    · rintro f (⟨a, ha, hne, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨i, m, hm, heq⟩ := monomial_eq_mul R e' (fun j => heR _) a ((hQ' a).1 ha) hne
        rw [heq]
        exact Submodule.smul_mem _ (⟨m, hm⟩ : R) (he_old (σ i))
      · induction j using Fin.addCases with
        | left j => exact Submodule.subset_span (Or.inr ⟨j, by simp [y']⟩)
        | right j => simpa [y'] using he_old (τ j)
  · 
    rw [htr]
    have h := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at h
    congr 1
    omega
  · 
    refine ⟨fun _ => 1, (hQ' _).2 fun _ => zero_le_one, fun a _ => ⟨∑ i, (a i).toNat, ?_⟩, ?_⟩
    · refine (hQ' _).2 fun j => ?_
      have h1 : (a j).toNat ≤ ∑ i, (a i).toNat :=
        Finset.single_le_sum (f := fun i => (a i).toNat) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      have h1' : ((a j).toNat : ℤ) ≤ ((∑ i, (a i).toNat : ℕ) : ℤ) := by exact_mod_cast h1
      have h2 := Int.self_le_toNat (a j)
      show 0 ≤ (∑ i, (a i).toNat) • (1 : ℤ) - a j
      rw [nsmul_eq_mul, mul_one]
      linarith
    · rw [hS]
      congr 2
      have hprod : ((∏ i, e' i ^ ((fun _ => (1 : ℤ)) i) : Kˣ) : K) = ∏ i ∈ S, (e i : K) := by
        simp only [zpow_one, Units.coe_prod, e', σ]
        exact (Equiv.prod_comp S.equivFin.symm (fun x : S => (e x : K))).trans
          (Finset.prod_coe_sort S (fun i => (e i : K)))
      rw [hprod]

end Desingularization.WeakFactorization.SchemeModels
