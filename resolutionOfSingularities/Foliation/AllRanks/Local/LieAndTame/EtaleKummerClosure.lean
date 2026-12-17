import Foliation.AllRanks.Local.LieAndTame.EtaleKummerStepFrame

open Polynomial
open scoped IntermediateField

universe u

namespace Foliation.AllRanks.Local.LieAndTame

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

inductive IsEtaleKummerTower (E : Subfield Ω) : IntermediateField E Ω → Prop
  | bot : IsEtaleKummerTower E ⊥
  | adjoin {M : IntermediateField E Ω} (α : Ω) : IsEtaleKummerTower E M → IsEtaleOrKummerStep M α →
      IsEtaleKummerTower E (M ⊔ IntermediateField.adjoin E {α})

variable {E : Subfield Ω}

def restrictScalarsAlgEquiv {M : IntermediateField E Ω} (N : IntermediateField M Ω) :
    N ≃ₐ[E] N.restrictScalars E where
  toFun x := ⟨x, x.2⟩
  invFun x := ⟨x, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem finiteDimensional_hasBoundedTraceFrame_of_isEtaleKummerTower [CharZero Ω] (hres : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1) {M : IntermediateField E Ω}
    (h : IsEtaleKummerTower E M) : FiniteDimensional E M ∧ HasBoundedTraceFrame E M (algebraMap M Ω) := by
  induction h with
  | bot =>
    exact ⟨inferInstance, hasBoundedTraceFrame_of_finrank_eq_one _ _ _ IntermediateField.finrank_bot⟩
  | @adjoin M α _ hs ih =>
    obtain ⟨hfin, hfr⟩ := ih
    haveI := hfin
    haveI : CharZero M := (algebraMap M Ω).charZero
    obtain ⟨hint, hfrN⟩ := hasBoundedTraceFrame_adjoin_of_isEtaleOrKummerStep (F := M) hres hs
    set N : IntermediateField M Ω := IntermediateField.adjoin M {α}
    haveI : FiniteDimensional M N := IntermediateField.adjoin.finiteDimensional hint
    haveI : FiniteDimensional E N := Module.Finite.trans M N
    have h1 : HasBoundedTraceFrame E N (algebraMap N Ω) :=
      hasBoundedTraceFrame_trans (F := E) (A := M) (B := N) (fun x => rfl) hfr hfrN
    rw [← IntermediateField.restrictScalars_adjoin_eq_sup]
    refine ⟨LinearEquiv.finiteDimensional (restrictScalarsAlgEquiv N).toLinearEquiv, ?_⟩
    exact hasBoundedTraceFrame_of_algEquiv (restrictScalarsAlgEquiv N) (fun x => rfl) h1

theorem isEtaleOrKummerStep_mono {M M' : IntermediateField E Ω} (hle : M ≤ M') {α : Ω} (h : IsEtaleOrKummerStep M α) :
    IsEtaleOrKummerStep M' α := by
  let φ : M →+* M' := (IntermediateField.inclusion hle).toRingHom
  have hφ : (algebraMap M' Ω).comp φ = algebraMap M Ω := rfl
  rcases h with ⟨q, hq, hqc, hq0, hq1⟩ | ⟨p, hp, c, hc⟩
  · refine Or.inl ⟨q.map φ, hq.map φ, fun i => ?_, ?_, ?_⟩
    · rw [coeff_map]; exact hqc i
    · rw [aeval_def, eval₂_map, hφ, ← aeval_def, hq0]
    · rw [derivative_map, aeval_def, eval₂_map, hφ, ← aeval_def, hq1]
  · exact Or.inr ⟨p, hp, φ c, hc⟩

theorem isEtaleKummerTower_sup {M : IntermediateField E Ω} (h : IsEtaleKummerTower E M) :
    ∀ {N : IntermediateField E Ω}, IsEtaleKummerTower E N → IsEtaleKummerTower E (N ⊔ M) := by
  induction h with
  | bot => intro N hN; rwa [sup_bot_eq]
  | @adjoin M α _ hs ih =>
    intro N hN
    rw [← sup_assoc]
    exact IsEtaleKummerTower.adjoin α (ih hN) (isEtaleOrKummerStep_mono le_sup_right hs)

def etaleKummerClosureSet (E : Subfield Ω) : Set Ω := {a | ∃ M, IsEtaleKummerTower E M ∧ a ∈ M}

theorem exists_isEtaleKummerTower_of_subset_etaleKummerClosureSet (s : Finset Ω) (hs : ∀ a ∈ s, a ∈ etaleKummerClosureSet E) :
    ∃ M, IsEtaleKummerTower E M ∧ ∀ a ∈ s, a ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, IsEtaleKummerTower.bot, by simp⟩
  | insert a s has ih =>
    obtain ⟨M, hM, hMs⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
    obtain ⟨M', hM', ha⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨M ⊔ M', isEtaleKummerTower_sup hM' hM, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (le_sup_right : M' ≤ M ⊔ M') ha
    · exact (le_sup_left : M ≤ M ⊔ M') (hMs b hb)

theorem exists_isEtaleKummerTower_mem_mem {a b : Ω} (ha : a ∈ etaleKummerClosureSet E) (hb : b ∈ etaleKummerClosureSet E) :
    ∃ M, IsEtaleKummerTower E M ∧ a ∈ M ∧ b ∈ M := by
  obtain ⟨M, hM, hMa⟩ := ha
  obtain ⟨M', hM', hMb⟩ := hb
  exact ⟨M ⊔ M', isEtaleKummerTower_sup hM' hM, (le_sup_left : M ≤ M ⊔ M') hMa, (le_sup_right : M' ≤ M ⊔ M') hMb⟩

def etaleKummerClosure (E : Subfield Ω) : IntermediateField E Ω where
  carrier := etaleKummerClosureSet E
  mul_mem' {a b} ha hb := by
    obtain ⟨M, hM, h1, h2⟩ := exists_isEtaleKummerTower_mem_mem ha hb; exact ⟨M, hM, MulMemClass.mul_mem h1 h2⟩
  add_mem' {a b} ha hb := by
    obtain ⟨M, hM, h1, h2⟩ := exists_isEtaleKummerTower_mem_mem ha hb; exact ⟨M, hM, AddMemClass.add_mem h1 h2⟩
  algebraMap_mem' c := ⟨⊥, IsEtaleKummerTower.bot, IntermediateField.algebraMap_mem _ c⟩
  inv_mem' a := by
    rintro ⟨M, hM, h⟩; exact ⟨M, hM, InvMemClass.inv_mem h⟩

theorem mem_etaleKummerClosure {a : Ω} : a ∈ etaleKummerClosure E ↔ a ∈ etaleKummerClosureSet E := Iff.rfl

theorem etale_root_mem_etaleKummerClosureSet {P : Polynomial Ω} (hm : P.Monic) (hc : ∀ i, P.coeff i ∈ etaleKummerClosureSet E)
    (hc1 : ∀ i, ‖P.coeff i‖ ≤ 1) {α : Ω} (h0 : P.eval α = 0) (h1 : ‖P.derivative.eval α‖ = 1) :
    α ∈ etaleKummerClosureSet E := by
  classical
  obtain ⟨M, hM, hMs⟩ := exists_isEtaleKummerTower_of_subset_etaleKummerClosureSet ((Finset.range (P.natDegree + 1)).image P.coeff)
    (by intro a ha; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha; exact hc i)
  have hcM : ∀ i, P.coeff i ∈ M := by
    intro i
    by_cases hi : i ≤ P.natDegree
    · exact hMs _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact ZeroMemClass.zero_mem M
  have hl : P ∈ lifts (algebraMap M Ω) := by
    rw [lifts_iff_coeff_lifts]; intro i; exact ⟨⟨_, hcM i⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  have hs : IsEtaleOrKummerStep M α := by
    refine Or.inl ⟨q, hqm, fun i => ?_, ?_, ?_⟩
    · rw [← coeff_map, hq]; exact hc1 i
    · rw [aeval_def, eval₂_eq_eval_map, hq, h0]
    · rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, hq, h1]
  exact ⟨_, IsEtaleKummerTower.adjoin α hM hs,
    (le_sup_right : IntermediateField.adjoin E {α} ≤ M ⊔ _) (IntermediateField.mem_adjoin_simple_self E α)⟩

theorem prime_root_mem_etaleKummerClosureSet {a α : Ω} (ha : a ∈ etaleKummerClosureSet E) {p : ℕ} (hp : p.Prime) (hα : α ^ p = a) :
    α ∈ etaleKummerClosureSet E := by
  obtain ⟨M, hM, haM⟩ := ha
  exact ⟨_, IsEtaleKummerTower.adjoin α hM (Or.inr ⟨p, hp, ⟨a, haM⟩, hα⟩),
    (le_sup_right : IntermediateField.adjoin E {α} ≤ M ⊔ _) (IntermediateField.mem_adjoin_simple_self E α)⟩

theorem root_mem_etaleKummerClosureSet : ∀ (n : ℕ), 0 < n → ∀ {a α : Ω}, a ∈ etaleKummerClosureSet E → α ^ n = a → α ∈ etaleKummerClosureSet E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn a α ha hα
    by_cases h1 : n = 1
    · subst h1; rw [pow_one] at hα; rwa [hα]
    · have hp : (Nat.minFac n).Prime := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm; omega
        · exact h
      have hmn : m < n := by
        have := hp.two_le
        rw [hm]; nlinarith
      have h2 : α ^ m ∈ etaleKummerClosureSet E := prime_root_mem_etaleKummerClosureSet ha hp (by rw [← pow_mul, mul_comm, ← hm, hα])
      exact ih m hmn hm0 h2 rfl

end Foliation.AllRanks.Local.LieAndTame
