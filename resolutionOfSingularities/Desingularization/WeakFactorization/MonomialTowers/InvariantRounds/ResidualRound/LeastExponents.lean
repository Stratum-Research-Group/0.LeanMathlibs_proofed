import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound.Spans
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitSubgroup (ξ : Subalgebra k K) : Subgroup Kˣ where
  carrier := {x | (x : K) ∈ ξ ∧ ((x⁻¹ : Kˣ) : K) ∈ ξ}
  one_mem' := by simp [one_mem]
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨by simpa using mul_mem ha1 hb1, ?_⟩
    rw [mul_inv_rev, Units.val_mul]; exact mul_mem hb2 ha2
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    exact ⟨h2, by simpa using h1⟩

theorem monomial_eq_prod_units {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a : Fin C.r → ℕ) :
    monomial C a = ((∏ i, C.e i ^ (a i) : Kˣ) : K) := by
  simp only [monomial, Units.coe_prod, Units.val_pow_eq_pow_val]

private theorem unitMonomial_eq_prod_zpow {r : ℕ} (e : Fin r → Kˣ) (c : Fin r → ℤ) :
    Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial e c =
      ∏ i, (e i : K) ^ c i := by
  simp only [Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial,
    Units.coe_prod, Units.val_zpow_eq_zpow_val]

private theorem derivation_unitMonomial {r : ℕ} (D : Derivation k K K) (e : Fin r → Kˣ) (j : Fin r)
    (hD : ∀ l, D (e l : K) = if l = j then 1 else 0) (c : Fin r → ℤ) :
    D (Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial e c) =
      (c j : K) * Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial e
        (c - Pi.single j 1) := by
  have hsplit : ∀ c' : Fin r → ℤ,
      Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial e c' =
        (e j : K) ^ c' j * ∏ l ∈ Finset.univ.erase j, (e l : K) ^ c' l := by
    intro c'
    rw [unitMonomial_eq_prod_zpow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hconst : ∀ s : Finset (Fin r), j ∉ s → ∀ c' : Fin r → ℤ, D (∏ l ∈ s, (e l : K) ^ c' l) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ c'; simp
    | @insert a s ha ih =>
      intro hj c'
      have haj : a ≠ j := fun h => hj (h ▸ Finset.mem_insert_self a s)
      rw [Finset.prod_insert ha, Derivation.leibniz, ih (fun h => hj (Finset.mem_insert_of_mem h)),
        Derivation.leibniz_zpow, hD, if_neg haj]
      simp
  have hrest : ∏ l ∈ Finset.univ.erase j, (e l : K) ^ ((c - Pi.single j 1 : Fin r → ℤ) l) =
      ∏ l ∈ Finset.univ.erase j, (e l : K) ^ c l := by
    refine Finset.prod_congr rfl (fun l hl => ?_)
    simp [Pi.single_apply, Finset.ne_of_mem_erase hl]
  rw [hsplit, hsplit, Derivation.leibniz, hconst _ (by simp), Derivation.leibniz_zpow, hD, if_pos rfl, hrest]
  simp [Pi.single_apply, smul_eq_mul]
  ring

private theorem unitMonomial_sub_single_mem (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k)
    {R : Subalgebra k K} {πR : Set K} (hE : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R)
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (hC : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) (c : Fin C.r → ℤ) (j : Fin C.r)
    (hc : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e c ∈ R)
    (hj : ((c j : ℤ) : k) ≠ 0) :
    Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e (c - Pi.single j 1) ∈ R := by
  obtain ⟨D, -, hDR, hDt, -⟩ := hS.coord C hE hC
  have hD : ∀ l, D (Fin.castAdd C.d (Fin.castAdd C.c j)) (C.e l : K) = if l = j then 1 else 0 := by
    intro l
    have h := hDt (Fin.castAdd C.d (Fin.castAdd C.c j)) (Fin.castAdd C.d (Fin.castAdd C.c l))
    simp only [Fin.append_left] at h
    rw [h]
    by_cases hl : l = j
    · subst hl; simp
    · rw [if_neg, if_neg hl]
      intro h'
      apply hl
      have := congrArg Fin.val h'
      simp at this
      exact Fin.ext this.symm
  have h1 := hDR (Fin.castAdd C.d (Fin.castAdd C.c j)) _ hc
  rw [derivation_unitMonomial _ C.e j hD c] at h1
  have hjK : ((c j : ℤ) : K) ≠ 0 := by
    rw [← map_intCast (algebraMap k K)]
    exact (map_ne_zero _).2 hj
  have hinv : ((c j : ℤ) : K)⁻¹ ∈ R := by
    rw [← map_intCast (algebraMap k K), ← map_inv₀]
    exact R.algebraMap_mem _
  have h2 := R.mul_mem hinv h1
  rwa [← mul_assoc, inv_mul_cancel₀ hjK, one_mul] at h2

private theorem mem_of_pow_mem_of_isNormal {R : Subalgebra k K}
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) {x : K} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ R) : x ∈ R := by
  refine hN x (IsIntegral.of_pow hn ?_)
  have : x ^ n = algebraMap R K ⟨x ^ n, h⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

private theorem exponent_nonneg_of_unitMonomial_mem (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k)
    {R : Subalgebra k K} {πR : Set K} (hE : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R)
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (hC : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) :
    ∀ c : Fin C.r → ℤ,
      Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e c ∈ R →
        ∀ i, 0 ≤ c i := by
  obtain ⟨p, hp⟩ := CharP.exists k
  have hN := hS.normal C hE hC
  
  have hneg : ∀ c : Fin C.r → ℤ, (∀ l, c l ≤ 0) → c ≠ 0 →
      Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e c ∉ R := by
    intro c hle hne hmem
    have hQ : -c ∈ C.Q := (hC (-c)).2 (fun l => by simp [hle l])
    have hnu := Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.monomial_mem_nonunits C hQ
      (neg_ne_zero.2 hne)
    apply hnu.2
    refine ⟨hnu.1, ?_, ?_⟩
    · rw [unitMonomial_eq_prod_zpow]
      exact Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (Units.ne_zero _))
    · have : (Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e (-c))⁻¹ =
          Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e c := by
        rw [unitMonomial_eq_prod_zpow, unitMonomial_eq_prod_zpow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl (fun l _ => ?_)
        simp [zpow_neg]
      rw [this]; exact hmem
  suffices H : ∀ N : ℕ, ∀ c : Fin C.r → ℤ, ∑ l, max (c l) 0 = (N : ℤ) →
      Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e c ∈ R →
        ∀ i, 0 ≤ c i by
    intro c hc
    have h0 : 0 ≤ ∑ l, max (c l) 0 := Finset.sum_nonneg (fun l _ => le_max_right _ _)
    exact H (∑ l, max (c l) 0).toNat c (Int.toNat_of_nonneg h0).symm hc
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c hcN hc i
  by_contra hi
  push Not at hi
  by_cases hpos : ∃ j, 0 < c j
  swap
  · push Not at hpos
    exact hneg c hpos (fun h => by simp [h] at hi) hc
  obtain ⟨j, hj⟩ := hpos
  have hsum_nonneg : ∀ v : Fin C.r → ℤ, 0 ≤ ∑ l, max (v l) 0 :=
    fun v => Finset.sum_nonneg (fun l _ => le_max_right _ _)
  
  have finish : ∀ c' : Fin C.r → ℤ,
      Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e c' ∈ R →
      ∑ l, max (c' l) 0 < ∑ l, max (c l) 0 → c' i < 0 → False := by
    intro c' hc' hlt hi'
    have hlt' : (∑ l, max (c' l) 0).toNat < N := by
      have := hsum_nonneg c'
      omega
    have := ih _ hlt' c' (Int.toNat_of_nonneg (hsum_nonneg c')).symm hc' i
    omega
  rcases CharP.char_is_prime_or_zero k p with hpr | hp0
  · 
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hpr.two_le
    have hp0' : (0 : ℤ) < p := by omega
    have hrem : ∀ n : ℕ, ∀ v : Fin C.r → ℤ, ∑ l, (v l - p * (c l / p)) = (n : ℤ) →
        (∀ l, p * (c l / p) ≤ v l ∧ v l ≤ c l) →
        Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e v ∈ R →
        Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e
          (fun l => p * (c l / p)) ∈ R := by
      intro n
      induction n with
      | zero =>
        intro v hv hb hvR
        have hzero : ∀ l ∈ Finset.univ, v l - p * (c l / p) = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sub_nonneg.2 (hb l).1)).1 (by simpa using hv)
          exact this
        have : v = fun l => p * (c l / p) := by
          funext l
          have := hzero l (Finset.mem_univ l)
          omega
        rw [← this]; exact hvR
      | succ n ihn =>
        intro v hv hb hvR
        have hex : ∃ l, p * (c l / p) < v l := by
          by_contra hno
          push Not at hno
          have : ∑ l, (v l - p * (c l / p)) = 0 :=
            Finset.sum_eq_zero (fun l _ => by have := hno l; have := (hb l).1; omega)
          omega
        obtain ⟨l, hl⟩ := hex
        have hndvd : ((v l : ℤ) : k) ≠ 0 := by
          rw [Ne, CharP.intCast_eq_zero_iff k p]
          rintro ⟨m, hm⟩
          have hr := Int.emod_def (c l) p
          have hrlt := Int.emod_lt_of_pos (c l) hp0'
          have h1 : c l / p < m := by
            by_contra h; push Not at h
            have := mul_le_mul_of_nonneg_left h hp0'.le
            omega
          have h2 : m < c l / p + 1 := by
            by_contra h; push Not at h
            have := mul_le_mul_of_nonneg_left h hp0'.le
            have := (hb l).2
            nlinarith
          omega
        have hstep := unitMonomial_sub_single_mem hS hE C hC v l hvR hndvd
        refine ihn (v - Pi.single l 1) ?_ ?_ hstep
        · have hpt : ∀ m, (v - Pi.single l 1 : Fin C.r → ℤ) m - p * (c m / p) =
              (v m - p * (c m / p)) - (Pi.single l (1 : ℤ) : Fin C.r → ℤ) m := by
            intro m; simp only [Pi.sub_apply]; ring
          have hsplit : ∑ m, ((v - Pi.single l 1 : Fin C.r → ℤ) m - p * (c m / p)) =
              ∑ m, (v m - p * (c m / p)) - 1 := by
            rw [Finset.sum_congr rfl (fun m _ => hpt m), Finset.sum_sub_distrib, Finset.sum_pi_single']
            simp
          rw [hsplit, hv]; push_cast; ring
        · intro m
          by_cases hml : m = l
          · subst hml; simp; exact ⟨by omega, by have := (hb m).2; omega⟩
          · simp [Pi.single_apply, hml]; exact hb m
    have hfloor := hrem (∑ l, (c l - p * (c l / p))).toNat c
      (Int.toNat_of_nonneg (Finset.sum_nonneg (fun l _ => by
        have := Int.emod_def (c l) p; have := Int.emod_nonneg (c l) hp0'.ne'; omega))).symm
      (fun l => ⟨by have := Int.emod_def (c l) p; have := Int.emod_nonneg (c l) hp0'.ne'; omega, le_rfl⟩) hc
    have hdiv : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e
        (fun l => c l / p) ∈ R := by
      refine mem_of_pow_mem_of_isNormal hN (n := p) hpr.pos ?_
      have : (Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e
          (fun l => c l / p)) ^ p =
          Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e
            (fun l => p * (c l / p)) := by
        rw [unitMonomial_eq_prod_zpow, unitMonomial_eq_prod_zpow, ← Finset.prod_pow]
        refine Finset.prod_congr rfl (fun l _ => ?_)
        rw [← zpow_natCast, ← zpow_mul, mul_comm]
      rw [this]; exact hfloor
    refine finish _ hdiv ?_ ?_
    · refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · have hr := Int.emod_def (c l) p
        have hr0 := Int.emod_nonneg (c l) hp0'.ne'
        have hrlt := Int.emod_lt_of_pos (c l) hp0'
        rcases le_or_gt 0 (c l) with h | h
        · have : 0 ≤ c l / p := Int.ediv_nonneg h hp0'.le
          have : c l / p ≤ c l := by nlinarith
          exact max_le_max this le_rfl
        · have : c l / p < 0 := by
            by_contra h'; push Not at h'; nlinarith
          simp only [max_eq_right this.le, max_eq_right h.le, le_refl]
      · have hr := Int.emod_def (c j) p
        have hr0 := Int.emod_nonneg (c j) hp0'.ne'
        have hrlt := Int.emod_lt_of_pos (c j) hp0'
        have h0 : 0 ≤ c j / p := Int.ediv_nonneg hj.le hp0'.le
        have : c j / p < c j := by nlinarith
        rw [max_eq_left h0, max_eq_left hj.le]
        exact this
    · show c i / p < 0
      have hr := Int.emod_def (c i) p
      have hr0 := Int.emod_nonneg (c i) hp0'.ne'
      by_contra h'; push Not at h'; nlinarith
  · 
    subst hp0
    have hjk : ((c j : ℤ) : k) ≠ 0 := by
      rw [Ne, CharP.intCast_eq_zero_iff k 0]
      simp; omega
    have hstep := unitMonomial_sub_single_mem hS hE C hC c j hc hjk
    have hij : i ≠ j := by rintro rfl; omega
    refine finish _ hstep ?_ ?_
    · refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · by_cases hl : l = j
        · subst hl; simp; omega
        · simp [Pi.single_apply, hl]
      · simp; omega
    · simp only [Pi.sub_apply, Pi.single_apply, if_neg hij]; omega

theorem exponent_le_of_monomial_div_mem (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) {R : Subalgebra k K} {πR : Set K} (hE : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R)
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) (b b' : Fin C.r → ℕ) (h : monomial C b' / monomial C b ∈ R) : b ≤ b' := by
  have heq : monomial C b' / monomial C b =
      Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.unitMonomial C.e
        (fun i => (b' i : ℤ) - b i) := by
    rw [unitMonomial_eq_prod_zpow, monomial_eq_prod_units, monomial_eq_prod_units, Units.coe_prod, Units.coe_prod,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [zpow_sub₀ (Units.ne_zero _), zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rw [heq] at h
  have hnn := exponent_nonneg_of_unitMonomial_mem hS hE C hC _ h
  intro i
  have := sub_nonneg.1 (hnn i)
  exact_mod_cast this

theorem exists_least_exponent_of_principal (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) {R : Subalgebra k K} {πR : Set K}
    (hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hE : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R) (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C)
    (S : Set (Fin C.r → ℕ)) (hne : S.Nonempty) (g : K) (hg : _root_.Desingularization.LogRegularModels.spanIn R (monomial C '' S) = _root_.Desingularization.LogRegularModels.spanIn R {g}) :
    ∃ b ∈ S, ∀ b' ∈ S, b ≤ b' := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn] at hg
  have hg' : Submodule.span R (monomial C '' S) = Submodule.span R {g} := SetLike.coe_injective hg
  obtain ⟨s₀, hs₀⟩ := hne
  have hmem_g : ∀ s ∈ S, ∃ t ∈ R, monomial C s = t * g := by
    intro s hs
    have h1 : monomial C s ∈ Submodule.span R {g} := by
      rw [← hg']; exact Submodule.subset_span ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨t, t.2, by rw [← ht, Subalgebra.smul_def, smul_eq_mul]⟩
  have hmono_ne : ∀ s, monomial C s ≠ 0 := by
    intro s; rw [monomial_eq_prod_units]; exact Units.ne_zero _
  have hg0 : g ≠ 0 := by
    obtain ⟨t, -, ht⟩ := hmem_g s₀ hs₀
    intro h; apply hmono_ne s₀; rw [ht, h, mul_zero]
  have hex : ∃ s ∈ S, g / monomial C s ∈ R := by
    by_contra hno
    push Not at hno
    have hnu : ∀ s ∈ S, monomial C s / g ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      intro s hs
      obtain ⟨t, htR, ht⟩ := hmem_g s hs
      have htq : monomial C s / g = t := by rw [ht, mul_div_assoc, div_self hg0, mul_one]
      show monomial C s / g ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (monomial C s / g)
      refine ⟨htq ▸ htR, fun hu => hno s hs ?_⟩
      obtain ⟨-, -, hinv⟩ := hu
      rw [← inv_div]; exact hinv
    have hgspan : g ∈ Submodule.span R (monomial C '' S) := by
      rw [hg']; exact Submodule.subset_span rfl
    have key : ∀ x ∈ Submodule.span R (monomial C '' S),
        x * g⁻¹ ∈ Submodule.span R (_root_.Desingularization.LogRegularModels.nonUnits R) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, hs, rfl⟩ := hx
        exact Submodule.subset_span (by rw [← div_eq_mul_inv]; exact hnu s hs)
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx
    have h1 := key g hgspan
    rw [mul_inv_cancel₀ hg0] at h1
    have hsp := hB.nonU_add hL
    simp only [_root_.Desingularization.LogRegularModels.spanIn] at hsp
    have h1' : (1 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [← hsp]; exact h1
    obtain ⟨-, hnot⟩ := h1'
    exact hnot ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩
  obtain ⟨s, hs, hsg⟩ := hex
  refine ⟨s, hs, fun b' hb' => ?_⟩
  apply exponent_le_of_monomial_div_mem hS hE C hC
  obtain ⟨t, htR, ht⟩ := hmem_g b' hb'
  have : monomial C b' / monomial C s = t * (g / monomial C s) := by rw [ht, mul_div_assoc]
  rw [this]; exact R.mul_mem htR hsg

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
