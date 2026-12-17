import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.LogCoordTaylorData
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ZeroVariablesSpecialization
open scoped BigOperators NNReal
open MvPowerSeries IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

private theorem ringHom_map_aeval {o : Type u} [CommRing o] {A B : Type*} [CommRing A] [CommRing B] [Algebra o A] [Algebra o B]
    {ι : Type} (φ : A →+* B) (hφ : ∀ c, φ (algebraMap o A c) = algebraMap o B c) (g : ι → A)
    (p : MvPolynomial ι o) : φ (MvPolynomial.aeval g p) = MvPolynomial.aeval (fun i => φ (g i)) p := by
  rw [MvPolynomial.map_aeval]
  have : φ.comp (algebraMap o A) = algebraMap o B := RingHom.ext hφ
  rw [this]; rfl

private theorem isUnit_add_of_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] {x y : A} (hx : IsUnit x)
    (hy : y ∈ maximalIdeal A) : IsUnit (x + y) := by
  by_contra h
  have h1 : x + y ∈ maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).2 h
  have h2 : x ∈ maximalIdeal A := by
    have := Ideal.sub_mem _ h1 hy; rwa [add_sub_cancel_right] at this
  exact ((IsLocalRing.mem_maximalIdeal _).1 h2) hx

private theorem exists_map_eq_of_valuation_coeff_le_one {k : Type u} [Field k] (vk : Valuation k ℝ≥0) {ι : Type} (q : MvPolynomial ι k)
    (h : ∀ n, vk (q.coeff n) ≤ 1) : ∃ q' : MvPolynomial ι vk.integer, MvPolynomial.map (algebraMap vk.integer k) q' = q := by
  refine ⟨∑ n ∈ q.support, MvPolynomial.monomial n (⟨q.coeff n, h n⟩ : vk.integer), ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  exact q.support_sum_monomial_coeff

namespace LogCoordTaylorData
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk)

private theorem residueLifts_mem (j : Fin Q.L.d) : Q.L.W j ∈ Q.R := by
  have := Q.L.res.1 (MvPolynomial.X j) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.isPrimitive_X j)
  simpa using this.1

def liftWithWCoords (l : Q.R) : Option (Fin Q.L.d) → Q.R := fun o => Option.elim o l (fun j => ⟨Q.L.W j, Q.residueLifts_mem j⟩)

private theorem coe_aeval_liftWithWCoords (l : Q.R) (q : MvPolynomial (Option (Fin Q.L.d)) vk.integer) :
    ((MvPolynomial.aeval (Q.liftWithWCoords l) q : Q.R) : K) =
      MvPolynomial.aeval (fun o => Option.elim o (l : K) Q.L.W) (MvPolynomial.map (algebraMap vk.integer k) q) := by
  have := ringHom_map_aeval (o := vk.integer) (Q.R.val : Q.R →+* K) (fun c => rfl) (Q.liftWithWCoords l) q
  rw [show ((MvPolynomial.aeval (Q.liftWithWCoords l) q : Q.R) : K) = (Q.R.val : Q.R →+* K) (MvPolynomial.aeval (Q.liftWithWCoords l) q) from rfl,
    this, MvPolynomial.aeval_map_algebraMap]
  congr 2
  funext o; rcases o with _ | j <;> rfl

private theorem update_liftWithWCoords_add (l h : Q.R) : Function.update (Q.liftWithWCoords l) none (Q.liftWithWCoords l none + h) = Q.liftWithWCoords (l + h) := by
  funext o; rcases o with _ | j
  · simp [liftWithWCoords]
  · simp [liftWithWCoords]

private theorem taylorRingHom_algebraMap (c : vk.integer) : Q.taylorRingHom (algebraMap vk.integer Q.R c) = C (algebraMap vk.integer Q.R c) := by
  apply Q.map_subalgebra_val_injective
  rw [show Q.taylorRingHom (algebraMap vk.integer Q.R c) = Q.taylorFun (algebraMap vk.integer Q.R c) from rfl, map_taylorFun, map_C]
  rw [show ((algebraMap vk.integer Q.R c : Q.R) : K) = algebraMap k K (c : k) from rfl, AlgHom.commutes,
    MvPowerSeries.algebraMap_apply]
  rfl

noncomputable def taylorZeroW : Q.R →+* MvPowerSeries Q.TaylorIndex Q.R := (zeroVarsRingHom (fun i => Q.isWDirection i = true)).comp Q.taylorRingHom

private theorem coeff_taylorZeroW (f : Q.R) (N : Q.TaylorIndex →₀ ℕ) :
    coeff N (Q.taylorZeroW f) = if (∀ i, Q.isWDirection i = true → N i = 0) then Q.hasse N f else 0 := by
  rw [taylorZeroW, RingHom.comp_apply, coeff_zeroVarsRingHom]; rfl

private theorem taylorZeroW_algebraMap (c : vk.integer) : Q.taylorZeroW (algebraMap vk.integer Q.R c) = algebraMap vk.integer (MvPowerSeries Q.TaylorIndex Q.R) c := by
  rw [taylorZeroW, RingHom.comp_apply, taylorRingHom_algebraMap, zeroVarsRingHom_C, MvPowerSeries.algebraMap_apply]

private theorem taylorZeroW_residueLifts (j : Fin Q.L.d) : Q.taylorZeroW ⟨Q.L.W j, Q.residueLifts_mem j⟩ = C ⟨Q.L.W j, Q.residueLifts_mem j⟩ := by
  classical
  ext N
  rw [coeff_taylorZeroW, coeff_C]
  have hτ := Q.hT.2.2 j
  split_ifs with h1 h2 h2
  · subst h2; rw [hasse_zero]
  · rw [hasse_coe, hτ, map_add, coeff_C, if_neg h2, zero_add, coeff_C_mul, coeff_X, if_neg, mul_zero]
    · rfl
    · intro h; have := h1 (Sum.inr (Sum.inr j)) rfl; rw [h, Finsupp.single_eq_same] at this; exact one_ne_zero this
  · exfalso; apply h1; subst h2; intro i _; rfl
  · rfl

private theorem coeff_zero_taylorZeroW (f : Q.R) : coeff 0 (Q.taylorZeroW f) = f := by
  simp only [coeff_taylorZeroW, Finsupp.coe_zero, Pi.zero_apply, implies_true, if_true, hasse_zero]

private theorem yDegree_le_degree (N : Q.TaylorIndex →₀ ℕ) : yDegree Q.isYDirection N ≤ N.degree := by
  rw [Finsupp.degree_eq_sum, yDegree]
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega

variable [IsLocalRing Q.R]

private theorem mem_maximalIdeal_iff_coe_mem_nonunitsIn (x : Q.R) : x ∈ maximalIdeal Q.R ↔ (x : K) ∈ nonunitsIn Q.R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, nonunitsIn, Set.mem_ofPred_eq, Q.isU_iff]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

private theorem exists_aeval_mem_maximalIdeal_pow_succ (q : MvPolynomial (Option (Fin Q.L.d)) vk.integer) (u : Q.R)
    (h1 : MvPolynomial.aeval (Q.liftWithWCoords u) q ∈ maximalIdeal Q.R)
    (h2 : IsUnit (MvPolynomial.aeval (Q.liftWithWCoords u) (MvPolynomial.pderiv none q))) (n : ℕ) :
    ∃ l : Q.R, u - l ∈ maximalIdeal Q.R ∧ MvPolynomial.aeval (Q.liftWithWCoords l) q ∈ maximalIdeal Q.R ^ (n + 1) ∧
      IsUnit (MvPolynomial.aeval (Q.liftWithWCoords l) (MvPolynomial.pderiv none q)) := by
  induction n with
  | zero => exact ⟨u, by rw [sub_self]; exact Ideal.zero_mem _, by simpa using h1, h2⟩
  | succ n ih =>
    obtain ⟨l, hl, hq, hu⟩ := ih
    obtain ⟨v, hv⟩ := hu
    set h : Q.R := -(MvPolynomial.aeval (Q.liftWithWCoords l) q * ((v⁻¹ : Q.Rˣ) : Q.R)) with hh
    have hhm : h ∈ maximalIdeal Q.R ^ (n + 1) := by
      rw [hh]; exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hq)
    have hhm1 : h ∈ maximalIdeal Q.R := Ideal.pow_le_self (by omega) hhm
    obtain ⟨s, hs⟩ := exists_aeval_update_add_eq_pderiv_add_sq_mul q (Q.liftWithWCoords l) none h
    obtain ⟨s', hs'⟩ := exists_aeval_update_add_eq_pderiv_add_sq_mul (MvPolynomial.pderiv none q) (Q.liftWithWCoords l) none h
    rw [update_liftWithWCoords_add] at hs hs'
    refine ⟨l + h, ?_, ?_, ?_⟩
    · have := Ideal.sub_mem _ hl hhm1
      rwa [sub_sub] at this
    · rw [hs, ← hv]
      have : MvPolynomial.aeval (Q.liftWithWCoords l) q + h * (v : Q.R) = 0 := by
        rw [hh, neg_mul, mul_assoc, Units.inv_mul, mul_one, add_neg_cancel]
      rw [this, zero_add]
      have h3 : h ^ 2 ∈ maximalIdeal Q.R ^ (n + 1 + 1) := by
        have := Ideal.pow_mem_pow hhm 2
        rw [← pow_mul] at this
        exact Ideal.pow_le_pow_right (by omega) this
      exact Ideal.mul_mem_right _ _ h3
    · rw [hs', add_assoc]
      refine isUnit_add_of_mem_maximalIdeal ⟨v, hv⟩ ?_
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hhm1) (Ideal.mul_mem_right _ _ (by
        rw [pow_two]; exact Ideal.mul_mem_right _ _ hhm1))

private theorem hasse_mem_maximalIdeal_pow_of_aeval_mem
    (hD : ∀ (n : ℕ) (N : Q.TaylorIndex →₀ ℕ) (x : Q.R), x ∈ maximalIdeal Q.R ^ n → Q.hasse N x ∈ maximalIdeal Q.R ^ (n - yDegree Q.isYDirection N))
    (q : MvPolynomial (Option (Fin Q.L.d)) vk.integer) (l : Q.R) (n : ℕ)
    (hq : MvPolynomial.aeval (Q.liftWithWCoords l) q ∈ maximalIdeal Q.R ^ n)
    (hu : IsUnit (MvPolynomial.aeval (Q.liftWithWCoords l) (MvPolynomial.pderiv none q))) :
    ∀ N : Q.TaylorIndex →₀ ℕ, (∀ i, Q.isWDirection i = true → N i = 0) → N ≠ 0 → Q.hasse N l ∈ maximalIdeal Q.R ^ (n - N.degree) := by
  classical
  set F := Q.taylorZeroW l - C l with hF
  have hF0 : coeff 0 F = 0 := by rw [hF, map_sub, coeff_zero_taylorZeroW, coeff_zero_C, sub_self]
  have hCalg : ∀ c : vk.integer, (C : Q.R →+* MvPowerSeries Q.TaylorIndex Q.R) (algebraMap vk.integer Q.R c) =
      algebraMap vk.integer (MvPowerSeries Q.TaylorIndex Q.R) c := fun c => (MvPowerSeries.algebraMap_apply).symm
  obtain ⟨s, hs⟩ := exists_aeval_update_add_eq_pderiv_add_sq_mul q (fun o => (C : Q.R →+* MvPowerSeries Q.TaylorIndex Q.R) (Q.liftWithWCoords l o)) none F
  have hupd : Function.update (fun o => (C : Q.R →+* MvPowerSeries Q.TaylorIndex Q.R) (Q.liftWithWCoords l o)) none
      (C (Q.liftWithWCoords l none) + F) = fun o => Q.taylorZeroW (Q.liftWithWCoords l o) := by
    funext o; rcases o with _ | j
    · simp [hF, liftWithWCoords]
    · simp only [Function.update, reduceCtorEq, dite_false]
      exact (Q.taylorZeroW_residueLifts j).symm
  rw [hupd, ← ringHom_map_aeval (o := vk.integer) Q.taylorZeroW Q.taylorZeroW_algebraMap, ← ringHom_map_aeval (o := vk.integer) C hCalg (Q.liftWithWCoords l) q,
    ← ringHom_map_aeval (o := vk.integer) C hCalg (Q.liftWithWCoords l) (MvPolynomial.pderiv none q)] at hs
  have hTq : ∀ N, coeff N (Q.taylorZeroW (MvPolynomial.aeval (Q.liftWithWCoords l) q)) ∈ maximalIdeal Q.R ^ (n - N.degree) := by
    intro N
    rw [coeff_taylorZeroW]
    split_ifs
    · have e1 := Q.yDegree_le_degree N
      exact Ideal.pow_le_pow_right (by omega) (hD n N _ hq)
    · exact Ideal.zero_mem _
  obtain ⟨v, hv⟩ := hu
  have key : ∀ d, ∀ N : Q.TaylorIndex →₀ ℕ, N.degree = d → N ≠ 0 → coeff N F ∈ maximalIdeal Q.R ^ (n - d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro N hNd hN0
      have h1 := hTq N
      rw [hs, map_add, map_add, coeff_C, if_neg hN0, zero_add, coeff_mul_C, hNd] at h1
      have h2 : coeff N (F ^ 2 * s) ∈ maximalIdeal Q.R ^ (n - d) := by
        rw [coeff_mul]
        refine Ideal.sum_mem _ fun xy hxy => Ideal.mul_mem_right _ _ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
        rw [pow_two, coeff_mul]
        refine Ideal.sum_mem _ fun ab hab => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        by_cases ha : ab.1 = 0
        · rw [ha, hF0, zero_mul]; exact Ideal.zero_mem _
        by_cases hb : ab.2 = 0
        · rw [hb, hF0, mul_zero]; exact Ideal.zero_mem _
        have hda := (Finsupp.degree_eq_zero_iff ab.1).not.2 ha
        have hdb := (Finsupp.degree_eq_zero_iff ab.2).not.2 hb
        have hdeg : ab.1.degree + ab.2.degree + xy.2.degree = d := by
          rw [← hNd, ← hxy, ← hab, map_add, map_add]
        have e1 := ih _ (by omega) ab.1 rfl ha
        have e2 := ih _ (by omega) ab.2 rfl hb
        have := Ideal.mul_mem_mul e1 e2
        rw [← pow_add] at this
        exact Ideal.pow_le_pow_right (by omega) this
      have h3 : coeff N F * (v : Q.R) ∈ maximalIdeal Q.R ^ (n - d) := by
        have := Ideal.sub_mem _ h1 h2
        rwa [← hv, add_sub_cancel_right] at this
      have : coeff N F = coeff N F * (v : Q.R) * ((v⁻¹ : Q.Rˣ) : Q.R) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ h3
  intro N hW hN0
  have h := key _ N rfl hN0
  have : coeff N F = Q.hasse N l := by
    rw [hF, map_sub, coeff_taylorZeroW, if_pos hW, coeff_C, if_neg hN0, sub_zero]
  rwa [this] at h

end LogCoordTaylorData

theorem existsApproxConstantLift : ExistsApproxConstantLift.{u} := by
  intro k K _ vk _ _ _ Q _ hD n u
  obtain ⟨q, hq0, hq1, hq2⟩ := Q.L.sep u u.2
  obtain ⟨q', rfl⟩ := exists_map_eq_of_valuation_coeff_le_one vk q hq0
  have h1 : MvPolynomial.aeval (Q.liftWithWCoords u) q' ∈ maximalIdeal Q.R := by
    rw [LogCoordTaylorData.mem_maximalIdeal_iff_coe_mem_nonunitsIn, LogCoordTaylorData.coe_aeval_liftWithWCoords]; exact hq1
  have h2 : IsUnit (MvPolynomial.aeval (Q.liftWithWCoords u) (MvPolynomial.pderiv none q')) := by
    rw [← Q.isU_iff, LogCoordTaylorData.coe_aeval_liftWithWCoords, ← MvPolynomial.pderiv_map]; exact hq2
  obtain ⟨l, hl, hql, hul⟩ := Q.exists_aeval_mem_maximalIdeal_pow_succ q' u h1 h2 n
  refine ⟨l, hl, fun N hW hN0 => ?_⟩
  exact Ideal.pow_le_pow_right (by omega) (Q.hasse_mem_maximalIdeal_pow_of_aeval_mem hD q' l (n + 1) hql hul N hW hN0)

end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
