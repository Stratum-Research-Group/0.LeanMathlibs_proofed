import Foliation.AllRanks.Resolution.DerivationsOnPolynomials

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

set_option backward.isDefEq.respectTransparency false

variable {M : Type u} [CommRing M]

def snocOfLast {N : Type*} {n : ℕ} (a : N) (f : Fin n → N) : Fin (n + 1) → N := fun k => Fin.lastCases a f k

@[simp] theorem snocOfLast_last {N : Type*} {n : ℕ} (a : N) (f : Fin n → N) : snocOfLast a f (Fin.last n) = a := by
  simp [snocOfLast]

@[simp] theorem snocOfLast_castSucc {N : Type*} {n : ℕ} (a : N) (f : Fin n → N) (i : Fin n) :
    snocOfLast a f i.castSucc = f i := by
  simp [snocOfLast]

section alpha

variable (Δ : DerivationDatum M) (g : M)

theorem polynomialDatum_derivation_last (p : M[X]) : (polynomialDatum Δ g).derivation (Fin.last Δ.rank) p = derivative p := by
  simp only [polynomialDatum, Fin.lastCases_last]; rfl

theorem polynomialDatum_derivation_castSucc (i : Fin Δ.rank) (p : M[X]) :
    (polynomialDatum Δ g).derivation i.castSucc p = derivationCoeffwise (Δ.derivation i) p := by
  simp only [polynomialDatum, Fin.lastCases_castSucc]

theorem polynomialDatum_structureConst_last (j k : Fin (Δ.rank + 1)) : (polynomialDatum Δ g).structConst (Fin.last Δ.rank) j k = 0 := by
  simp [polynomialDatum]

theorem polynomialDatum_structureConst_castSucc_last (i : Fin Δ.rank) (k : Fin (Δ.rank + 1)) :
    (polynomialDatum Δ g).structConst i.castSucc (Fin.last Δ.rank) k = 0 := by
  simp [polynomialDatum]

theorem polynomialDatum_structureConst_castSucc_castSucc_last (i j : Fin Δ.rank) :
    (polynomialDatum Δ g).structConst i.castSucc j.castSucc (Fin.last Δ.rank) = 0 := by
  simp [polynomialDatum]

theorem polynomialDatum_structureConst_castSucc (i j k : Fin Δ.rank) :
    (polynomialDatum Δ g).structConst i.castSucc j.castSucc k.castSucc = C (Δ.structConst i j k) := by
  simp [polynomialDatum]

theorem polynomialDatum_rank : (polynomialDatum Δ g).rank = Δ.rank + 1 := rfl

theorem polynomialDatum_sum_fin_rank {N : Type*} [AddCommMonoid N] (F : Fin (polynomialDatum Δ g).rank → N) :
    ∑ i, F i = ∑ i : Fin Δ.rank, F i.castSucc + F (Fin.last Δ.rank) := Fin.sum_univ_castSucc F

theorem polynomialDatum_act (η : Fin (polynomialDatum Δ g).rank → M[X]) (f : M[X]) :
    (polynomialDatum Δ g).action η f =
      (∑ i : Fin Δ.rank, η i.castSucc * derivationCoeffwise (Δ.derivation i) f) + η (Fin.last Δ.rank) * derivative f := by
  show ∑ k, η k * (polynomialDatum Δ g).derivation k f = _
  rw [polynomialDatum_sum_fin_rank]
  simp only [polynomialDatum_derivation_castSucc, polynomialDatum_derivation_last]

theorem polynomialDatum_derivation_commutator (hΔ : Δ.IsLieDatum) (i j : Fin (Δ.rank + 1)) (f : M[X]) :
    (polynomialDatum Δ g).derivation i ((polynomialDatum Δ g).derivation j f) - (polynomialDatum Δ g).derivation j ((polynomialDatum Δ g).derivation i f)
      = ∑ k, (polynomialDatum Δ g).structConst i j k * (polynomialDatum Δ g).derivation k f := by
  have hc := commutators_of_act_brk Δ hΔ.2.2
  induction i using Fin.lastCases with
  | last =>
    simp only [polynomialDatum_structureConst_last, zero_mul, Finset.sum_const_zero]
    induction j using Fin.lastCases with
    | last => simp
    | cast j => rw [polynomialDatum_derivation_last, polynomialDatum_derivation_castSucc, polynomialDatum_derivation_castSucc, polynomialDatum_derivation_last, derivationCoeffwise_derivative, sub_self]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [polynomialDatum_structureConst_castSucc_last, zero_mul, Finset.sum_const_zero]
      rw [polynomialDatum_derivation_last, polynomialDatum_derivation_castSucc, polynomialDatum_derivation_castSucc, polynomialDatum_derivation_last, derivationCoeffwise_derivative, sub_self]
    | cast j =>
      rw [polynomialDatum_sum_fin_rank, polynomialDatum_structureConst_castSucc_castSucc_last, zero_mul, add_zero]
      simp only [polynomialDatum_derivation_castSucc, polynomialDatum_structureConst_castSucc]
      ext n
      simp only [coeff_sub, derivationCoeffwise_coeff, finsetSum_coeff, coeff_C_mul]
      exact hc i j _

theorem polynomialDatum_isLieDatum (hΔ : Δ.IsLieDatum) : (polynomialDatum Δ g).IsLieDatum := by
  haveI := hΔ.1
  refine ⟨inferInstance, ?_, act_brk_of_commutators _ (polynomialDatum_derivation_commutator Δ g hΔ)⟩
  intro n hn
  have := (hΔ.2.1 n hn).map (Polynomial.C : M →+* M[X])
  simpa using this

theorem polynomialDatum_act_X_sub_C (η : Fin (polynomialDatum Δ g).rank → M[X]) :
    (polynomialDatum Δ g).action η (X - C g) =
      η (Fin.last Δ.rank) - ∑ i : Fin Δ.rank, η i.castSucc * C (Δ.derivation i g) := by
  rw [polynomialDatum_act]
  simp only [_root_.map_sub, derivationCoeffwise_X, derivationCoeffwise_constant, zero_sub, derivative_sub, derivative_X, derivative_C,
    sub_zero, mul_one, mul_neg, Finset.sum_neg_distrib]
  ring

theorem polynomialDatum_mem_G_X_sub_C_iff (η : Fin (polynomialDatum Δ g).rank → M[X]) :
    η ∈ (polynomialDatum Δ g).fieldsVanishingOn [X - C g] ↔
      η (Fin.last Δ.rank) = ∑ i : Fin Δ.rank, η i.castSucc * C (Δ.derivation i g) := by
  simp only [DerivationDatum.fieldsVanishingOn, Set.mem_setOf_eq, List.mem_singleton, forall_eq, polynomialDatum_act_X_sub_C, sub_eq_zero]

theorem act_polynomialDatumRestrict_evalRingHom (η : Fin (polynomialDatum Δ g).rank → M[X]) (hη : η ∈ (polynomialDatum Δ g).fieldsVanishingOn [X - C g])
    (f : M[X]) : Δ.action (polynomialDatumRestrict Δ g η) ((evalRingHom g) f) =
      (evalRingHom g) ((polynomialDatum Δ g).action η f) := by
  rw [polynomialDatum_mem_G_X_sub_C_iff] at hη
  rw [polynomialDatum_act, hη]
  simp only [DerivationDatum.action, polynomialDatumRestrict, coe_evalRingHom, eval_add, eval_mul, eval_finsetSum, eval_C,
    apply_eval_eq_eval_derivationCoeffwise_add_derivative_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem polynomialDatum_isRestriction :
    IsRestrictionDatum (polynomialDatum Δ g) (X - C g) (Pi.single (Fin.last Δ.rank) 1) Δ
      (evalRingHom g) (polynomialDatumRestrict Δ g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  · rw [act_piSingle_one_eq_D, polynomialDatum_derivation_last]; simp
  · intro m; exact ⟨C m, by simp⟩
  · exact ker_evalRingHom g
  · intro η'
    refine ⟨snocOfLast (C (∑ i, η' i * Δ.derivation i g)) (fun i => C (η' i)), ?_, ?_⟩
    · refine (polynomialDatum_mem_G_X_sub_C_iff Δ g _).mpr ?_
      simp only [snocOfLast_last, snocOfLast_castSucc, _root_.map_sum, _root_.map_mul]
    · funext i; simp only [polynomialDatumRestrict, snocOfLast_castSucc, eval_C]
  · intro η _ ζ _ f
    funext i
    simp [polynomialDatumRestrict, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  · intro η hη
    constructor
    · intro h0
      have hd : ∀ i : Fin Δ.rank, (X - C g) ∣ η i.castSucc := by
        intro i
        rw [dvd_iff_isRoot]
        have := congrFun h0 i
        simpa [polynomialDatumRestrict] using this
      choose ζ' hζ' using hd
      refine ⟨snocOfLast (∑ i, ζ' i * C (Δ.derivation i g)) ζ', ?_, ?_⟩
      · refine (polynomialDatum_mem_G_X_sub_C_iff Δ g _).mpr ?_
        simp only [snocOfLast_last, snocOfLast_castSucc]
      · rw [polynomialDatum_mem_G_X_sub_C_iff] at hη
        funext k
        induction k using Fin.lastCases with
        | last =>
          rw [hη]
          show _ = (X - C g) * snocOfLast (∑ i, ζ' i * C (Δ.derivation i g)) ζ' (Fin.last Δ.rank)
          rw [snocOfLast_last, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [hζ' i]; ring)
        | cast i =>
          show _ = (X - C g) * snocOfLast (∑ i, ζ' i * C (Δ.derivation i g)) ζ' i.castSucc
          rw [snocOfLast_castSucc]
          exact hζ' i
    · rintro ⟨ζ, _, rfl⟩
      funext i
      simp [polynomialDatumRestrict, Pi.smul_apply, smul_eq_mul]
  · intro η hη f
    exact act_polynomialDatumRestrict_evalRingHom Δ g η hη f
  · intro η hη ζ hζ
    funext k
    have e1 := act_polynomialDatumRestrict_evalRingHom Δ g η hη (ζ k.castSucc)
    have e2 := act_polynomialDatumRestrict_evalRingHom Δ g ζ hζ (η k.castSucc)
    simp only [polynomialDatumRestrict, coe_evalRingHom] at e1 e2 ⊢
    simp only [DerivationDatum.bracket]
    rw [eval_sub, eval_add, ← e1, ← e2]
    congr 2
    rw [eval_finsetSum, polynomialDatum_sum_fin_rank]
    simp only [polynomialDatum_structureConst_last, mul_zero, Finset.sum_const_zero, add_zero, eval_finsetSum, eval_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [polynomialDatum_sum_fin_rank]
    simp only [polynomialDatum_structureConst_castSucc_last, polynomialDatum_structureConst_castSucc, mul_zero, add_zero, eval_add, eval_mul, eval_C,
      eval_finsetSum, eval_zero]
    simp only [polynomialDatumRestrict]
  · rw [polynomialDatum]
    simp only [Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      coe_evalRingHom, eval_sub, eval_X, eval_C, sub_self]
    have : (evalRingHom g).comp (C : M →+* M[X]) = RingHom.id M := by ext; simp
    rw [this, Ideal.map_id, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq]

end alpha

theorem polynomialDatum_isLieDatum_and_isRestriction : AnyUniverse.PolynomialExtensionRestrictsToBase.{u} := by
  intro M _ Δ g hΔ
  exact ⟨polynomialDatum_isLieDatum Δ g hΔ, polynomialDatum_isRestriction Δ g⟩

end Foliation.AllRanks.Resolution

end
