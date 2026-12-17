import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LeibnizMaps
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LogDerivationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.TeichmullerLiftUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoefficientDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Mathlib.RingTheory.MvPowerSeries.Substitution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.WedgeNormLowerBound

open MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

section
variable {A : Type*} [CommRing A] {d : ℕ}

noncomputable def divLeadingVariable (f : MvPowerSeries (Fin d) A) (i : Fin d) : MvPowerSeries (Fin d) A :=
  fun β => if ∀ k, k < i → β k = 0 then coeff (β + Finsupp.single i 1) f else 0

theorem constantCoeff_divLeadingVariable (f : MvPowerSeries (Fin d) A) (i : Fin d) :
    constantCoeff (divLeadingVariable f i) = coeff (Finsupp.single i 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change (if ∀ k, k < i → (0 : Fin d →₀ ℕ) k = 0 then coeff ((0 : Fin d →₀ ℕ) + Finsupp.single i 1) f else 0) = _
  rw [if_pos (by intro k _; rfl), zero_add]

theorem coeff_X_mul (g : MvPowerSeries (Fin d) A) (i : Fin d) (α : Fin d →₀ ℕ) :
    coeff α (X i * g) = if Finsupp.single i 1 ≤ α then coeff (α - Finsupp.single i 1) g else 0 := by
  classical
  rw [X, coeff_monomial_mul, one_mul]

theorem eq_C_constantCoeff_add_sum_X_mul_divLeadingVariable (f : MvPowerSeries (Fin d) A) :
    f = C (constantCoeff f) + ∑ i, X i * divLeadingVariable f i := by
  classical
  ext α
  rw [map_add, map_sum, coeff_C]
  simp only [coeff_X_mul]
  by_cases hα : α = 0
  · subst hα
    rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply]
    have : ∀ i : Fin d, ¬ Finsupp.single i 1 ≤ (0 : Fin d →₀ ℕ) := fun i h => by
      have := h i; simp at this
    simp [this]
  · rw [if_neg hα, zero_add]
    have hne : (Finset.univ.filter fun k => α k ≠ 0).Nonempty := by
      by_contra h
      apply hα; ext k
      by_contra hk
      exact h ⟨k, by simpa using hk⟩
    set i₀ := (Finset.univ.filter fun k => α k ≠ 0).min' hne with hi₀
    have hi₀m : α i₀ ≠ 0 := by
      have := Finset.min'_mem _ hne; simpa using this
    have hmin : ∀ k, α k ≠ 0 → i₀ ≤ k := fun k hk => Finset.min'_le _ _ (by simpa using hk)
    have hle : ∀ i, Finsupp.single i 1 ≤ α ↔ α i ≠ 0 := by
      intro i
      constructor
      · intro h; have := h i; simp at this; omega
      · intro h k
        by_cases hk : k = i
        · subst hk; simp; omega
        · simp [Ne.symm hk]
    rw [Finset.sum_eq_single i₀]
    · rw [if_pos ((hle i₀).2 hi₀m)]
      change _ = (if ∀ k, k < i₀ → (α - Finsupp.single i₀ 1 : Fin d →₀ ℕ) k = 0 then
        coeff (α - Finsupp.single i₀ 1 + Finsupp.single i₀ 1) f else 0)
      rw [if_pos, tsub_add_cancel_of_le ((hle i₀).2 hi₀m)]
      intro k hk
      have hk' : α k = 0 := by
        by_contra h; exact absurd (hmin k h) (not_le.2 hk)
      simp [hk', hk.ne']
    · intro i _ hi
      split_ifs with h1
      · change (if ∀ k, k < i → (α - Finsupp.single i 1 : Fin d →₀ ℕ) k = 0 then
          coeff (α - Finsupp.single i 1 + Finsupp.single i 1) f else 0) = 0
        rw [if_neg]
        intro h2
        have h3 : i₀ ≤ i := hmin i ((hle i).1 h1)
        have h4 : i₀ < i := lt_of_le_of_ne h3 (Ne.symm hi)
        have := h2 i₀ h4
        simp [h4.ne] at this
        exact hi₀m this
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

theorem mem_span_range_X_of_constantCoeff_eq_zero {f : MvPowerSeries (Fin d) A} (hf : constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (X : Fin d → MvPowerSeries (Fin d) A)) := by
  rw [eq_C_constantCoeff_add_sum_X_mul_divLeadingVariable f, hf, map_zero, zero_add]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem mem_span_range_X_sq_of_coeff_eq_zero {f : MvPowerSeries (Fin d) A} (hf : constantCoeff f = 0)
    (h1 : ∀ i, coeff (Finsupp.single i 1) f = 0) :
    f ∈ Ideal.span (Set.range (X : Fin d → MvPowerSeries (Fin d) A)) ^ 2 := by
  rw [eq_C_constantCoeff_add_sum_X_mul_divLeadingVariable f, hf, map_zero, zero_add, pow_two]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (mem_span_range_X_of_constantCoeff_eq_zero ?_)
  rw [constantCoeff_divLeadingVariable, h1]

theorem mem_span_C_of_forall_coeff_mem {ξ : A} {f : MvPowerSeries (Fin d) A} (hf : ∀ α, coeff α f ∈ Ideal.span {ξ}) :
    f ∈ Ideal.span {C ξ} := by
  have hf' := fun α => Ideal.mem_span_singleton'.1 (hf α)
  obtain ⟨q, hq⟩ : ∃ q : MvPowerSeries (Fin d) A, ∀ α, coeff α q * ξ = coeff α f :=
    ⟨fun α => (hf' α).choose, fun α => (hf' α).choose_spec⟩
  refine Ideal.mem_span_singleton'.2 ⟨q, ?_⟩
  ext α
  rw [coeff_mul_C]
  exact hq α

end

section
variable {Λ : Type u} [CommRing Λ] {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (D : Fin (e + m) → Derivation ℤ Λ Λ)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem coeff_single_one_eq_derivation_of_isPolydiscMap (hF : IsPBasisPair p (Fin.append s t)) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.IsDualToCoordinates s t D) (jT : Λ →+* WittVector p O)
    (G : Λ →+* MvPowerSeries (Fin (e + m)) (WittVector p O)) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.IsPolydiscMap (Fin.append s t) jT G)
    (k : Fin (e + m)) (a : Λ) : coeff (Finsupp.single k 1) (G a) = jT (D k a) := by
  classical
  let δ : Λ →+ WittVector p O :=
    { toFun := fun a => coeff (Finsupp.single k 1) (G a) - jT (D k a)
      map_zero' := by simp
      map_add' := fun a b => by simp only [map_add]; ring }
  have hδ : ∀ a, δ a = coeff (Finsupp.single k 1) (G a) - jT (D k a) := fun a => rfl
  have hmul : ∀ a b, δ (a * b) = jT a • δ b + jT b • δ a := by
    intro a b
    simp only [hδ, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.coeff_single_one_mul, hG.1, Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hc : ∀ i, δ (Fin.append s t i) = 0 := by
    intro i
    rw [hδ, hG.2 i, hD k i]
    have hne : Finsupp.single k 1 ≠ (0 : Fin (e + m) →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
    rw [map_add, coeff_C, if_neg hne, zero_add, coeff_X]
    by_cases hik : i = k
    · subst hik; simp
    · have : Finsupp.single k 1 ≠ Finsupp.single i 1 := fun h => hik ((Finsupp.single_left_inj one_ne_zero).1 h).symm
      simp [this, Ne.symm hik]
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.map_eq_zero_of_map_pBasis_eq_zero p (Fact.out : p.Prime).pos jT δ hmul (Fin.append s t)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.exists_sum_pow_mul_monomial_add_mul_of_isPAdicPBasisPair p _ hF) hc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.UniformCokernelBound.wittVector_iInf_pow_smul_eq_bot a
  rw [hδ, sub_eq_zero] at h
  exact h

theorem eq_zero_of_forall_mem_span_p_pow (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : UntiltRing V ξ)
    (hx : ∀ k : ℕ, x ∈ Ideal.span {(p : UntiltRing V ξ)} ^ k) : x = 0 := by
  obtain ⟨-, hmul, -, -, hzero, hle1, hcong, -, -, hunit, hp1⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hpow : ∀ j : ℕ, untiltNorm V ξ ((p : WittVector p O) ^ j) = untiltNorm V ξ (p : WittVector p O) ^ j := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero]; exact hunit 1 isUnit_one
    | succ j ih => rw [pow_succ, hmul, ih, pow_succ]
  have hb : ∀ k : ℕ, untiltNorm V ξ y ≤ untiltNorm V ξ (p : WittVector p O) ^ k := by
    intro k
    have h := hx k
    rw [Ideal.span_singleton_pow, ← map_natCast (Ideal.Quotient.mk (Ideal.span {ξ})), ← map_pow,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.mk_mem_span_mk_iff] at h
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
    have h1 : untiltNorm V ξ y = untiltNorm V ξ (a * (p : WittVector p O) ^ k) := hcong _ _ (by
      rw [← hab, show a * (p : WittVector p O) ^ k + b * ξ - a * (p : WittVector p O) ^ k = b * ξ by ring]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ξ))
    rw [h1, hmul, hpow]
    calc untiltNorm V ξ a * untiltNorm V ξ (p : WittVector p O) ^ k ≤ 1 * untiltNorm V ξ (p : WittVector p O) ^ k :=
          mul_le_mul_of_nonneg_right (hle1 a) bot_le
      _ = _ := one_mul _
  have h0 : untiltNorm V ξ y = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hp1
    exact absurd (hb k) (not_le.2 hk)
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hzero y).1 h0)

theorem sup_sq_le_sup_sq {R : Type*} [CommRing R] (A B : Ideal R) : (A ⊔ B) ^ 2 ≤ A ⊔ B ^ 2 := by
  rw [pow_two, pow_two, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
  · exact le_sup_of_le_left (Ideal.mul_le_right (I := A) (J := A))
  · exact le_sup_of_le_left (Ideal.mul_le_left (I := A) (J := B))
  · exact le_sup_of_le_left (Ideal.mul_le_right (I := B) (J := A))
  · exact le_sup_right

end

section
variable {Λ : Type u} [CommRing Λ] {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (D : Fin (e + m) → Derivation ℤ Λ Λ)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem taylor_first_order_mem_span_C_sup_sq (hF : IsPBasisPair p (Fin.append s t)) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.IsDualToCoordinates s t D) (V : PerfectCompleteValuation p O)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {n : ℕ} (jT : Λ →+* WittVector p O)
    (f : Λ →+* MvPowerSeries (Fin n) (WittVector p O))
    (h0 : ∀ a, constantCoeff (f a) - jT a ∈ Ideal.span {ξ}) (a : Λ) :
    f a - C (jT a) - ∑ i : Fin (e + m), C (jT (D i a)) * (f (Fin.append s t i) - C (jT (Fin.append s t i))) ∈
      Ideal.span {C ξ} ⊔ Ideal.span (Set.range fun i : Fin (e + m) =>
        f (Fin.append s t i) - C (jT (Fin.append s t i))) ^ 2 := by
  classical
  obtain ⟨G, hG, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.existsUniquePolydiscMap p Λ (e + m) (Fin.append s t) hF O jT
  set x := Fin.append s t with hx
  set c : Fin (e + m) → WittVector p O := fun i => constantCoeff (f (x i)) - jT (x i) with hc
  set eps : Fin (e + m) → MvPowerSeries (Fin n) (WittVector p O) := fun i => f (x i) - C (jT (x i)) with heps
  set ε' : Fin (e + m) → MvPowerSeries (Fin n) (WittVector p O) := fun i => eps i - C (c i) with hε'
  have hε0 : ∀ i, constantCoeff (ε' i) = 0 := fun i => by
    simp only [hε', heps, hc, map_sub, constantCoeff_C]; ring
  have ha : HasSubst ε' := hasSubst_of_constantCoeff_zero hε0
  set σ := substAlgHom (R := WittVector p O) ha with hσ
  have hσC : ∀ r, σ (C r) = C r := fun r => by rw [hσ, substAlgHom_apply, subst_C]
  have hσX : ∀ i, σ (X i) = ε' i := fun i => by rw [hσ, substAlgHom_X]
  have hcc : ∀ a, constantCoeff (σ (G a)) = jT a := by
    intro a
    have e1 : G a = C (jT a) + (G a - C (jT a)) := by ring
    have e2 : constantCoeff (G a - C (jT a)) = 0 := by rw [map_sub, hG.1, constantCoeff_C, sub_self]
    rw [e1, map_add, hσC, map_add, constantCoeff_C, hσ, substAlgHom_apply,
      constantCoeff_subst_eq_zero ha hε0 e2, add_zero]
  have hGx : ∀ i, σ (G (x i)) = f (x i) - C (c i) := by
    intro i
    rw [hG.2 i, map_add, hσC, hσX]
    simp only [hε', heps]; ring
  set mk := Ideal.Quotient.mk (Ideal.span {ξ}) with hmk
  set πm : MvPowerSeries (Fin n) (WittVector p O) →+* MvPowerSeries (Fin n) (UntiltRing V ξ) := MvPowerSeries.map mk with hπm
  haveI hH := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isHausdorff_span_C_sup_ker_constantCoeff (σ := Fin n) (p : UntiltRing V ξ) (eq_zero_of_forall_mem_span_p_pow V hξ)
  have hN : ((p : ℕ) : MvPowerSeries (Fin n) (UntiltRing V ξ)) ^ 1 ∈
      Ideal.span {C (p : UntiltRing V ξ)} ⊔ RingHom.ker (constantCoeff (σ := Fin n) (R := UntiltRing V ξ)) := by
    rw [pow_one, ← map_natCast (C (σ := Fin n) (R := UntiltRing V ξ))]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hinj := NilpotentLifting.injective_toReductionWithLiftedGenerators (t := x) (NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis hF.2.2) _ hN
    (RingHom.ker (constantCoeff (σ := Fin n) (R := UntiltRing V ξ))) le_sup_right
  have hfh : πm.comp f = πm.comp (σ.toRingHom.comp G) := by
    apply hinj
    refine Subtype.ext (Prod.ext (RingHom.ext fun a => Ideal.Quotient.eq.mpr ?_) (funext fun i => ?_))
    · rw [RingHom.mem_ker, map_sub]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hπm, constantCoeff_map, hcc]
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact h0 a
    · show πm (f (x i)) = πm (σ (G (x i)))
      rw [hGx, map_sub, hπm, map_C, Ideal.Quotient.eq_zero_iff_mem.2 (h0 (x i)), map_zero, sub_zero]
  have hA : f a - σ (G a) ∈ Ideal.span {C ξ} := by
    refine mem_span_C_of_forall_coeff_mem fun α => ?_
    have h1 := congrArg (coeff α) (RingHom.congr_fun hfh a)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hπm, coeff_map] at h1
    rw [map_sub]
    exact Ideal.Quotient.eq.1 h1
  set R0 : MvPowerSeries (Fin (e + m)) (WittVector p O) :=
    G a - C (jT a) - ∑ i, C (jT (D i a)) * X i with hR0
  have hR : R0 ∈ Ideal.span (Set.range (X : Fin (e + m) → MvPowerSeries (Fin (e + m)) (WittVector p O))) ^ 2 := by
    refine mem_span_range_X_sq_of_coeff_eq_zero ?_ fun k => ?_
    · simp only [hR0, map_sub, map_sum, map_mul, hG.1, constantCoeff_C, constantCoeff_X, mul_zero,
        Finset.sum_const_zero, sub_self, sub_zero]
    · have hne : Finsupp.single k 1 ≠ (0 : Fin (e + m) →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
      rw [hR0, map_sub, map_sub, map_sum, coeff_single_one_eq_derivation_of_isPolydiscMap s t D hF hD jT G hG k a, coeff_C, if_neg hne, sub_zero]
      simp only [coeff_C_mul, coeff_X]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        have : Finsupp.single k 1 ≠ Finsupp.single i 1 := fun h =>
          hik ((Finsupp.single_left_inj one_ne_zero).1 h).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ k) h
  have hσR : σ R0 ∈ Ideal.span (Set.range ε') ^ 2 := by
    have := Ideal.mem_map_of_mem σ hR
    rwa [Ideal.map_pow, Ideal.map_span, ← Set.range_comp,
      show (⇑σ ∘ (X : Fin (e + m) → MvPowerSeries (Fin (e + m)) (WittVector p O))) = ε' from funext hσX] at this
  have hσG : σ (G a) = C (jT a) + ∑ i, C (jT (D i a)) * ε' i + σ R0 := by
    have e1 : G a = C (jT a) + ∑ i, C (jT (D i a)) * X i + R0 := by rw [hR0]; ring
    rw [e1, map_add, map_add, hσC, map_sum]
    simp only [map_mul, hσC, hσX]
  have hsum : ∑ i, C (jT (D i a)) * ε' i = ∑ i, C (jT (D i a)) * eps i - ∑ i, C (jT (D i a)) * C (c i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hε']; ring
  have key : f a - C (jT a) - ∑ i, C (jT (D i a)) * eps i =
      (f a - σ (G a)) + σ R0 - ∑ i, C (jT (D i a)) * C (c i) := by
    rw [hσG, hsum]; ring
  change f a - C (jT a) - ∑ i, C (jT (D i a)) * eps i ∈ Ideal.span {C ξ} ⊔ Ideal.span (Set.range eps) ^ 2
  rw [key]
  have hcξ : ∀ i, (C (c i) : MvPowerSeries (Fin n) (WittVector p O)) ∈ Ideal.span {C ξ} := fun i => by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (h0 (x i))
    exact Ideal.mem_span_singleton'.2 ⟨C q, by rw [show c i = q * ξ from hq.symm, map_mul]⟩
  have hle : Ideal.span (Set.range ε') ≤ Ideal.span {C ξ} ⊔ Ideal.span (Set.range eps) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)) (Ideal.mem_sup_left (hcξ i))
  refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mem_sup_left hA) ?_)
    (Ideal.mem_sup_left (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hcξ i)))
  exact sup_sq_le_sup_sq _ _ (Ideal.pow_right_mono hle 2 hσR)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.WedgeNormLowerBound
