import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.TaylorAlgebra
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.InductiveDerivationBound
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.IteratedApproximation
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.NewtonDataOfGenerators
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open MvPowerSeries Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

variable {k L O V : Type*} [Field k] [Field L] [Algebra k L] [CommRing O] [CommRing V]
  [Algebra O k] [Algebra V L] [Algebra O L] [IsScalarTower O k L] [Algebra O V] [IsScalarTower O V L]
  {v : Valuation L ℝ≥0} {n : ℕ} {t : Fin n → L} {E : ℝ≥0}
  {d : Fin n → Derivation k L L} {τ : Fin n → V}
  [Algebra (Algebra.adjoin O (Set.range τ)) (MvPowerSeries (Fin n) L)]

structure KernelBoundData (v : Valuation L ℝ≥0) (E : ℝ≥0) {ι : Type*}
    (I : Ideal (MvPolynomial ι (Algebra.adjoin O (Set.range τ)))) (D : ℕ)
    (g : MvPolynomial ι (Algebra.adjoin O (Set.range τ)) →ₐ[Algebra.adjoin O (Set.range τ)]
      MvPowerSeries (Fin n) L) : Prop where
  ker : ∀ h ∈ I, g h ∈ orderIdeal (Fin n) L D
  bd : ∀ x, IsBounded v (weight E) D (g (MvPolynomial.X x))
  top : ∀ x (J : Fin n →₀ ℕ), D < J.degree → coeff J (g (MvPolynomial.X x)) = 0

theorem KernelBoundData.succ (T : TaylorAlgebra O τ t) (hE : 1 ≤ E) (hO : ∀ r : O, v (algebraMap O L r) ≤ 1)
    (ht : ∀ i, v (t i) ≤ 1) {ϖ : O} (hϖ : 1 ≤ E ^ 3 * v (algebraMap O L ϖ)) {ι : Type*}
    {I : Ideal (MvPolynomial ι (Algebra.adjoin O (Set.range τ)))}
    {hh : ι → MvPolynomial ι (Algebra.adjoin O (Set.range τ))}
    (N : NewtonIterationData I (algebraMap O _ ϖ) hh) {D : ℕ} (hD : 1 ≤ D)
    {g : MvPolynomial ι (Algebra.adjoin O (Set.range τ)) →ₐ[Algebra.adjoin O (Set.range τ)]
      MvPowerSeries (Fin n) L} (S : KernelBoundData v E I D g) :
    ∃ g', KernelBoundData v E I (D + 1) g' ∧
      ∀ x, g' (MvPolynomial.X x) - g (MvPolynomial.X x) ∈ orderIdeal (Fin n) L D := by
  have hw0 : algebraMap O L ϖ ≠ 0 := fun h => by simp [h] at hϖ
  have hvw : (v (algebraMap O L ϖ))⁻¹ ≤ E ^ 3 :=
    (inv_le_iff_one_le_mul₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hw0))).2 hϖ
  have hW0 := weight_zero hE (D := D + 1) (by omega)
  have hX : ∀ x, IsBounded v (weightAtZero E (D + 1)) (D + 1) (g (MvPolynomial.X x)) := fun x J hJ => by
    by_cases h : J.degree = D + 1
    · rw [S.top x J (by omega), map_zero]; exact zero_le
    · rw [weightAtZero, if_neg h]; exact S.bd x J (by omega)
  have hall : ∀ p, IsBounded v (weightAtZero E (D + 1)) (D + 1) (g p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C b => rw [← MvPolynomial.algebraMap_eq, g.commutes]; exact T.bounded hW0 hO ht b
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p x hp => rw [map_mul]; exact hp.mul hW0 (hX x)
  let c : ι → MvPowerSeries (Fin n) L := fun x J =>
    if J.degree = D + 1 then (algebraMap O L ϖ)⁻¹ * coeff J (g (hh x)) else 0
  have hcoef : ∀ x J, coeff J (c x) =
    if J.degree = D + 1 then (algebraMap O L ϖ)⁻¹ * coeff J (g (hh x)) else 0 := fun _ _ => rfl
  have hc : ∀ x, c x ∈ orderIdeal (Fin n) L D := fun x J hJ => by
    rw [hcoef, if_neg (by omega)]
  refine ⟨MvPolynomial.aeval (fun x => g (MvPolynomial.X x) - c x), ⟨fun h hI => ?_, fun x J hJ => ?_,
    fun x J hJ => ?_⟩, fun x => ?_⟩
  · refine isUnit_succ N (C (algebraMap O L ϖ)⁻¹) (by
      rw [T.const, ← map_mul, inv_mul_cancel₀ hw0, map_one]) _ _ (orderIdeal_sq D) g S.ker c hc
      (fun x J hJ => ?_) hI
    rw [T.const, map_sub, coeff_C_mul, hcoef]
    split_ifs with h
    · rw [mul_inv_cancel_left₀ hw0, sub_self]
    · rw [mul_zero, zero_sub, S.ker _ (N.mem x) J (by omega), neg_zero]
  · rw [MvPolynomial.aeval_X, map_sub]
    refine v.map_sub_le ?_ ?_
    · by_cases h : J.degree = D + 1
      · rw [S.top x J (by omega), map_zero]; exact zero_le
      · exact S.bd x J (by omega)
    · rw [hcoef]
      split_ifs with h
      · have h1 := hall (hh x) J hJ
        rw [weightAtZero, if_pos h] at h1
        rw [map_mul, map_inv₀, h, weight, if_neg (by omega)]
        calc (v (algebraMap O L ϖ))⁻¹ * v (coeff J (g (hh x)))
            ≤ E ^ 3 * E ^ (4 * (D + 1) - 6) := mul_le_mul' hvw h1
          _ = E ^ (4 * (D + 1) - 3) := by rw [← pow_add]; congr 1; omega
      · rw [map_zero]; exact zero_le
  · rw [MvPolynomial.aeval_X, map_sub, S.top x J (by omega), hcoef, if_neg (by omega), sub_zero]
  · rw [MvPolynomial.aeval_X, sub_sub_cancel_left]
    exact neg_mem (hc x)

theorem induction_one (T : TaylorAlgebra O τ t) (G : AdmissibleAlgebraData v t E d) (hτ : ∀ i, algebraMap V L (τ i) = t i)
    (hV : ∀ x : V, v (algebraMap V L x) ≤ 1) :
    KernelBoundData v E (RingHom.ker (MvPolynomial.aeval
      (Algebra.Generators.self (Algebra.adjoin O (Set.range τ)) V).val :
        MvPolynomial V (Algebra.adjoin O (Set.range τ)) →ₐ[Algebra.adjoin O (Set.range τ)] V)) 1
      (MvPolynomial.aeval (fun x : V => firstOrderTaylorMap d (algebraMap V L x))) where
  ker := fun h hI => by
    have key : ∀ p : MvPolynomial V (Algebra.adjoin O (Set.range τ)),
        MvPolynomial.aeval (fun x : V => firstOrderTaylorMap d (algebraMap V L x)) p -
          firstOrderTaylorMap d (algebraMap V L (MvPolynomial.aeval
            (Algebra.Generators.self (Algebra.adjoin O (Set.range τ)) V).val p)) ∈
          orderIdeal (Fin n) L 1 := fun p => by
      induction p using MvPolynomial.induction_on with
      | C b => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; exact T.congr G hτ b
      | add p q hp hq => rw [map_add, map_add, map_add]; exact congr_add hp hq
      | mul_X p x hp =>
        rw [map_mul, map_mul, map_mul]
        refine congr_mul hp ?_
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Algebra.Generators.self_val, id, sub_self]
        exact Ideal.zero_mem _
    have := key h
    rw [RingHom.mem_ker.1 hI, map_zero] at this
    have h0 : firstOrderTaylorMap d (0 : L) = 0 := by simp [firstOrderTaylorMap, linearPart]
    rwa [h0, sub_zero] at this
  bd := fun x => by rw [MvPolynomial.aeval_X]; exact G.taylor_bounded (hV x) 1
  top := fun x J hJ => by rw [MvPolynomial.aeval_X]; exact coeff_taylor_top _ hJ

theorem exists_theta (T : TaylorAlgebra O τ t) (G : AdmissibleAlgebraData v t E d)
    (hτ : ∀ i, algebraMap V L (τ i) = t i) (hV : ∀ x : V, v (algebraMap V L x) ≤ 1)
    (hO : ∀ r : O, v (algebraMap O L r) ≤ 1) {ϖ : O} (hϖ : 1 ≤ E ^ 3 * v (algebraMap O L ϖ))
    (hH : Subsingleton (Algebra.H1Cotangent (Algebra.adjoin O (Set.range τ)) V))
    (hΩ : ∀ x : Ω[V⁄Algebra.adjoin O (Set.range τ)],
      (algebraMap O (Algebra.adjoin O (Set.range τ)) ϖ) • x = 0) :
    ∃ θ : V →ₐ[Algebra.adjoin O (Set.range τ)] MvPowerSeries (Fin n) L,
      (∀ x, coeff 0 (θ x) = algebraMap V L x) ∧
      ∀ x (J : Fin n →₀ ℕ), v (coeff J (θ x)) ≤ weight E J.degree := by
  obtain ⟨hh, N⟩ := newtonData_of_generators
    (Algebra.Generators.self (Algebra.adjoin O (Set.range τ)) V) _ hH hΩ
  obtain ⟨s, hs0, hs⟩ := exists_approximating_seq (fun m g => KernelBoundData v E _ (m + 1) g)
    (fun m g g' => ∀ x, g' (MvPolynomial.X x) - g (MvPolynomial.X x) ∈ orderIdeal (Fin n) L (m + 1))
    _ (induction_one T G hτ hV)
    (fun m g hg => KernelBoundData.succ T G.one_le hO G.le_one hϖ N (by omega) hg)
  have mono : ∀ m m', m ≤ m' → ∀ x,
      s m' (MvPolynomial.X x) - s m (MvPolynomial.X x) ∈ orderIdeal (Fin n) L (m + 1) := by
    intro m m' hm x
    induction m', hm using Nat.le_induction with
    | base => rw [sub_self]; exact Ideal.zero_mem _
    | succ m' hm ih =>
      have := Ideal.add_mem _ (orderIdeal_antitone (by omega) ((hs m').2 x)) ih
      simpa using this
  let lim : V → MvPowerSeries (Fin n) L := fun x J => coeff J (s J.degree (MvPolynomial.X x))
  have hcoef : ∀ x J, coeff J (lim x) = coeff J (s J.degree (MvPolynomial.X x)) := fun _ _ => rfl
  have hlim : ∀ m x, lim x - s m (MvPolynomial.X x) ∈ orderIdeal (Fin n) L m := fun m x J hJ => by
    have := mono J.degree m hJ x J (by omega)
    rw [map_sub, sub_eq_zero] at this
    rw [map_sub, hcoef, this, sub_self]
  have hG : ∀ m p, MvPolynomial.aeval lim p - s m p ∈ orderIdeal (Fin n) L m := fun m p =>
    eq_of_apply_X_eq _ (s m) (MvPolynomial.aeval lim)
      (fun x => by rw [MvPolynomial.aeval_X]; exact hlim m x) p
  have hφs : Function.Surjective (MvPolynomial.aeval
      (Algebra.Generators.self (Algebra.adjoin O (Set.range τ)) V).val :
        MvPolynomial V (Algebra.adjoin O (Set.range τ)) →ₐ[Algebra.adjoin O (Set.range τ)] V) :=
    fun x => ⟨MvPolynomial.X x, by simp⟩
  have hker : RingHom.ker (MvPolynomial.aeval
      (Algebra.Generators.self (Algebra.adjoin O (Set.range τ)) V).val :
        MvPolynomial V (Algebra.adjoin O (Set.range τ)) →ₐ[Algebra.adjoin O (Set.range τ)] V).toRingHom
      ≤ RingHom.ker (MvPolynomial.aeval lim : MvPolynomial V (Algebra.adjoin O (Set.range τ))
        →ₐ[Algebra.adjoin O (Set.range τ)] MvPowerSeries (Fin n) L).toRingHom := fun h hI => by
    refine RingHom.mem_ker.2 (eq_zero_of_forall_mem_orderIdeal (fun m => ?_))
    have := Ideal.add_mem _ (hG m h) (orderIdeal_antitone (Nat.le_succ m)
      ((hs m).1.ker h (RingHom.mem_ker.2 (RingHom.mem_ker.1 hI))))
    simpa using this
  have hθ : ∀ x, AlgHom.liftOfSurjective _ hφs _ hker x = lim x := fun x => by
    have := AlgHom.liftOfSurjective_apply _ hφs _ hker (MvPolynomial.X x)
    rwa [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at this
  refine ⟨AlgHom.liftOfSurjective _ hφs _ hker, fun x => ?_, fun x J => ?_⟩
  · rw [hθ, hcoef, map_zero, hs0, MvPolynomial.aeval_X, coeff_zero_taylor]
  · rw [hθ, hcoef]
    exact (hs J.degree).1.bd x J (by omega)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
