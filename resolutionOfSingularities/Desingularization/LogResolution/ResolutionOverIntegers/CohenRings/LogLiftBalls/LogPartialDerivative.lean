import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallJacobianProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogJacobianMatrix

open MvPowerSeries TrivSqZeroExt Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u w

theorem coeff_single_one_mul {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (F K : MvPowerSeries (Fin n) R) :
    coeff (Finsupp.single i 1) (F * K) =
      constantCoeff F * coeff (Finsupp.single i 1) K +
        coeff (Finsupp.single i 1) F * constantCoeff K := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S]

noncomputable def partialDeriv (C : StrictLogChart p n S) (l : Fin n) (s : S) : S := C.partialDerivation (Fact.out : p.Prime) l s

theorem partialDeriv_add (C : StrictLogChart p n S) (l : Fin n) (x y : S) :
    partialDeriv C l (x + y) = partialDeriv C l x + partialDeriv C l y := by
  simp [partialDeriv, map_add]

theorem partialDeriv_mul (C : StrictLogChart p n S) (l : Fin n) (x y : S) :
    partialDeriv C l (x * y) = x * partialDeriv C l y + y * partialDeriv C l x := by
  simp only [partialDeriv, Derivation.leibniz, smul_eq_mul]

theorem partialDeriv_one (C : StrictLogChart p n S) (l : Fin n) : partialDeriv C l 1 = 0 := by
  simp [partialDeriv]

theorem partialDeriv_coord (C : StrictLogChart p n S) (l m : Fin n) : partialDeriv C l (C.coord m) = if m = l then 1 else 0 :=
  C.partialDerivation_coord _ l m

theorem partialDeriv_pow (C : StrictLogChart p n S) (l : Fin n) (x : S) (k : ℕ) :
    partialDeriv C l (x ^ k) = k * x ^ (k - 1) * partialDeriv C l x := by
  simp only [partialDeriv, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
  ring

theorem logFactor_mul_partialDeriv_coord_pow (C : StrictLogChart p n S) (l m : Fin n) (k : ℕ) (hk : m ∉ C.xs → k = 0) :
    C.logFactor l * partialDeriv C l (C.coord m ^ k) = (if m = l then (k : S) else 0) * C.coord m ^ k := by
  rw [partialDeriv_pow, partialDeriv_coord]
  by_cases hml : m = l
  · subst hml
    simp only [if_true, mul_one]
    unfold StrictLogChart.logFactor
    split_ifs with hx
    · rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        ring
    · rw [hk hx]
      simp
  · simp [hml]

theorem logFactor_mul_partialDeriv_finset_prod (C : StrictLogChart p n S) (l : Fin n) (a : Fin n → ℕ) (ha : ∀ m, m ∉ C.xs → a m = 0)
    (s : Finset (Fin n)) :
    C.logFactor l * partialDeriv C l (∏ m ∈ s, C.coord m ^ a m) =
      (if l ∈ s then (a l : S) else 0) * ∏ m ∈ s, C.coord m ^ a m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialDeriv_one]
  | insert m s hm ih =>
    have e2 := logFactor_mul_partialDeriv_coord_pow C l m (a m) (ha m)
    rw [Finset.prod_insert hm, partialDeriv_mul]
    by_cases hml : m = l
    · subst hml
      simp only [hm, if_false, zero_mul, if_true] at ih e2
      simp only [Finset.mem_insert_self, if_true]
      linear_combination (C.coord m ^ a m) * ih + (∏ x ∈ s, C.coord x ^ a x) * e2
    · simp only [hml, if_false, zero_mul] at e2
      have hl : (l ∈ insert m s) ↔ l ∈ s := by
        simp [Finset.mem_insert, Ne.symm hml]
      simp only [hl]
      linear_combination (C.coord m ^ a m) * ih + (∏ x ∈ s, C.coord x ^ a x) * e2

theorem logFactor_mul_partialDeriv_prod (C : StrictLogChart p n S) (l : Fin n) (a : Fin n → ℕ) (ha : ∀ m, m ∉ C.xs → a m = 0) :
    C.logFactor l * partialDeriv C l (∏ m, C.coord m ^ a m) = (a l : S) * ∏ m, C.coord m ^ a m := by
  rw [logFactor_mul_partialDeriv_finset_prod C l a ha]
  simp

noncomputable def dualNumberMapOfLinearCoeff {R : Type*} [CommRing R] (l : Fin n) :
    MvPowerSeries (Fin n) R →+* TrivSqZeroExt R R where
  toFun f := inl (constantCoeff f) + inr (coeff (Finsupp.single l 1) f)
  map_one' := by
    ext
    · simp
    · simp [coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [coeff_single_one_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, mul_comm]
  map_zero' := by
    ext <;> simp
  map_add' f g := by
    ext <;> simp

noncomputable def dualNumberMapOfDerivative {R : Type*} [CommRing R] (C : StrictLogChart p n S) (l : Fin n) (j : S →+* R) :
    S →+* TrivSqZeroExt R R where
  toFun s := inl (j s) + inr (j (C.logFactor l * partialDeriv C l s))
  map_one' := by
    ext
    · simp
    · simp [partialDeriv_one]
  map_mul' x y := by
    ext
    · simp
    · simp [partialDeriv_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop]
      ring
  map_zero' := by
    ext
    · simp
    · have : partialDeriv C l 0 = 0 := by
        have h := partialDeriv_add C l 0 0
        simp only [add_zero] at h
        linear_combination -h
      simp [this]
  map_add' x y := by
    ext
    · simp
    · simp [partialDeriv_add, mul_add]

theorem coeff_single_eq_logFactor_mul_partialDeriv {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (C : StrictLogChart p n S)
    (j : S →+* WittVector p O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hJ0 : ∀ s, constantCoeff (J s) = j s)
    (hJt : ∀ i, J (C.coord i) = algebraMap (WittVector p O) _ (j (C.coord i)) +
      algebraMap (WittVector p O) _ (j (C.logFactor i)) * X i)
    (l : Fin n) (s : S) :
    coeff (Finsupp.single l 1) (J s) = j (C.logFactor l * partialDeriv C l s) := by
  classical
  let G := dualNumberMapOfDerivative C l j
  have ht : ∀ m, ((dualNumberMapOfLinearCoeff l).comp J) (C.coord m) = G (C.coord m) := by
    intro m
    change dualNumberMapOfLinearCoeff l (J (C.coord m)) = G (C.coord m)
    rw [hJt m]
    ext
    · simp [dualNumberMapOfLinearCoeff, G, dualNumberMapOfDerivative, ← MvPowerSeries.c_eq_algebraMap]
    · by_cases hml : m = l
      · subst hml
        simp [dualNumberMapOfLinearCoeff, G, dualNumberMapOfDerivative, ← MvPowerSeries.c_eq_algebraMap, coeff_X, partialDeriv_coord, coeff_C]
      · have h1 : Finsupp.single l 1 ≠ Finsupp.single m (1 : ℕ) := by
          intro h
          exact hml (Finsupp.single_left_injective one_ne_zero h).symm
        simp [dualNumberMapOfLinearCoeff, G, dualNumberMapOfDerivative, ← MvPowerSeries.c_eq_algebraMap, coeff_X, partialDeriv_coord, hml, h1, coeff_C]
  haveI : IsHausdorff (DerivationOfLift.extendedIdealSupEpsilon (Ideal.span {(p : WittVector p O)})) (TrivSqZeroExt (WittVector p O) (WittVector p O)) :=
    (DerivationOfLift.isAdicComplete_extendedIdealSupEpsilon _ (WittVector.isAdicCompleteIdealSpanP (p := p) (k := O))).toIsHausdorff
  have hp1 : ((p : ℕ) : TrivSqZeroExt (WittVector p O) (WittVector p O)) ^ 1 ∈
      DerivationOfLift.extendedIdealSupEpsilon (Ideal.span {(p : WittVector p O)}) := by
    rw [pow_one]
    exact DerivationOfLift.mem_extendedIdealSupEpsilon.2 (by simpa using Ideal.mem_span_singleton_self (p : WittVector p O))
  have hinj := NilpotentLifting.injective_toReductionWithLiftedGenerators (t := fun i => C.coord i)
    (NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis (show NilpotentLifting.IsPAdicPBasisPair p (fun i => C.coord i) from C.fpair).2.2) _ hp1
    (DerivationOfLift.epsilonIdeal (WittVector p O)) le_sup_right
  have hg : (dualNumberMapOfLinearCoeff l).comp J = G := by
    apply hinj
    refine Subtype.ext (Prod.ext (RingHom.ext fun s => Ideal.Quotient.eq.mpr ?_) (funext ht))
    apply DerivationOfLift.mem_epsilonIdeal.2
    simp [dualNumberMapOfLinearCoeff, G, dualNumberMapOfDerivative, hJ0]
  have h := congrArg TrivSqZeroExt.snd (RingHom.congr_fun hg s)
  change (dualNumberMapOfLinearCoeff l (J s)).snd = (G s).snd at h
  simpa [dualNumberMapOfLinearCoeff, G, dualNumberMapOfDerivative] using h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogJacobianMatrix
