import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFinitenessCharZero

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

open Algebra

theorem isNoetherian_integralClosure_of_isAlgebraic (R K : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [Field K] [CharZero K] [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K] [Algebra.EssFiniteType R K] :
    IsNoetherian R (_root_.integralClosure R K) := by
  let := FractionRing.liftAlgebra R K
  have := FractionRing.isScalarTower_liftAlgebra R K
  have : Algebra.IsAlgebraic (FractionRing R) K :=
    Algebra.IsAlgebraic.extendScalars (R := R) (IsFractionRing.injective R (FractionRing R))
  have : Algebra.EssFiniteType (FractionRing R) K := Algebra.EssFiniteType.of_comp R (FractionRing R) K
  have : Module.Finite (FractionRing R) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero (FractionRing R) :=
    ((algebraMap (FractionRing R) K).charZero_iff (algebraMap (FractionRing R) K).injective).2 inferInstance
  exact IsIntegralClosure.isNoetherian R (FractionRing R) K (_root_.integralClosure R K)

theorem fg_integralClosure_of_algebraicIndependent (P K : Type u) [CommRing P] [IsDomain P] [Field K] [Algebra P K] {ι : Type u} (y : ι → K)
    (hy : AlgebraicIndependent P y)
    (hN : IsNoetherian (adjoin P (Set.range y)) (_root_.integralClosure (adjoin P (Set.range y)) K)) :
    (Subalgebra.toSubmodule (_root_.integralClosure P K)).FG := by
  classical
  have hJle : Submodule.span (adjoin P (Set.range y)) ((_root_.integralClosure P K : Subalgebra P K) : Set K) ≤
      Subalgebra.toSubmodule (_root_.integralClosure (adjoin P (Set.range y)) K) := by
    refine Submodule.span_le.2 fun x hx => ?_
    exact IsIntegral.tower_top (R := P) hx
  have : IsNoetherian (adjoin P (Set.range y))
      (Subalgebra.toSubmodule (_root_.integralClosure (adjoin P (Set.range y)) K)) := hN
  have hJ := Submodule.FG.of_le_of_isNoetherian hJle
  obtain ⟨T, hTN, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hJ
  refine ⟨T, le_antisymm (Submodule.span_le.2 hTN) fun x hx => ?_⟩
  have hx' : x ∈ Submodule.span (adjoin P (Set.range y)) (T : Set K) := hT ▸ Submodule.subset_span hx
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hx'
  have hq : ∀ a : K, ∃ q : MvPolynomial ι P, MvPolynomial.aeval y q = (f a : K) := by
    intro a
    have h1 : (f a : K) ∈ (MvPolynomial.aeval y : MvPolynomial ι P →ₐ[P] K).range :=
      (Algebra.adjoin_range_eq_range_aeval P y).le (f a).2
    exact h1
  choose q hq using hq
  let n : K → _root_.integralClosure P K := fun a => if h : a ∈ _root_.integralClosure P K then ⟨a, h⟩ else 0
  have hn : ∀ a ∈ _root_.integralClosure P K, (n a : K) = a := fun a ha => by simp [n, ha]
  have hyN : AlgebraicIndependent (_root_.integralClosure P K) y := hy.integralClosure
  let Q : MvPolynomial ι (_root_.integralClosure P K) :=
    ∑ a ∈ T, MvPolynomial.C (n a) * MvPolynomial.map (algebraMap P (_root_.integralClosure P K)) (q a) - MvPolynomial.C (n x)
  have hQ : MvPolynomial.aeval y Q = 0 := by
    simp only [Q, map_sub, map_sum, map_mul, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_C, hq]
    rw [sub_eq_zero]
    change _ = ((n x : _root_.integralClosure P K) : K)
    rw [hn x hx, ← hf]
    refine Finset.sum_congr rfl fun a ha => ?_
    change ((n a : _root_.integralClosure P K) : K) * _ = _
    rw [hn a (hTN ha), mul_comm]
    rfl
  have hQ0 : Q = 0 := hyN (by rw [hQ, map_zero])
  have h0 := congrArg (fun p => ((MvPolynomial.coeff 0 p : _root_.integralClosure P K) : K)) hQ0
  simp only [Q, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_C,
    if_true, MvPolynomial.coeff_zero_apply, AddSubgroupClass.coe_sub, ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at h0
  rw [sub_eq_zero, hn x hx] at h0
  rw [← h0]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [hn a (hTN ha), mul_comm]
  change algebraMap P K _ * a ∈ _
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ha)

theorem fg_integralClosure_of_uniqueFactorizationMonoid (C P K : Type u) [Field C] [CharZero C] [CommRing P] [IsDomain P] [UniqueFactorizationMonoid P] [IsNoetherianRing P]
    [Field K] [Algebra C P] [Algebra C K] [Algebra P K] [IsScalarTower C P K] [FaithfulSMul P K] [Algebra.EssFiniteType C K] :
    (Subalgebra.toSubmodule (_root_.integralClosure P K)).FG := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis P K
  have hfin : Finite s := by
    rw [← Cardinal.mk_lt_aleph0_iff, hs.cardinalMk_eq_trdeg]
    refine lt_of_le_of_lt ?_ (trdeg_lt_aleph0 C K)
    rw [← trdeg_add_eq C P (A := K)]
    exact self_le_add_left _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have : IsIntegrallyClosed (adjoin P (Set.range ((↑) : s → K))) := IsIntegrallyClosed.of_equiv hs.1.aevalEquiv.toRingEquiv
  have : IsNoetherianRing (adjoin P (Set.range ((↑) : s → K))) := isNoetherianRing_of_ringEquiv _ hs.1.aevalEquiv.toRingEquiv
  have : Algebra.IsAlgebraic (adjoin P (Set.range ((↑) : s → K))) K := hs.isAlgebraic
  have : Algebra.EssFiniteType (adjoin P (Set.range ((↑) : s → K))) K := Algebra.EssFiniteType.of_comp C _ K
  exact fg_integralClosure_of_algebraicIndependent P K _ hs.1 (isNoetherian_integralClosure_of_isAlgebraic _ K)

theorem fg_integralClosure_of_charZero : IntegralClosureFiniteOverCharZeroFields.{u} := by
  intro C _ _ K _ _ A hK hA
  have : Algebra.FiniteType C A := (Subalgebra.fg_iff_finiteType A).1 hA
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg C A
  let _ : Algebra (MvPolynomial (Fin s) C) A := g.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin s) C) K := (A.val.comp g).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin s) C) A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C (MvPolynomial (Fin s) C) K := IsScalarTower.of_algebraMap_eq fun c => ((A.val.comp g).commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin s) C) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).2 (Subtype.val_injective.comp hinj)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) C) A := ⟨hint⟩
  obtain ⟨T, hT⟩ := fg_integralClosure_of_uniqueFactorizationMonoid C (MvPolynomial (Fin s) C) K
  refine ⟨T, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 : x ∈ Subalgebra.toSubmodule (_root_.integralClosure (MvPolynomial (Fin s) C) K) :=
      isIntegral_trans (R := MvPolynomial (Fin s) C) x hx
    rw [← hT] at h1
    exact Submodule.span_subset_span (MvPolynomial (Fin s) C) A _ h1
  · have h2 : Submodule.span A (T : Set K) ≤ Subalgebra.toSubmodule (_root_.integralClosure A K) := by
      refine Submodule.span_le.2 fun t ht => ?_
      have h3 : t ∈ Subalgebra.toSubmodule (_root_.integralClosure (MvPolynomial (Fin s) C) K) := hT ▸ Submodule.subset_span ht
      exact IsIntegral.tower_top (R := MvPolynomial (Fin s) C) h3
    exact h2 hx

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
