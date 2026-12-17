import Foliation.AllRanks.Global.FieldCriterion.UnramifiedRigidityDecompositionRing
import Foliation.AllRanks.Global.FieldCriterion.DiscriminantMembership
import Foliation.AllRanks.Global.FieldCriterion.DecompositionGroupSeparatingElement
import Foliation.AllRanks.Global.FieldCriterion.ConjugateRootsFixedField

noncomputable section
universe u
namespace Foliation.AllRanks.Global.FieldCriterion
open Polynomial FieldCriterion

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem aeval_mem_of_le_subalgebra {A B : Subalgebra k E} (hAB : A ≤ B) {x : E} (hx : x ∈ B) (q : A[X]) :
    aeval x q ∈ B := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hAB a.2
  | add p q hp hq => rw [_root_.map_add]; exact B.add_mem hp hq
  | monomial n a h => rw [pow_succ, ← mul_assoc, _root_.map_mul, aeval_X]; exact B.mul_mem h hx

theorem aeval_derivative_minpoly_fractionRing_eq {A : Subalgebra k E} {F : IntermediateField k E} [Algebra A F] [IsScalarTower A F E]
    [IsFractionRing A F] [IsIntegrallyClosed A] {θ : E} (hθ : IsIntegral A θ) :
    aeval θ (derivative (minpoly F θ)) = aeval θ (derivative (minpoly A θ)) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (K := F) hθ, derivative_map, aeval_map_algebraMap]

theorem exists_derivative_minpoly_mul_eq_aeval {A : Subalgebra k E} {F : IntermediateField k E} [Algebra A F] [IsScalarTower A F E]
    [IsFractionRing A F] [IsIntegrallyClosed A] [CharZero F] {θ r : E} (hθ : IsIntegral A θ)
    (hr : IsIntegral A r) (hrK : r ∈ IntermediateField.adjoin F {θ}) :
    ∃ q : A[X], aeval θ (derivative (minpoly A θ)) * r = aeval θ q := by
  have hθF : IsIntegral F θ := hθ.tower_top
  have : FiniteDimensional F (IntermediateField.adjoin F {θ}) := IntermediateField.adjoin.finiteDimensional hθF
  have : Algebra.IsSeparable F (IntermediateField.adjoin F {θ}) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hx : Algebra.adjoin F {IntermediateField.AdjoinSimple.gen F θ} = ⊤ := by
    rw [← IntermediateField.adjoin.powerBasis_gen hθF]
    exact (IntermediateField.adjoin.powerBasis hθF).adjoin_gen_eq_top
  set x := IntermediateField.AdjoinSimple.gen F θ with hxd
  have : IsScalarTower A (IntermediateField.adjoin F {θ}) E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A F (IntermediateField.adjoin F {θ}),
      ← IsScalarTower.algebraMap_apply F (IntermediateField.adjoin F {θ}) E]
    exact IsScalarTower.algebraMap_apply A F E a
  let ι : IntermediateField.adjoin F {θ} →ₐ[A] E := IsScalarTower.toAlgHom A (IntermediateField.adjoin F {θ}) E
  have hι : Function.Injective ι := fun a b hab => (algebraMap (IntermediateField.adjoin F {θ}) E).injective hab
  have hAx : IsIntegral A x := (isIntegral_algHom_iff ι hι).1 (show IsIntegral A (ι x) from hθ)
  have hAy : IsIntegral A (⟨r, hrK⟩ : IntermediateField.adjoin F {θ}) :=
    (isIntegral_algHom_iff ι hι).1 (show IsIntegral A (ι ⟨r, hrK⟩) from hr)
  have hc := derivative_minpoly_mul_mem_adjoin hx hAx hAy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
  obtain ⟨q, hq⟩ := hc
  refine ⟨q, ?_⟩
  have e1 : ι (aeval x q) = aeval θ q := by rw [← aeval_algHom_apply]; rfl
  have e2 : ((aeval x (derivative (minpoly F x)) : IntermediateField.adjoin F {θ}) : E) =
      aeval θ (derivative (minpoly F θ)) := by
    rw [hxd, IntermediateField.minpoly_gen]
    exact (aeval_algHom_apply (IntermediateField.adjoin F {θ}).val _ _).symm
  calc aeval θ (derivative (minpoly A θ)) * r = aeval θ (derivative (minpoly F θ)) * r := by rw [aeval_derivative_minpoly_fractionRing_eq hθ]
    _ = ι (aeval x (derivative (minpoly F x)) * ⟨r, hrK⟩) := by
        rw [_root_.map_mul, ← e2]; rfl
    _ = ι (aeval x q) := congrArg ι hq.symm
    _ = aeval θ q := e1

theorem decompositionRing_isEtale_near_prime : DecompositionRingEtaleLocally k E := by
  intro hk hk0 hE F A hA hAF hFA Ω hfin hnorm P hP hres
  haveI := hfin
  haveI := hnorm
  haveI := hE
  obtain ⟨θ, hθR, hθS, hθD, hθnD⟩ := exists_mem_integralClosureInField_mem_idealSet_separating_decompositionSet hk hE F A hAF Ω P hP hres

  let φ : A →+* F :=
    { toFun := fun a => ⟨a.1, hAF a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  letI : Algebra A F := φ.toAlgebra
  have : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 fun a b h =>
    Subtype.ext (show ((φ a : F) : E) = ((φ b : F) : E) from congrArg Subtype.val h)
  have : IsFractionRing A F := IsFractionRing.of_field A F fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hFA z z.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (by rw [IntermediateField.coe_div]; exact hz)⟩
  have : IsIntegrallyClosed A := (isIntegrallyClosed_iff F).2 fun {x} hx =>
    ⟨⟨x, hA.2 x (hFA x x.2) (hx.map (IsScalarTower.toAlgHom A F E))⟩, rfl⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hθA : IsIntegral A θ := (mem_integralClosureInField.1 hθR).1
  have hθF : IsIntegral F θ := hθA.tower_top
  have hfixD : ∀ σ : E ≃ₐ[F] E, σ θ = θ → σ ∈ decompositionSet F (integralClosureInField A Ω) (Stages.idealSet P) := fun σ h => by
    by_contra hn
    exact hθnD σ hn (by rw [h]; exact hθS)
  have hAR : A ≤ integralClosureInField A Ω := fun a ha =>
    mem_integralClosureInField.2 ⟨isIntegral_algebraMap (x := (⟨a, ha⟩ : A)), Ω.algebraMap_mem ⟨a, hAF ha⟩⟩
  have hARD : A ≤ decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P) := fun a ha =>
    mem_decompositionRing_iff.2 ⟨hAR ha, fun σ _ => algEquiv_apply_eq_self_of_mem_le hAF σ ha⟩
  have hθRD : θ ∈ decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P) := mem_decompositionRing_iff.2 ⟨hθR, hθD⟩
  have h1S : (1 : E) ∉ Stages.idealSet P := by
    simpa using (prod_mem_and_notMem_idealSet (R := integralClosureInField A Ω) hP (∅ : Finset Unit) (fun _ => (0 : E)) (by simp) (by simp)).2
  set h := aeval θ (derivative (minpoly A θ)) with hh
  have hhRD : h ∈ decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P) := aeval_mem_of_le_subalgebra hARD hθRD _
  have hhS : h ∉ Stages.idealSet P := by
    have hT := aeval_derivative_minpoly_mem_of_sub_conj_mem hθF {t | t ∈ integralClosureInField A Ω ∧ t ∉ Stages.idealSet P} ⟨(integralClosureInField A Ω).one_mem, h1S⟩
      (fun a ha b hb => ⟨(integralClosureInField A Ω).mul_mem ha.1 hb.1, mul_not_mem_idealSet_of_isPrime hP ha.1 hb.1 ha.2 hb.2⟩)
      (fun σ hσ => by
        have hσD : σ ∉ decompositionSet F (integralClosureInField A Ω) (Stages.idealSet P) := fun hD => hσ (hθD σ hD)
        have hσS := hθnD σ hσD
        refine ⟨(integralClosureInField A Ω).sub_mem hθR (algEquiv_apply_mem_integralClosureInField hAF σ hθR), fun hmem => hσS ?_⟩
        have := idealSet_sub_mem hθS hmem
        rwa [sub_sub_cancel] at this)
    rw [aeval_derivative_minpoly_fractionRing_eq hθA] at hT
    exact hT.2
  have hh0 : h ≠ 0 := ne_zero_of_not_mem_idealSet hhS
  refine ⟨h, hhRD, hhS, ?_⟩
  have hRDC : decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P) ≤ Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h :=
    fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hinvC : h⁻¹ ∈ Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h :=
    Algebra.subset_adjoin (Or.inr rfl)
  have hAC : A ≤ Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h := hARD.trans hRDC
  have hcond : ∀ r ∈ decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P), ∃ q : A[X], h * r = aeval θ q := by
    intro r hr
    obtain ⟨hrR, hrD⟩ := mem_decompositionRing_iff.1 hr
    have hrK : r ∈ IntermediateField.adjoin F {θ} :=
      mem_adjoin_of_forall_algEquiv_apply_eq (mem_integralClosureInField.1 hrR).1.tower_top (fun σ hσ => hrD σ (hfixD σ hσ))
    exact exists_derivative_minpoly_mul_eq_aeval hθA (mem_integralClosureInField.1 hrR).1 hrK
  have hgenE : ∀ c ∈ Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h,
      ∃ q : A[X], ∃ n : ℕ, c * h ^ n = aeval θ q := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · obtain ⟨q, hq⟩ := hcond y hy
        exact ⟨q, 1, by rw [pow_one, mul_comm, hq]⟩
      · rw [Set.mem_singleton_iff] at hy
        exact ⟨1, 1, by rw [hy, pow_one, inv_mul_cancel₀ hh0, _root_.map_one]⟩
    | algebraMap c =>
      exact ⟨Polynomial.C (algebraMap k A c), 0, by
        rw [pow_zero, mul_one, aeval_C, ← IsScalarTower.algebraMap_apply]⟩
    | add x y _ _ hx hy =>
      obtain ⟨q1, n1, e1⟩ := hx
      obtain ⟨q2, n2, e2⟩ := hy
      refine ⟨q1 * derivative (minpoly A θ) ^ n2 + q2 * derivative (minpoly A θ) ^ n1, n1 + n2, ?_⟩
      rw [_root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_pow, _root_.map_pow, ← hh, ← e1, ← e2]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨q1, n1, e1⟩ := hx
      obtain ⟨q2, n2, e2⟩ := hy
      refine ⟨q1 * q2, n1 + n2, ?_⟩
      rw [_root_.map_mul, ← e1, ← e2]
      ring
  refine ⟨hAC, ?_⟩
  letI : Algebra A (Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h) :=
    (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  let ι : Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h →ₐ[A] E :=
    { ((Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h).val :
        Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h →+* E) with commutes' := fun _ => rfl }
  have hι : Function.Injective ι := Subtype.val_injective
  let x : Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h := ⟨θ, hRDC hθRD⟩
  have key : ∀ q : A[X], ((aeval x q : Stages.awayE (decompositionRing F (integralClosureInField A Ω) (Stages.idealSet P)) h) : E) = aeval θ q :=
    fun q => (aeval_algHom_apply ι x q).symm
  refine etale_of_isUnit_derivative_minpoly ι hι x hθA ?_ ?_
  · show IsUnit (aeval x (derivative (minpoly A θ)))
    refine isUnit_iff_exists_inv.2 ⟨⟨h⁻¹, hinvC⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, key, Subalgebra.coe_one]
    exact mul_inv_cancel₀ hh0
  · intro c
    obtain ⟨q, n, e⟩ := hgenE c c.2
    refine ⟨q, n, Subtype.ext ?_⟩
    show (c : E) * ((aeval x (derivative (minpoly A θ)) ^ n : _) : E) = ((aeval x q : _) : E)
    rw [Subalgebra.coe_pow, key, key]
    exact e

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion

theorem decompositionRingEtaleLocally {k E : Type u} [Field k] [Field E] [Algebra k E] : DecompositionRingEtaleLocally k E :=
  decompositionRing_isEtale_near_prime

end Foliation.AllRanks.Global.FieldCriterion
