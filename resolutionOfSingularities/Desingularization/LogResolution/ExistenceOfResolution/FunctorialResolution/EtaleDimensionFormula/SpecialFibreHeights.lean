import Desingularization.CommutativeAlgebra.KrullDimAndTrdeg
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.HeightOfQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.TranscendenceDegrees
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GlobalDimensionFormula.GlobalDimensionFormula
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.SpecialFibreHeights
universe u

section

open MvPolynomial

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime : Type u := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p ⧸ Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isMaximal_span_prime_localization : (Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}).IsMaximal := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.maximalIdeal_intLocalizationAtPrime_eq_span]; exact IsLocalRing.maximalIdeal.isMaximal _

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.instFieldResidueFieldAtPrime : Field (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) := Ideal.Quotient.field _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.prime_eq_zero_residueFieldAtPrime : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)})),
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.instCharPResidueFieldAtPrime : CharP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.prime_eq_zero_residueFieldAtPrime p)

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.instAlgebraZModResidueFieldAtPrime : Algebra (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) := ZMod.algebra _ p

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraMap_zmod_residueFieldAtPrime_surjective : Function.Surjective (algebraMap (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p)) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) x
  have hs : IsUnit ((s.1.down : ℤ) : ZMod p) := s.2
  have hcast : ∀ b : ULift.{u} ℤ, Ideal.Quotient.mk (Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)})
      (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) b) =
        algebraMap (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) ((b.down : ℤ) : ZMod p) := by
    intro b
    rw [map_intCast]
    have : algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) b = ((b.down : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by
      conv_lhs => rw [show b = ((b.down : ℤ) : ULift.{u} ℤ) by ext; simp]
      exact map_intCast _ _
    rw [this, map_intCast]
  refine ⟨((a.down : ℤ) : ZMod p) * hs.unit⁻¹, ?_⟩
  have hsne : algebraMap (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) ((s.1.down : ℤ) : ZMod p) ≠ 0 :=
    (map_ne_zero _).2 hs.ne_zero
  rw [map_mul]
  apply mul_right_cancel₀ hsne
  rw [mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, mul_one, ← hcast, ← hcast, ← map_mul,
    IsLocalization.mk'_spec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_residueFieldAtPrime : Algebra.IsAlgebraic (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraMap_zmod_residueFieldAtPrime_surjective p y
  exact isAlgebraic_algebraMap x

set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.height_add_trdeg_eq_card_add_one_of_C_prime_mem {σ : Type} [Fintype σ] (Q : Ideal (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [hQp : Q.IsPrime]
    (hQ : MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∈ Q) :
    ∃ h d : ℕ, Q.height = h ∧ (∀ inst : Algebra (ZMod p) Q.ResidueField, @Algebra.trdeg (ZMod p) _ _ _ inst = d) ∧
      h + d = Fintype.card σ + 1 := by
  set I := Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}
  set r := MvPolynomial.C (σ := σ) ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  have hr : r ≠ 0 := by
    simp only [r, ne_eq, MvPolynomial.C_eq_zero, Nat.cast_eq_zero]
    exact (Fact.out : p.Prime).ne_zero
  have hmap : Ideal.map (MvPolynomial.C : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) I =
      Ideal.span {r} := by
    rw [Ideal.map_span, Set.image_singleton]
  let e1 : MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) ≃+* MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸ Ideal.span {r} :=
    (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) I).toRingEquiv.trans
      (Ideal.quotEquivOfEq hmap)
  set mk := Ideal.Quotient.mk (Ideal.span {r})
  have hker : Ideal.span {r} ≤ Q := by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hQ
  have hQb : (Q.map mk).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hker)
  have hht := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.height_eq_height_map_quotient_add_one hr Q hQ
  set Q1 := (Q.map mk).comap (e1 : MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) →+* _)
  have hQ1 : Q1.IsPrime := Ideal.comap_isPrime _ _
  have hht1 : Q1.height = (Q.map mk).height := RingEquiv.height_comap e1 _
  obtain ⟨h1, d, hh1, hd, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GlobalDimensionFormula.dimension_formula (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p))
    (Fintype.card σ) (by rw [_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, MvPolynomial.trdeg_of_isDomain]; simp)
    Q1 hQ1
  refine ⟨h1 + 1, d, by rw [hht, ← hht1, hh1]; push_cast; rfl, ?_, by omega⟩
  intro inst
  let g : MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) ⧸ Q1 ≃+* MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸ Q :=
    (Ideal.quotientEquiv Q1 (Q.map mk) e1
      (Ideal.map_comap_of_surjective _ e1.surjective _).symm).trans
        (DoubleQuot.quotQuotEquivQuotOfLE hker)
  have : IsDomain (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) ⧸ Q1) := Ideal.Quotient.isDomain Q1
  let F := FractionRing (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) ⧸ Q1)
  let gF : F ≃+* Q.ResidueField := IsFractionRing.ringEquivOfRingEquiv g
  have : FaithfulSMul (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p)).injective
  have : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) F).injective
  have : Algebra.IsAlgebraic (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_residueFieldAtPrime p
  have e2 := trdeg_add_eq (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p) (A := F)
  rw [trdeg_eq_zero (R := ZMod p) (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.ResidueFieldAtPrime.{u} p), zero_add, hd] at e2
  have e3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_zmod_eq_of_isAlgebraic p (L := F) (L' := Q.ResidueField) (gF : F →+* Q.ResidueField)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_of_ringEquiv gF)
  rw [Cardinal.lift_id, Cardinal.lift_id] at e3
  rw [← e3, e2]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.SpecialFibreHeights
