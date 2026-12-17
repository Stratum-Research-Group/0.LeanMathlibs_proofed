import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.GenericFibreHeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.HeightOfQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.SpecialFibreHeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.TranscendenceDegrees
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRingHeights
universe u

section

open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (R : ℕ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRing : Type u :=
  MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸
    Ideal.span {MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) - MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.nodeRelation : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) - MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.nodeRelation_ne_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.nodeRelation.{u} p R ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) h
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.nodeRelation, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_zero, zero_sub, map_zero,
    neg_eq_zero, Nat.cast_eq_zero] at this
  exact (Fact.out : p.Prime).ne_zero this

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.instFaithfulSMulIntLocalization : FaithfulSMul ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  ⟨fun {a b} h => by
    have := h 1
    simp only [zsmul_eq_mul, mul_one, Int.cast_inj] at this
    exact this⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraMap_ulift_int (b : ULift.{u} ℤ) :
    algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) b = ((b.down : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by
  conv_lhs => rw [show b = ((b.down : ℤ) : ULift.{u} ℤ) by ext; simp]
  exact map_intCast _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_int_localization : Algebra.IsAlgebraic ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) x
  have hs : ((s.1.down : ℤ) : ZMod p) ≠ 0 := (show IsUnit ((s.1.down : ℤ) : ZMod p) from s.2).ne_zero
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_of_algebraMap_mul_eq (s.1.down : ℤ) (a.down : ℤ) (fun h => hs (by rw [h, Int.cast_zero])) ?_
  rw [eq_intCast, eq_intCast, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraMap_ulift_int, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraMap_ulift_int, IsLocalization.mk'_spec']

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.instIsAlgebraicIntLocalization : @Algebra.IsAlgebraic ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) _ _ (Ring.toIntAlgebra _) := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_int_localization p
  have e : (Ring.toIntAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) = (inferInstance : Algebra ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) := Subsingleton.elim _ _
  rw [e]; exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.irreducible_prime_localization : Irreducible ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.maximalIdeal_intLocalizationAtPrime_eq_span p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.const_not_mem_of_const_prime_not_mem {σ : Type} (Q : Ideal (MvPolynomial σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [Q.IsPrime]
    (hQ : MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∉ Q) : ∀ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p, c ≠ 0 → MvPolynomial.C c ∉ Q := by
  intro c hc hcQ
  obtain ⟨n, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.irreducible_prime_localization p)
  rw [map_mul, map_pow] at hcQ
  rcases Ideal.IsPrime.mem_or_mem ‹_› hcQ with h | h
  · exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h (w.isUnit.map _))
  · exact hQ (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.natCast_residueField_eq_zero_iff {A : Type*} [CommRing A] (Q : Ideal A) [Q.IsPrime] (n : ℕ) :
    ((n : Q.ResidueField) = 0) ↔ (n : A) ∈ Q := by
  rw [← map_natCast (algebraMap A Q.ResidueField), IsScalarTower.algebraMap_apply A (A ⧸ Q) Q.ResidueField,
    ← map_zero (algebraMap (A ⧸ Q) Q.ResidueField), (IsFractionRing.injective (A ⧸ Q) Q.ResidueField).eq_iff,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.exists_nat_of_add_one_eq {a : ℕ∞} {h : ℕ} (e : a + 1 = h) : ∃ m : ℕ, a = m ∧ m + 1 = h := by
  cases a with
  | top => simp at e
  | coe m =>
    refine ⟨m, rfl, ?_⟩
    exact_mod_cast e

set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.height_add_trdeg_nodeRing (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRing.{u} p R)) [hP : P.IsPrime] :
    (((p : ℕ) : P.ResidueField) = 0 → ∃ h d : ℕ, P.height = h ∧
      (∀ inst : Algebra (ZMod p) P.ResidueField, @Algebra.trdeg (ZMod p) _ _ _ inst = d) ∧ h + d = R + 2) ∧
    (((p : ℕ) : P.ResidueField) ≠ 0 → ∃ h d : ℕ, P.height = h ∧ Algebra.trdeg ℤ P.ResidueField = d ∧
      h + d = R + 1) := by
  set mk := Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.nodeRelation.{u} p R})
  set Q := P.comap mk
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hPQ : Q.map mk = P := Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective P
  have hrQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.nodeRelation.{u} p R ∈ Q := by
    show mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.nodeRelation.{u} p R) ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact P.zero_mem
  have hht := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.height_eq_height_map_quotient_add_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.nodeRelation_ne_zero p R) Q hrQ
  rw [hPQ] at hht
  have hle : Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.nodeRelation.{u} p R} ≤ Q := by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrQ
  let g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRing.{u} p R ⧸ P ≃+* MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸ Q :=
    (Ideal.quotEquivOfEq hPQ.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hle)
  let gF : P.ResidueField ≃+* Q.ResidueField :=
    IsFractionRing.ringEquivOfRingEquiv (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRing.{u} p R ⧸ P)
      (B := MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⧸ Q) (K := P.ResidueField) (L := Q.ResidueField) g
  have hchar : ((p : ℕ) : P.ResidueField) = 0 ↔ MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∈ Q := by
    have hC : MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) = ((p : ℕ) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) :=
      map_natCast _ _
    have h1 : ((p : ℕ) : P.ResidueField) = 0 ↔ ((p : ℕ) : Q.ResidueField) = 0 :=
      (map_eq_zero gF).symm.trans (by rw [map_natCast])
    refine h1.trans ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.natCast_residueField_eq_zero_iff Q p).trans ?_)
    rw [hC]
  have hcard : Fintype.card (Fin R ⊕ Fin 2) = R + 2 := by simp
  refine ⟨fun hp0 => ?_, fun hp0 => ?_⟩
  · obtain ⟨h, d, hh, hd, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.height_add_trdeg_eq_card_add_one_of_C_prime_mem p Q (hchar.1 hp0)
    obtain ⟨m, hm, hm1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.exists_nat_of_add_one_eq (hht.symm.trans hh)
    refine ⟨m, d, hm, fun inst => ?_, by omega⟩
    have hcq : CharP Q.ResidueField p :=
      (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by rw [← map_natCast gF, hp0, map_zero])
    let := ZMod.algebra Q.ResidueField p
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_zmod_eq_of_isAlgebraic p (L := P.ResidueField) (L' := Q.ResidueField)
      (gF : P.ResidueField →+* Q.ResidueField) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_of_ringEquiv gF)
    rw [Cardinal.lift_id, Cardinal.lift_id] at e
    rw [e, hd]
  · have hnot : MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∉ Q := fun h => hp0 (hchar.2 h)
    obtain ⟨h, d, hh, hd, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.height_add_trdeg_eq_card_of_C_not_mem Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.const_not_mem_of_const_prime_not_mem p Q hnot)
    obtain ⟨m, hm, hm1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.exists_nat_of_add_one_eq (hht.symm.trans hh)
    refine ⟨m, d, hm, ?_, by omega⟩
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_eq_of_isAlgebraic (gF : P.ResidueField →+* Q.ResidueField) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_of_ringEquiv gF)
    rw [Cardinal.lift_id, Cardinal.lift_id] at e
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_independent_of_algebra _ _ _).trans (e.trans ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_independent_of_algebra _ _ _).trans hd))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.NodeRingHeights
