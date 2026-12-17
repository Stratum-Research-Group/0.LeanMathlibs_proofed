import Foliation.Curves.GaloisCharts.DivisorialValuationRestriction
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.LocalGoodness

open Statement.CompleteModels IsLocalRing Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section Abs

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem isDivisorial_of_finite_extension [CharZero k] [FiniteDimensional K L] (μ : AddValuation K (WithTop ℤ))
    (hμ : IsDivisorial k μ) (ν : AddValuation L (WithTop ℤ)) (hsurj : ∀ z : ℤ, ∃ f : L, ν f = (z : WithTop ℤ))
    (e : ℕ) (he : 0 < e) (hνμ : ∀ x : K, ν (algebraMap K L x) = e • μ x) : IsDivisorial k ν := by
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero' k
  obtain ⟨hk, hsurjμ, A', hfg, -, hfrac, P', hP', hP1, hO⟩ := hμ
  haveI := hP'
  have hO1 : ∀ x : K, x ∈ localizationAt A' P' ↔ 0 ≤ μ x := by
    intro x
    rw [← SetLike.mem_coe, ← Curves.GlobalStep.localizationSet_eq_localizationAt hP', ← hO]; rfl
  haveI : IsLocalRing (localizationAt A' P') := Localizations.isLocalSubalgebra_iff_isLocalRing.1 (Localizations.isLocalSubalgebra_localizationAt hP')
  obtain ⟨N, hN⟩ := Curves.GlobalStep.trdeg_finite_of_fg_fractionField A' hfrac hfg
  obtain ⟨d, hd, hdN⟩ := Curves.GlobalStep.trdeg_residueField_of_height_one A' hfrac hfg P' hP1 N hN
  obtain ⟨y, hy⟩ := Curves.GaloisCharts.exists_residue_lift_trdeg (K := K) (L := K) μ (localizationAt A' P') hO1 d hd

  have htriv : ∀ c : k, c ≠ 0 → ν (algebraMap k L c) = 0 := by
    intro c hc
    rw [IsScalarTower.algebraMap_apply k K L, hνμ, hk c hc, smul_zero]

  let y' : Fin d → L := fun i => algebraMap K L (y i)
  have hy' : ∀ P : MvPolynomial (Fin d) k, P ≠ 0 → ν (MvPolynomial.aeval y' P) = 0 := by
    intro P hP
    have e1 : MvPolynomial.aeval y' P = algebraMap K L (MvPolynomial.aeval y P) :=
      MvPolynomial.aeval_algebraMap_apply L y P
    rw [e1, hνμ]
    have := hy P hP
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [this, smul_zero]

  haveI : IsFractionRing A' K := Localizations.isFractionRing_of_spansFractionField hfrac
  haveI : Algebra.FiniteType k A' := (Subalgebra.fg_iff_finiteType A').1 hfg
  haveI : Algebra.EssFiniteType A' K := .of_isLocalization K (nonZeroDivisors A')
  haveI : Algebra.EssFiniteType k K := .comp k A' K
  haveI : Algebra.FiniteType K L := inferInstance
  haveI : Algebra.EssFiniteType k L := .comp k K L
  have hLfg : (⊤ : IntermediateField k L).FG := IntermediateField.fg_top k L

  haveI : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  haveI : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  haveI : FaithfulSMul k L := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have hadd := trdeg_add_eq k K (A := L)
  rw [show Algebra.trdeg K L = 0 from trdeg_eq_zero_iff.2 inferInstance, add_zero, hN] at hadd
  obtain ⟨sb, hsb⟩ := exists_isTranscendenceBasis k L
  have hcard : Cardinal.mk sb = ((d + 1 : ℕ) : Cardinal) := by
    rw [hsb.cardinalMk_eq_trdeg, ← hadd, ← hdN, add_comm]
  obtain ⟨es⟩ := Cardinal.mk_eq_nat_iff.1 hcard
  have hb : IsTranscendenceBasis k ((Subtype.val : sb → L) ∘ es.symm) := hsb.comp_equiv es.symm
  exact Curves.GlobalStep.divisorialOfIntValueGroupResidueTrdeg k L hLfg d _ hb ν htriv hsurj y' hy'

end Abs

section InE

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fractionFieldIn_fg_of_fg (C : Subalgebra k E) (hC : C.FG) : (⊤ : IntermediateField k (InvariantIdeals.fractionFieldIn C)).FG := by
  obtain ⟨t, ht⟩ := hC
  have e : InvariantIdeals.fractionFieldIn C = IntermediateField.adjoin k (t : Set E) := by
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.2 (fun x hx => ?_)
      rw [← ht] at hx
      exact IntermediateField.algebra_adjoin_le_adjoin k _ hx
    · refine IntermediateField.adjoin_le_iff.2 (fun x hx => ?_)
      exact IntermediateField.subset_adjoin k _ (ht ▸ Algebra.subset_adjoin hx)
  haveI : Algebra.EssFiniteType k (InvariantIdeals.fractionFieldIn C) :=
    (IntermediateField.essFiniteType_iff).2 (e ▸ ⟨t, rfl⟩)
  exact IntermediateField.fg_top k (InvariantIdeals.fractionFieldIn C)

theorem isDivisorial_of_intermediateField_extension [CharZero k] {K1 K2 : IntermediateField k E} (h12 : K1 ≤ K2)
    (halg : ∀ x : E, IsAlgebraic K1 x) (hfg2 : (⊤ : IntermediateField k K2).FG)
    (μ : AddValuation K1 (WithTop ℤ)) (hμ : IsDivisorial k μ) (ν : AddValuation K2 (WithTop ℤ))
    (hsurj : ∀ z : ℤ, ∃ f : K2, ν f = (z : WithTop ℤ)) (e : ℕ) (he : 0 < e)
    (hνμ : ∀ x : K1, ν (IntermediateField.inclusion h12 x) = e • μ x) : IsDivisorial k ν := by
  letI : Algebra K1 K2 := (IntermediateField.inclusion h12).toRingHom.toAlgebra
  haveI : IsScalarTower k K1 K2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.EssFiniteType k K2 := IntermediateField.fg_top_iff.1 hfg2
  haveI : Algebra.EssFiniteType K1 K2 := Algebra.EssFiniteType.of_comp k K1 K2
  let ι : K2 →ₐ[K1] E :=
    { toRingHom := (K2.val : K2 →+* E)
      commutes' := fun _ => rfl }
  haveI : Algebra.IsAlgebraic K1 K2 :=
    ⟨fun x => (isAlgebraic_algHom_iff ι (fun u v huv => Subtype.ext huv)).1 (halg (x : E))⟩
  haveI : Module.Finite K1 K2 := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact isDivisorial_of_finite_extension μ hμ ν hsurj e he hνμ

end InE

end Foliation.AllRanks.Global.LocalGoodness
