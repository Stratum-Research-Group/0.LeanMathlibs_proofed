import Foliation.Curves.GaloisCharts.ValuationRestrictionResidueField

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels IsLocalRing Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem exists_divisorial_restrict_eq_nsmul [CharZero k] [FiniteDimensional K L] (hKfg : (⊤ : IntermediateField k K).FG)
    (μ : AddValuation L (WithTop ℤ)) (hμ : IsDivisorial k μ) :
    ∃ e : ℕ, 0 < e ∧ ∃ ν₀ : AddValuation K (WithTop ℤ), IsDivisorial k ν₀ ∧
      ∀ x : K, μ (algebraMap K L x) = e • ν₀ x := by
  haveI : Desingularization.PerfectBaseField k := GlobalStep.perfectBaseField_of_charZero' k
  obtain ⟨hk, hsurj, A', hfg, -, hfrac, P', hP', hP1, hO⟩ := hμ
  haveI := hP'
  have hO1 : ∀ x : L, x ∈ localizationAt A' P' ↔ 0 ≤ μ x := by
    intro x
    rw [← SetLike.mem_coe, ← GlobalStep.localizationSet_eq_localizationAt hP', ← hO]; rfl
  haveI : IsLocalRing (localizationAt A' P') := Localizations.isLocalSubalgebra_iff_isLocalRing.1 (Localizations.isLocalSubalgebra_localizationAt hP')
  obtain ⟨N, hN⟩ := GlobalStep.trdeg_finite_of_fg_fractionField A' hfrac hfg
  obtain ⟨d, hd, hdN⟩ := GlobalStep.trdeg_residueField_of_height_one A' hfrac hfg P' hP1 N hN
  obtain ⟨y, hy⟩ := exists_residue_lift_trdeg (K := K) μ (localizationAt A' P') hO1 d hd
  let ν := μ.comap (algebraMap K L)
  obtain ⟨s, hs⟩ := hsurj 1
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  obtain ⟨x₁, hx₁, hν₁⟩ := exists_addValuation_ne_zero_of_algebraic (K := K) μ s hs
  obtain ⟨e, he, ⟨xg, hxg⟩, hval⟩ := exists_valueGroup_eq_multiples ν x₁ hx₁ hν₁
  let ν₀ := addValuationDivNat ν e he hval
  have hspec : ∀ x : K, μ (algebraMap K L x) = e • ν₀ x := addValuation_eq_nsmul_addValuationDivNat ν e he hval
  refine ⟨e, he, ν₀, ?_, hspec⟩

  have htriv : ∀ c : k, c ≠ 0 → ν₀ (algebraMap k K c) = 0 := by
    intro c hc
    apply withTopInt_eq_zero_of_nsmul_eq_zero he
    rw [← hspec, ← IsScalarTower.algebraMap_apply]
    exact hk c hc

  have hg1 : ν₀ xg = ((1 : ℤ) : WithTop ℤ) := by
    show valueDivNat e (ν xg) = _
    have : ν xg = (((e : ℤ) * 1 : ℤ) : WithTop ℤ) := by rw [mul_one]; exact hxg
    rw [this, valueDivNat_coe_mul he]
  have hsurj0 : ∀ z : ℤ, ∃ f : K, ν₀ f = (z : WithTop ℤ) := by
    intro z
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · refine ⟨xg ^ n, ?_⟩
      rw [AddValuation.map_pow, hg1, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
    · refine ⟨(xg ^ n)⁻¹, ?_⟩
      rw [AddValuation.map_inv, AddValuation.map_pow, hg1, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
      rfl

  have hy0 : ∀ P : MvPolynomial (Fin d) k, P ≠ 0 → ν₀ (MvPolynomial.aeval y P) = 0 := by
    intro P hP
    apply withTopInt_eq_zero_of_nsmul_eq_zero he
    rw [← hspec]; exact hy P hP

  haveI : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  haveI : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have hadd := trdeg_add_eq k K (A := L)
  rw [show Algebra.trdeg K L = 0 from trdeg_eq_zero_iff.2 inferInstance, add_zero, hN] at hadd
  obtain ⟨sb, hsb⟩ := exists_isTranscendenceBasis k K
  have hcard : Cardinal.mk sb = ((d + 1 : ℕ) : Cardinal) := by
    rw [hsb.cardinalMk_eq_trdeg, hadd, ← hdN, add_comm]
  obtain ⟨es⟩ := Cardinal.mk_eq_nat_iff.1 hcard
  have hb : IsTranscendenceBasis k ((Subtype.val : sb → K) ∘ es.symm) := hsb.comp_equiv es.symm
  exact GlobalStep.divisorialOfIntValueGroupResidueTrdeg k K hKfg d _ hb ν₀ htriv hsurj0 y hy0

end Foliation.Curves.GaloisCharts
