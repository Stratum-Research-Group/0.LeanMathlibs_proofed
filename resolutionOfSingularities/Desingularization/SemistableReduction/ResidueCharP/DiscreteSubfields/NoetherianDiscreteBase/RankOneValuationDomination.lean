import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.CommutativeAlgebraAtLevels

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0}

private theorem fg_adjoin_union_of_finite {K : Type u} [Field K] [Algebra k K] (A : Subalgebra vk.integer K) (hA : A.FG) (S : Set K) (hS : S.Finite) :
    (Algebra.adjoin vk.integer ((A : Set K) ∪ S)).FG := by
  classical
  obtain ⟨t, ht⟩ := hA
  refine ⟨t ∪ hS.toFinset, le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le (Set.union_subset ?_ ?_))⟩
  · intro x hx
    rw [Finset.coe_union] at hx
    rcases hx with hx | hx
    · exact Or.inl (ht ▸ Algebra.subset_adjoin hx)
    · exact Or.inr (hS.mem_toFinset.1 hx)
  · intro x hx
    have hx' : x ∈ Algebra.adjoin vk.integer (t : Set K) := ht ▸ hx
    exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left) hx'
  · intro x hx
    exact Algebra.subset_adjoin (by rw [Finset.coe_union]; exact Or.inr (hS.mem_toFinset.2 hx))

variable [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem dominatedByRankOneValuation_of_normalizationFinite (hNoe : ∀ (K : Type u) [Field K] [Algebra k K] (A : Subalgebra vk.integer K), A.FG → IsNoetherianRing A)
    (hNF : NormalizationFinite vk) (hKR : LocalizationHeightLeOneIsRankOne vk) (hPIT : PrincipalIdealTheoremAtPoint vk) : DominatedByRankOneValuation vk := by
  classical
  intro K _ _ R O S hR hne hO hdom hSf hS
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨hRloc, hAR, hRfr⟩ := LocalSubalgebras.mem_spec_iff.1 hRA
  have hOloc : IsLocalSubalgebra O := (LocalSubalgebras.local_normal_principal_of_isValuationSubalgebra vk hO).1
  have hadd : ∀ x ∈ nonunitsIn O, ∀ y ∈ nonunitsIn O, x + y ∈ nonunitsIn O := fun x hx y hy => by
    rw [← LocalSubalgebras.span_nonunitsIn hOloc]
    exact Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
  have hmul : ∀ a ∈ O, ∀ x ∈ nonunitsIn O, a * x ∈ nonunitsIn O := fun a ha x hx => by
    rw [← LocalSubalgebras.span_nonunitsIn hOloc]
    exact Submodule.smul_mem _ (⟨a, ha⟩ : O) (Submodule.subset_span hx)
  have hzero : (0 : K) ∈ nonunitsIn O := ⟨O.zero_mem, fun h => h.2.1 rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = Algebra.adjoin vk.integer ((A : Set K) ∪ S) := ⟨_, rfl⟩
  have hAA1 : A ≤ A1 := fun x hx => hA1 ▸ Algebra.subset_adjoin (Or.inl hx)
  have hSA1 : S ⊆ A1 := fun x hx => hA1 ▸ Algebra.subset_adjoin (Or.inr hx)
  have hA1O : A1 ≤ O := hA1 ▸ Algebra.adjoin_le (Set.union_subset (fun x hx => hdom.1 (hAR hx)) (fun x hx => (hS hx).1))
  have hA1fg : A1.FG := hA1 ▸ fg_adjoin_union_of_finite A hA.1 S hSf
  obtain ⟨q, hqd⟩ : ∃ q : Ideal A1, q = Ideal.span {x : A1 | (x : K) ∈ nonunitsIn O} := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : q.FG := (hNoe K A1 hA1fg).noetherian q
  have hq : ∀ x ∈ q, (x : K) ∈ nonunitsIn O := fun x hx => by
    rw [hqd] at hx
    induction hx using Submodule.span_induction with
    | mem z hz => exact hz
    | zero => exact hzero
    | add y z _ _ hy hz => exact hadd _ hy _ hz
    | smul a z _ hz => exact hmul _ (hA1O a.2) _ hz
  obtain ⟨a0, ha0, ha00, ha0R⟩ : ∃ a ∈ A, a ≠ 0 ∧ a ∈ nonunitsIn R := by
    by_contra hcon
    push Not at hcon
    apply hne
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    have hU : IsUnitIn R b := by_contra fun h => hcon b hb hb0 ⟨hAR hb, h⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hAR ha) hU.2.2
  obtain ⟨T', hT'⟩ : ∃ T' : Set K, T' = insert a0 ((fun x : A1 => (x : K)) '' (T : Set A1)) := ⟨_, rfl⟩
  have hT'fin : T'.Finite := hT' ▸ (T.finite_toSet.image _).insert _
  have hT'A1 : ∀ t ∈ T', t ∈ A1 ∧ t ∈ nonunitsIn O := fun t ht => by
    rw [hT'] at ht
    rcases ht with rfl | ⟨x, hx, rfl⟩
    · exact ⟨hAA1 ha0, hdom.2 ha0R⟩
    · exact ⟨x.2, hq x (hT ▸ Submodule.subset_span hx)⟩
  obtain ⟨x0, hx0T, hx0⟩ := (LocalSubalgebras.local_normal_principal_of_isValuationSubalgebra vk hO).2.2 T' hT'fin ⟨a0, hT' ▸ Set.mem_insert _ _⟩
  have hdiv : ∀ t ∈ T', ∃ c ∈ O, t = c * x0 := fun t ht => by
    have h1 : t ∈ span O T' := Submodule.subset_span ht
    rw [hx0] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨c, c.2, hc.symm⟩
  have hx00 : x0 ≠ 0 := by
    rintro rfl
    obtain ⟨c, -, hc⟩ := hdiv a0 (hT' ▸ Set.mem_insert _ _)
    exact ha00 (by rw [hc, mul_zero])
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = Algebra.adjoin vk.integer ((A1 : Set K) ∪ (fun t => t / x0) '' T') := ⟨_, rfl⟩
  have hA1A2 : A1 ≤ A2 := fun x hx => hA2 ▸ Algebra.subset_adjoin (Or.inl hx)
  have hTA2 : ∀ t ∈ T', t / x0 ∈ A2 := fun t ht => hA2 ▸ Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)
  have hA2O : A2 ≤ O := hA2 ▸ Algebra.adjoin_le (Set.union_subset hA1O (by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hdiv t ht
    show c * x0 / x0 ∈ O
    rw [mul_div_assoc, div_self hx00, mul_one]; exact hc))
  have hA2fg : A2.FG := hA2 ▸ fg_adjoin_union_of_finite A1 hA1fg _ (hT'fin.image _)
  have hA2fr : IsFractionSubalgebra A2 := fun x => by
    obtain ⟨a, ha, b, hb, hb0, h⟩ := hA.2.1 x
    exact ⟨a, hA1A2 (hAA1 ha), b, hA1A2 (hAA1 hb), hb0, h⟩
  have hA3 := (hNF hA2fg hA2fr).1
  have hA3O : normalization A2 ≤ O := Algebra.adjoin_le fun x hx => (LocalSubalgebras.isIntegral_iff_forall_isValuationSubalgebra vk).1 hx O hO hA2O
  obtain ⟨R3, ⟨hCentreMemSpec, hdom3⟩, -⟩ := LocalSubalgebras.existsUnique_mem_spec_dominates hOloc hA3O
  have hA2R3 : A2 ≤ R3 := le_trans (subalgebra_le_normalization A2) (LocalSubalgebras.le_of_mem_spec hCentreMemSpec)
  have hR3pt : IsPoint R3 := ⟨_, hA3, hCentreMemSpec⟩
  have hx0R3 : x0 ∈ R3 := hA2R3 (hA1A2 (hT'A1 x0 hx0T).1)
  have hf0 : (⟨x0, hx0R3⟩ : R3) ≠ 0 := fun h => hx00 (congrArg Subtype.val h)
  have hfnu : ¬ IsUnit (⟨x0, hx0R3⟩ : R3) := fun h =>
    (hT'A1 x0 hx0T).2.2 (LocalSubalgebras.IsUnitIn.mono hdom3.1 ((LocalSubalgebras.isUnitIn_coe_iff (⟨x0, hx0R3⟩ : R3)).2 h))
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (I := Ideal.span {(⟨x0, hx0R3⟩ : R3)})
    (fun h => hfnu (Ideal.span_singleton_eq_top.1 h))
  have hPp : P.IsPrime := hP.1.1
  have hfP : (⟨x0, hx0R3⟩ : R3) ∈ P := hP.1.2 (Ideal.subset_span rfl)
  have hrk := hKR hR3pt P (hPIT hR3pt _ hf0 P hP) (fun h => hf0 (by rw [h] at hfP; exact hfP))
  have hR3O' : R3 ≤ localizationAt R3 P := (LocalSubalgebras.isLocalizationOf_localizationAt hPp).1
  have key : ∀ y ∈ A1, y ∈ nonunitsIn O → y ∈ nonunitsIn (localizationAt R3 P) := fun y hy hyO => by
    have hyq : (⟨y, hy⟩ : A1) ∈ Submodule.span A1 (T : Set A1) := by
      show (⟨y, hy⟩ : A1) ∈ Ideal.span (T : Set A1)
      rw [hT, hqd]; exact Ideal.subset_span hyO
    have hz : ∀ y' : A1, y' ∈ Submodule.span A1 (T : Set A1) → ∃ z ∈ A2, (y' : K) = x0 * z := by
      intro y' hy'
      induction hy' using Submodule.span_induction with
      | mem t ht =>
        exact ⟨(t : K) / x0, hTA2 _ (hT' ▸ Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩), by field_simp⟩
      | zero => exact ⟨0, A2.zero_mem, by simp⟩
      | add u w _ _ hu hw =>
        obtain ⟨z1, h1, e1⟩ := hu
        obtain ⟨z2, h2, e2⟩ := hw
        exact ⟨z1 + z2, A2.add_mem h1 h2, by rw [Subalgebra.coe_add, e1, e2]; ring⟩
      | smul a w _ hw =>
        obtain ⟨z1, h1, e1⟩ := hw
        exact ⟨a * z1, A2.mul_mem (hA1A2 a.2) h1, by rw [smul_eq_mul, Subalgebra.coe_mul, e1]; ring⟩
    obtain ⟨z, hz, e⟩ := hz _ hyq
    have hyR3 : y ∈ R3 := hA2R3 (hA1A2 hy)
    have hyP : (⟨y, hyR3⟩ : R3) ∈ P := by
      have : (⟨y, hyR3⟩ : R3) = ⟨x0, hx0R3⟩ * ⟨z, hA2R3 hz⟩ := Subtype.ext e
      rw [this]; exact P.mul_mem_right _ hfP
    exact ⟨hR3O' hyR3, (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hPp _).1 hyP⟩
  have hunit : ∀ b ∈ A, IsUnitIn R b → IsUnitIn (localizationAt R3 P) b := fun b hb hU => by
    have hbR3 : b ∈ R3 := hA2R3 (hA1A2 (hAA1 hb))
    have : IsUnitIn R3 b := by_contra fun h => (hdom3.2 ⟨hbR3, h⟩).2 (LocalSubalgebras.IsUnitIn.mono hdom.1 hU)
    exact LocalSubalgebras.IsUnitIn.mono hR3O' this
  refine ⟨localizationAt R3 P, hrk.1, hrk, ⟨fun x hx => ?_, fun x hx => ?_⟩, fun s hs => key s (hSA1 hs) (hS hs)⟩
  · obtain ⟨a, ha, b, hb, hU, rfl⟩ := hRfr x hx
    rw [div_eq_mul_inv]
    exact mul_mem (hR3O' (hA2R3 (hA1A2 (hAA1 ha)))) (hunit b hb hU).2.2
  · obtain ⟨a, ha, b, hb, hU, rfl⟩ := hRfr x hx.1
    have hU' := hunit b hb hU
    have haR : a ∈ nonunitsIn R := ⟨hAR ha, fun h => hx.2 (by rw [div_eq_mul_inv]; exact LocalSubalgebras.IsUnitIn.mul h (LocalSubalgebras.IsUnitIn.inv hU))⟩
    have haO' := key a (hAA1 ha) (hdom.2 haR)
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem haO'.1 hU'.2.2, fun h => haO'.2 ?_⟩
    have : a = a / b * b := by have := hU.2.1; field_simp
    rw [this]; exact LocalSubalgebras.IsUnitIn.mul h hU'
end

theorem dominatedByRankOneValuation_atAllLevels_of_normalizationIsFG (hrft : IsTrueOnDiscreteSubfieldsCharZeroOfNormalizationIsFG.{u} fun _ _ vk _ _ => Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG vk) (hkr : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalizationHeightLeOneIsRankOne vk)
    (hpit : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.PrincipalIdealTheoremAtPoint vk) : IsTrueOnDiscreteSubfieldsCharZeroOfNormalizationIsFG.{u} fun _ _ vk _ _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DominatedByRankOneValuation vk :=
  fun kk _ g _ hR B L => dominatedByRankOneValuation_of_normalizationFinite (fun _ _ _ A hA => (isDiscreteBase_discreteSubfieldOver L).isNoetherianRing_of_fg A hA)
    (Desingularization.SemistableReduction.LevelSubrings.normalizationFinite_of_normalizationIsFG L.valuation (hrft kk g hR B L)) (hkr kk g B L) (hpit kk g B L)

end Desingularization.SemistableReduction.LevelIdeals
