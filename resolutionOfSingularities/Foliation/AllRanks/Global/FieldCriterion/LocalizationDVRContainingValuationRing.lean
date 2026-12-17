import Foliation.AllRanks.Global.FieldCriterion.AddValuationIntegersDVR
import Foliation.Curves.LocalToGlobal.KummerCoverEssentiallyEtale
import Foliation.AllRanks.Global.Stages.LyingOverAndGaloisTranslates
import Foliation.AllRanks.Global.FieldCriterion.LocalizationAtPrimeLemmas
import Foliation.AllRanks.Global.InvariantIdeals.ReesValuationsOfStableIdeals
import Foliation.Compat.Families.PointsOfLocalization

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Classical

section LocE

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_locE_of_isIntegral_of_isNormalDomE {B : Subalgebra k E} (hB : Stages.IsNormalDomE B) {P : Ideal B} (hP : P.IsPrime) {x : E}
    (hx : x ∈ IntermediateField.adjoin k (B : Set E)) (hint : IsIntegral (Stages.locE B P) x) :
    x ∈ Stages.locE B P := by
  letI : Algebra B (Desingularization.LogRegularModels.localizationAt B P) := (Subalgebra.inclusion (InvariantIdeals.self_le_localizationAt B P)).toRingHom.toAlgebra
  haveI := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationAtPrime_localizationAt hP (InvariantIdeals.self_le_localizationAt B P)
  haveI : IsScalarTower B (Desingularization.LogRegularModels.localizationAt B P) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint' : IsIntegral (Desingularization.LogRegularModels.localizationAt B P) x := hint
  obtain ⟨⟨m, hm⟩, hmx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization P.primeCompl x hint'
  rw [Submonoid.smul_def, Algebra.smul_def] at hmx
  have hmP : m ∉ P := hm
  have hm0 : (m : E) ≠ 0 := by
    intro h
    apply hmP
    have : m = 0 := Subtype.ext h
    rw [this]; exact P.zero_mem
  have hmxB : (m : E) * x ∈ B := by
    apply hB.2 _ _ hmx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := Curves.LocalToGlobal.exists_div_of_mem_adjoin_subalgebra B hx
    have hmE : (algebraMap B E) m = (m : E) := rfl
    exact ⟨m * a, mul_mem m.2 ha, b, hb, hb0, by rw [hmE]; ring⟩
  have hxe : x = ((m : E) * x) * (m : E)⁻¹ := by field_simp
  rw [hxe]
  exact mul_mem (InvariantIdeals.self_le_localizationAt B P hmxB) (InvariantIdeals.inv_mem_localizationAt_of_not_mem m hmP)

theorem locE_isDiscreteValuationRing_of_valuationRingIn_le [CharZero k] {B : Subalgebra k E} (hB : Stages.IsNormalDomE B) (K1 : IntermediateField k E)
    (hK1B : ∀ x ∈ K1, x ∈ IntermediateField.adjoin k (B : Set E))
    (hint : ∀ x : E, IsIntegral K1 x) {P : Ideal B} (hP : P.IsPrime)
    (μ : AddValuation K1 (WithTop ℤ)) (hsurj : ∀ n : ℤ, ∃ f, μ f = n)
    (hOC : ∀ x ∈ InvariantIdeals.valuationRingIn K1 μ, x ∈ Stages.locE B P)
    (hne : ∃ x ∈ K1, x ∉ Stages.locE B P) :
    IsDiscreteValuationRing (Stages.locE B P) := by
  obtain ⟨s, hs⟩ := hB.1
  haveI : Finite (s : Set E) := s.finite_toSet
  set L : IntermediateField K1 E := IntermediateField.adjoin K1 (s : Set E) with hLdef
  haveI : FiniteDimensional K1 L := IntermediateField.finiteDimensional_adjoin (fun x _ => hint x)
  haveI : CharZero K1 := charZero_of_injective_algebraMap (R := k) (algebraMap k K1).injective
  have hK1L : ∀ x ∈ K1, x ∈ L := fun x hx => IntermediateField.algebraMap_mem L ⟨x, hx⟩
  have hsL : ∀ y ∈ (s : Set E), y ∈ L := fun y hy => IntermediateField.subset_adjoin K1 (s : Set E) hy
  have hBL : ∀ b ∈ B, b ∈ L := by
    intro b hb
    rw [← hs] at hb
    have hle : Algebra.adjoin k (s : Set E) ≤ (L.toSubalgebra.restrictScalars k) := by
      rw [Algebra.adjoin_le_iff]
      exact hsL
    exact hle hb
  have hCL : ∀ x ∈ Stages.locE B P, x ∈ L := by
    intro x hx
    obtain ⟨a, b, -, rfl⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hP).1 hx
    exact div_mem (hBL _ a.2) (hBL _ b.2)
  have hsB : ∀ y ∈ (s : Set E), y ∈ B := fun y hy => by rw [← hs]; exact Algebra.subset_adjoin hy
  have hLfrac : ∀ x ∈ L, x ∈ IntermediateField.adjoin k (B : Set E) := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin k _ (hsB x hx)
    | algebraMap x => exact hK1B x.1 x.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy
  letI : Algebra (addValuationIntegers μ) K1 := (addValuationIntegers μ).subtype.toAlgebra
  haveI : IsFractionRing (addValuationIntegers μ) K1 := addValuationIntegers_isFractionRing μ
  haveI : IsDiscreteValuationRing (addValuationIntegers μ) := addValuationIntegers_isDiscreteValuationRing μ hsurj
  haveI : IsLocalRing (Stages.locE B P) := isLocalRing_localizationAt hP
  letI : Algebra (Stages.locE B P) L :=
    (RingHom.codRestrict ((Stages.locE B P).val.toRingHom) L (fun c => hCL c c.2)).toAlgebra
  letI : Algebra (addValuationIntegers μ) (Stages.locE B P) :=
    (RingHom.codRestrict ((K1.val.toRingHom).comp (addValuationIntegers μ).subtype) (Stages.locE B P)
      (fun x => hOC _ ⟨(x : K1).2, x.2⟩)).toAlgebra
  letI : Algebra (addValuationIntegers μ) L := ((algebraMap K1 L).comp (algebraMap (addValuationIntegers μ) K1)).toAlgebra
  haveI : IsScalarTower (addValuationIntegers μ) K1 L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower (addValuationIntegers μ) (Stages.locE B P) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine isDiscreteValuationRing_of_integrallyClosed_in_finite_ext (addValuationIntegers μ) K1 (C := Stages.locE B P) (L := L) ?_ ?_ ?_
  · intro a b h
    exact Subtype.ext (show (a : E) = b from congrArg (fun z : L => (z : E)) h)
  · intro x hx
    have hxE : IsIntegral (Stages.locE B P) (x : E) := by
      obtain ⟨p, hpm, hp⟩ := hx
      refine ⟨p, hpm, ?_⟩
      have h1 := Polynomial.hom_eval₂ p (algebraMap (Stages.locE B P) L) (L.val : L →+* E) x
      rw [hp, map_zero] at h1
      exact h1.symm
    exact ⟨⟨x, mem_locE_of_isIntegral_of_isNormalDomE hB hP (hLfrac x x.2) hxE⟩, Subtype.ext rfl⟩
  · obtain ⟨x, hxK1, hxC⟩ := hne
    refine ⟨⟨x, hK1L x hxK1⟩, fun c hc => hxC ?_⟩
    have : (c : E) = x := congrArg Subtype.val hc
    rw [← this]; exact c.2

end LocE

end Foliation.AllRanks.Global.FieldCriterion
