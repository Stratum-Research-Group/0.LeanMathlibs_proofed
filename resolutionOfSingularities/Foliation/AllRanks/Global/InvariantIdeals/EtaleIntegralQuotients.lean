import Foliation.AllRanks.Global.InvariantIdeals.StableEveryCoverStatements
import Foliation.AllRanks.Global.Stages.FibrePrimeOverCentres
import Foliation.AllRanks.Global.Stages.NextChartFractionsReduction
import Foliation.Algebra.ZariskiMainTheoremLocalEtale
import Foliation.Curves.LocalToGlobal.EssEtaleBaseChange

noncomputable section

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem finiteDimensional_adjoin_of_fg_of_isAlgebraic (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E) (A : Subalgebra k E) (hA : A.FG) :
    FiniteDimensional K (IntermediateField.adjoin K (A : Set E)) := by
  obtain ⟨T, hT⟩ := hA
  set L := IntermediateField.adjoin K (T : Set E) with hL
  have : Finite (T : Set E) := T.finite_toSet.to_subtype
  have hLfin : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (hKE.isAlgebraic x).isIntegral)
  have hAL : IntermediateField.adjoin K (A : Set E) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [← hT] at hy
    have hsub : Algebra.adjoin k (T : Set E) ≤ (L.restrictScalars k).toSubalgebra :=
      Algebra.adjoin_le (fun x hx => IntermediateField.subset_adjoin K _ hx)
    exact hsub hy
  exact Module.Finite.of_injective (IntermediateField.inclusion hAL).toLinearMap
    (IntermediateField.inclusion hAL).injective

theorem mem_adjoin_of_mem_locE (C : Subalgebra k E) (Q : Ideal C) :
    ∀ x ∈ Stages.locE C Q, x ∈ IntermediateField.adjoin k (C : Set E) := by
  intro x hx
  have h : Stages.locE C Q ≤ (IntermediateField.adjoin k (C : Set E)).toSubalgebra := by
    unfold Stages.locE localizationAt
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro y hy; exact IntermediateField.subset_adjoin k _ hy
    · rintro y ⟨b, -, rfl⟩
      exact (IntermediateField.adjoin k (C : Set E)).inv_mem (IntermediateField.subset_adjoin k _ b.2)
  exact h hx

theorem isIntegral_mono_subalgebra' {A B : Subalgebra k E} (h : A ≤ B) {x : E} (hx : IsIntegral A x) : IsIntegral B x := by
  letI : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem isNoetherianRing_toE (K : IntermediateField k E) (B : Subalgebra k K) [IsNoetherianRing B] :
    IsNoetherianRing (Statement.mapToExtension K B) :=
  isNoetherianRing_of_ringEquiv B (Subalgebra.equivMapOfInjective B K.val K.val.injective).toRingEquiv

set_option maxHeartbeats 800000 in

theorem exists_integral_div_of_etale_localizationAt (B0 C : Subalgebra k E) [IsNoetherianRing B0] (hle : B0 ≤ C) (het : IsEtaleInclusion hle)
    (Q : Ideal C) (hQ : Q.IsPrime) :
    ∀ x ∈ C, ∃ t w : E, IsIntegral B0 t ∧ IsIntegral B0 w ∧ t ∈ Statement.RationalCharts.localizationAt C Q ∧ w ∈ Statement.RationalCharts.localizationAt C Q ∧
      w ≠ 0 ∧ w⁻¹ ∈ Statement.RationalCharts.localizationAt C Q ∧ x = t / w := by
  intro x hx
  let X := Statement.RationalCharts.localizationAt C Q
  have hCX : C ≤ X := Local.Slicing.le_localizationAt C Q hQ
  letI iC : Algebra B0 C := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Algebra.Etale B0 C := het
  letI iCX : Algebra C X := (Subalgebra.inclusion hCX).toRingHom.toAlgebra
  letI iBX : Algebra B0 X := (Subalgebra.inclusion (hle.trans hCX)).toRingHom.toAlgebra
  haveI : IsScalarTower B0 C X := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hloc : IsLocalization.AtPrime X Q := Local.Slicing.isLocalization_localizationAt C Q hQ
  haveI : IsLocalRing X := IsLocalization.AtPrime.isLocalRing X Q
  haveI : Algebra.FormallyEtale C X := Algebra.FormallyEtale.of_isLocalization Q.primeCompl
  haveI : Algebra.FormallyEtale B0 X := Algebra.FormallyEtale.comp B0 C X
  haveI : Algebra.EssFiniteType C X := Algebra.EssFiniteType.of_isLocalization X Q.primeCompl
  haveI : Algebra.EssFiniteType B0 X := Algebra.EssFiniteType.comp B0 C X
  have hEss : Algebra.EssentiallyEtale B0 X := Curves.LocalToGlobal.essentiallyEtale_of_formallyEtale_of_essFiniteType
  obtain ⟨x', s, hx', hs, hsm, hbs⟩ := Algebra.zariskiMainLocalEtale B0 X hEss ⟨x, hCX hx⟩
  haveI : IsScalarTower B0 X E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsu : IsUnit s := by
    by_contra h
    exact hsm ((IsLocalRing.mem_maximalIdeal s).2 h)
  obtain ⟨u, hu⟩ := hsu
  have hs0 : (s : E) ≠ 0 := by
    intro h0
    have h1 : ((u * u⁻¹ : Xˣ) : X) = 1 := by simp
    rw [Units.val_mul, hu] at h1
    have h2 := congrArg (fun z : X => (z : E)) h1
    simp only [Subalgebra.coe_mul, h0, zero_mul, Subalgebra.coe_one] at h2
    exact zero_ne_one h2
  refine ⟨(x' : E), (s : E), ?_, ?_, x'.2, s.2, hs0, ?_, ?_⟩
  · exact hx'.map (IsScalarTower.toAlgHom B0 X E)
  · exact hs.map (IsScalarTower.toAlgHom B0 X E)
  · have h1 : ((u⁻¹ : Xˣ) : X) * s = 1 := by rw [← hu]; simp
    have h2 : (((u⁻¹ : Xˣ) : X) : E) = (s : E)⁻¹ := by
      have h3 := congrArg (fun z : X => (z : E)) h1
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at h3
      exact eq_inv_of_mul_eq_one_left h3
    rw [← h2]; exact ((u⁻¹ : Xˣ) : X).2
  · have h1 := congrArg (fun z : X => (z : E)) hbs
    simp only [Subalgebra.coe_mul] at h1
    rw [eq_div_iff hs0]
    exact h1

theorem exists_integral_div_of_etale_locE (B0 C : Subalgebra k E) [IsNoetherianRing B0] (hle : B0 ≤ C) (het : IsEtaleInclusion hle)
    (Q : Ideal C) (hQ : Q.IsPrime) :
    ∀ x ∈ C, ∃ t w : E, IsIntegral B0 t ∧ IsIntegral B0 w ∧ t ∈ Stages.locE C Q ∧ w ∈ Stages.locE C Q ∧
      w ≠ 0 ∧ w⁻¹ ∈ Stages.locE C Q ∧ x = t / w := by
  have h : Stages.locE C Q = Statement.RationalCharts.localizationAt C Q := Stages.localizationAt_inverses_eq_localizationAt_fractions C Q hQ
  rw [h]
  exact exists_integral_div_of_etale_localizationAt B0 C hle het Q hQ

set_option maxHeartbeats 800000 in

theorem exists_maximal_integralClosureIn_locE_eq_of_etale (K : IntermediateField k E) (B0 R0 : Subalgebra k K) [IsNoetherianRing B0] (hBR : B0 ≤ R0)
    (C : Subalgebra k E) (hle : Statement.mapToExtension K B0 ≤ C) (het : IsEtaleInclusion hle) (hC : Stages.IsIntClosedInFracE C)
    (Q : Ideal C) (hQ : Q.IsPrime) (hRL : ∀ r ∈ Statement.mapToExtension K R0, r ∈ IntermediateField.adjoin k (C : Set E))
    (hlo : Dominates (Stages.locE C Q) (Statement.mapToExtension K R0)) :
    ∃ M : Ideal (Stages.integralClosureIn K R0 (IntermediateField.adjoin k (C : Set E))), M.IsMaximal ∧
      Stages.locE C Q = Stages.locE (Stages.integralClosureIn K R0 (IntermediateField.adjoin k (C : Set E))) M := by
  haveI := isNoetherianRing_toE K B0
  have hBRE : Statement.mapToExtension K B0 ≤ Statement.mapToExtension K R0 := Subalgebra.map_mono hBR
  refine Stages.exists_maximal_locE_eq_locE_integralClosure C hC Q hQ (Statement.mapToExtension K R0) hRL hlo ?_
  intro x hx
  obtain ⟨t, w, ht, hw, htX, hwX', hw0, hwX, hxe⟩ := exists_integral_div_of_etale_locE (Statement.mapToExtension K B0) C hle het Q hQ x hx
  refine ⟨t, ⟨?_, mem_adjoin_of_mem_locE C Q t htX⟩, w, ⟨?_, mem_adjoin_of_mem_locE C Q w hwX'⟩, hw0, hwX, hxe⟩
  · exact isIntegral_mono_subalgebra' hBRE ht
  · exact isIntegral_mono_subalgebra' hBRE hw

end Foliation.AllRanks.Global.InvariantIdeals
