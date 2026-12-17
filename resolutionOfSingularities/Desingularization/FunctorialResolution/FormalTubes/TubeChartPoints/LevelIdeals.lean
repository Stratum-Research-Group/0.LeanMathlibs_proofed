import Desingularization.FunctorialResolution.FormalTubes.LiftOfGenerators.JacobianChart
import Desingularization.FunctorialResolution.FormalTubes.ChartProperties
import Desingularization.FunctorialResolution.FormalTubes.FittingPrimes.JacobianDeterminants
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B}
  {A : Type u} [CommRing A] [Algebra k A]

theorem algebraMap_T_regular_targetChart (E : EtaleCoordinateChart F A) (δ : A) :
    algebraMap B (E.fittingChart δ) F.parameter ∈ nonZeroDivisors (E.fittingChart δ) ∧
      IntegrallyClosedAtParameter (algebraMap B (E.fittingChart δ) F.parameter) := by
  set L := Localization.Away (F.parameter * E.restriction δ)
  have hunit : IsUnit (algebraMap B L F.parameter) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := L) (F.parameter * E.restriction δ)
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hinj : Function.Injective (algebraMap (E.fittingChart δ) L) := Subtype.val_injective
  have hT : algebraMap (E.fittingChart δ) L (algebraMap B (E.fittingChart δ) F.parameter) =
      algebraMap B L F.parameter := rfl
  refine ⟨?_, ?_⟩
  · have key : ∀ x : E.fittingChart δ, x * algebraMap B (E.fittingChart δ) F.parameter = 0 → x = 0 := by
      intro x hx
      apply hinj
      have h := congrArg (algebraMap (E.fittingChart δ) L) hx
      rw [map_mul, hT, map_zero] at h
      rw [map_zero]
      exact hunit.mul_left_eq_zero.1 h
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun x hx => key x ((mul_comm x _).trans hx), key⟩
  · refine integrallyClosedAlongParameter_of_integrallyClosed hinj ?_ _ (by rw [hT]; exact hunit)
    intro x hx
    exact exists_integralClosure_of_isIntegral _ x hx

theorem smallIdeal_le_levelIdeal (E : EtaleCoordinateChart F A) (N : ℕ) : E.newtonIdeal N ≤ E.vanishingIdeal N := by
  rw [EtaleCoordinateChart.newtonIdeal, Ideal.span_le]
  intro x hx
  rw [EtaleCoordinateChart.newtonEntries] at hx
  obtain ⟨g, hg, J, i, rfl⟩ := hx
  rw [SetLike.mem_coe, EtaleCoordinateChart.newtonVector]
  simp only [Matrix.mulVec, dotProduct]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hg j)

theorem exists_T_pow_mul_of_mem_levelIdeal {E : EtaleCoordinateChart F A} {N : ℕ} {a : A} (ha : a ∈ E.vanishingIdeal N) : ∃ b, E.restriction a = F.parameter ^ N * b := by
  rw [EtaleCoordinateChart.vanishingIdeal, Ideal.mem_comap, Ideal.mem_span_singleton] at ha
  exact ha

private lemma parameter_pow_mem_fittingIdealOfFamily (F : GenericallySmoothFamily k B) :
    F.parameter ^ F.fittingExponent ∈ fittingIdealOfFamily F :=
  F.9

theorem map_mem_fittingIdeal_of_mem_jacobian (E : EtaleCoordinateChart F A) {N : ℕ} (hN : F.fittingExponent < N) {a : A} (ha : a ∈ E.jacobianIdeal N) : E.restriction a ∈ fittingIdealOfFamily F := by
  have hle : E.jacobianIdeal N ≤ (fittingIdealOfFamily F).comap E.restriction := by
    have hfit : fittingIdealOfFamily F =
        Ideal.span (E.restriction '' E.jacobianDets N) ⊔ Ideal.span {F.parameter ^ N} :=
      FittingPrimes.fittingIdeal_eq_sup_jacobianDets E hN
    rw [EtaleCoordinateChart.jacobianIdeal]
    refine sup_le (sup_le ?_ ?_) ?_
    · intro x hx
      obtain ⟨b, hb⟩ := exists_T_pow_mul_of_mem_levelIdeal hx
      rw [Ideal.mem_comap, hb, hfit]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · rw [Ideal.span_le]
      intro x hx
      rw [SetLike.mem_coe, Ideal.mem_comap, hfit]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨x, hx, rfl⟩)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
        E.restriction_parameter, pow_succ]
      exact Ideal.mul_mem_right _ _ (parameter_pow_mem_fittingIdealOfFamily F)
  exact hle ha

theorem exists_restriction_ringHom (E : EtaleCoordinateChart F A) (N M₄ M : ℕ) (δ : A) (hN : F.fittingExponent < N) (hMN : M + F.fittingExponent ≤ N) :
    ∃ β : E.ambientChart N M₄ M δ →+* E.fittingChart δ,
      ∀ a, β (algebraMap A (E.ambientChart N M₄ M δ) a) = algebraMap B (E.fittingChart δ) (E.restriction a) := by
  have h1 := algebraMap_T_regular_targetChart E δ
  have hP := (fittingChartProperties k B F A E δ).1
  have hTe := parameter_pow_mem_fittingIdealOfFamily F
  let y : A →+* E.fittingChart δ := (algebraMap B (E.fittingChart δ)).comp E.restriction.toRingHom
  have hy : ∀ a, y a = algebraMap B (E.fittingChart δ) (E.restriction a) := fun _ => rfl
  have hyT : y E.parameter = algebraMap B (E.fittingChart δ) F.parameter := by
    rw [hy, E.restriction_parameter]
  have hV : ∀ a ∈ E.vanishingIdeal M₄, y E.parameter ^ M₄ ∣ y a := by
    intro a ha
    obtain ⟨b, hb⟩ := exists_T_pow_mul_of_mem_levelIdeal ha
    refine ⟨algebraMap B _ b, ?_⟩
    rw [hyT, hy, hb, map_mul, map_pow]
  have hJ : ∀ a ∈ E.jacobianIdeal N, y δ ∣ y a := by
    intro a ha
    rw [hy, hy]
    exact hP _ (map_mem_fittingIdeal_of_mem_jacobian E hN ha)
  have hNw : ∀ a ∈ E.newtonIdeal N, y E.parameter ^ M * y δ ∣ y a := by
    intro a ha
    obtain ⟨b, hb⟩ := exists_T_pow_mul_of_mem_levelIdeal (smallIdeal_le_levelIdeal E N ha)
    have hsplit : F.parameter ^ (N - M) =
        F.parameter ^ F.fittingExponent * F.parameter ^ (N - M - F.fittingExponent) := by
      rw [← pow_add]
      congr 1
      omega
    have hmem : F.parameter ^ (N - M) * b ∈ fittingIdealOfFamily F := by
      rw [hsplit, mul_assoc]
      exact Ideal.mul_mem_right _ _ hTe
    obtain ⟨c, hc⟩ := hP _ hmem
    refine ⟨c, ?_⟩
    have hN' : F.parameter ^ N = F.parameter ^ M * F.parameter ^ (N - M) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hyT, hy, hy, hb, hN', mul_assoc, map_mul, map_pow, hc, mul_assoc]
  obtain ⟨β, hβ⟩ := jacobianChartLift k B F A E N M₄ M δ (E.fittingChart δ) y (hyT ▸ h1.1) (hyT ▸ h1.2)
    hV hJ hNw
  exact ⟨β, fun a => (RingHom.congr_fun hβ a).trans (hy a)⟩

theorem homSupNorm_map {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {κ : Type u} [Field κ]
    [Algebra k κ] (σ : R →+* R') (η : R' →ₐ[k] HahnRing κ) (ξ : R →ₐ[k] HahnRing κ) (hξ : ∀ x, ξ x = η (σ x)) (I : Ideal R) :
    setNorm η (↑(I.map σ) : Set R') = setNorm ξ (↑I : Set R) := by
  have hbdd : ∀ (z : R →ₐ[k] HahnRing κ) (S : Set R), BddAbove ((fun a => hahnNorm (z a)) '' S) :=
    fun z S => ⟨1, by rintro _ ⟨a, _, rfl⟩; exact HahnNorm.hahnNorm_le_one _⟩
  have hbdd' : ∀ (S : Set R'), BddAbove ((fun a => hahnNorm (η a)) '' S) :=
    fun S => ⟨1, by rintro _ ⟨a, _, rfl⟩; exact HahnNorm.hahnNorm_le_one _⟩
  rw [setNorm, setNorm]
  apply le_antisymm
  · refine csSup_le ⟨_, 0, Ideal.zero_mem _, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hM : 0 ≤ sSup ((fun a => hahnNorm (ξ a)) '' (↑I : Set R)) :=
      le_csSup_of_le (hbdd _ _) ⟨0, I.zero_mem, rfl⟩ (HahnNorm.hahnNorm_nonneg _)
    refine FittingPrimes.hahnNorm_le_of_mem_span η (σ '' I) _ hM ?_ hz
    rintro _ ⟨a, ha, rfl⟩
    rw [← hξ]
    exact le_csSup (hbdd _ _) ⟨a, ha, rfl⟩
  · refine csSup_le ⟨_, 0, I.zero_mem, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    simp only
    rw [hξ]
    exact le_csSup (hbdd' _) ⟨σ a, Ideal.mem_map_of_mem σ ha, rfl⟩

end Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints
