import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.MonomialQuotientEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemCompInjective
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LocalTiltPresentation

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

universe u

theorem exists_mul_eq_mul_of_algebraMap_mem_span_atPrime {A : Type u} [CommRing A] [IsDomain A] (q : Ideal A) [q.IsPrime] {R0 : Type u}
    [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q] {a y : A}
    (h : algebraMap A R0 a ∈ Ideal.span {algebraMap A R0 y}) : ∃ v ∉ q, ∃ d, v * a = y * d := by
  obtain ⟨r1, hr1⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨⟨d, v⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl r1
  have h2 : algebraMap A R0 (d * y) = algebraMap A R0 (a * v) := by
    have := congrArg (· * algebraMap A R0 v) hr1
    simp only at this
    rw [map_mul, map_mul, ← this, mul_right_comm, IsLocalization.mk'_spec]
  refine ⟨v, v.2, d, ?_⟩
  rw [mul_comm, ← eq_of_algebraMap_atPrime_eq q h2, mul_comm]

theorem localTiltExists (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : CompletedCoordinateChart.LocalTiltExists Λ := by
  intro p _ κ _ _ red e m s t φ hW A _ _ _ _ q _ R0 _ _ _ r x α hα hm hspan hdim
  classical
  haveI := hW.noeth
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Λ A
  haveI : IsNoetherianRing R0 := IsLocalization.isNoetherianRing q.primeCompl R0 ‹_›
  haveI : IsLocalRing R0 := IsLocalization.AtPrime.isLocalRing R0 q
  have hmax : Ideal.span (Set.range fun i => algebraMap A R0 (x i)) = maximalIdeal R0 :=
    SetLike.coe_injective (by rw [hspan]; ext y; exact (mem_maximalIdeal y).symm)
  have hle : (maximalIdeal R0).spanFinrank ≤ r := by
    rw [← hmax]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by simp [Set.ncard_univ])
  haveI hreg : IsRegularLocalRing R0 :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R0 (by rw [hdim]; exact_mod_cast hle)
  have hfr : (maximalIdeal R0).spanFinrank = r := by
    have := (isRegularLocalRing_iff R0).mp hreg
    rw [hdim] at this; exact_mod_cast this
  have hpart : IsPartRegularSystemOfParameters (fun i => algebraMap A R0 (x i)) :=
    isPartRegularSystemOfParameters_of_span_eq_maximalIdeal _ ∅ (by simpa using hmax) (by simp [hfr])
  set S : Finset (Fin r) := Finset.univ.filter fun i => α i ≠ 0 with hS
  set ι : Fin S.card → Fin r := fun j => S.orderEmbOfFin rfl j with hι_def
  have hιinj : Function.Injective ι := (S.orderEmbOfFin rfl).injective
  have hιS : ∀ j, ι j ∈ S := fun j => S.orderEmbOfFin_mem rfl j
  have hια : ∀ j, 1 ≤ α (ι j) := fun j => by
    have := hιS j; rw [hS, Finset.mem_filter] at this; omega
  have hsupp : ∀ i, α i ≠ 0 → ∃ j, ι j = i := by
    intro i hi
    have : i ∈ (Set.range (S.orderEmbOfFin rfl)) := by
      rw [Finset.range_orderEmbOfFin]; simp [hS, hi]
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hj⟩
  have hn : 0 < S.card := by
    obtain ⟨i, hi⟩ := hα
    exact Finset.card_pos.mpr ⟨i, by simp [hS, hi]⟩
  have hx : IsPartRegularSystemOfParameters (fun j => algebraMap A R0 (x (ι j))) :=
    partRegularSystemCompInjective R0 r S.card (fun i => algebraMap A R0 (x i)) ι hιinj hpart
  have hyA : CompletedCoordinateChart.monomial x α = ∏ j, x (ι j) ^ α (ι j) := prod_pow_eq_prod_pow_comp_of_injective x α ι hιinj hsupp
  have hyR : algebraMap A R0 (CompletedCoordinateChart.monomial x α) = ∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j) := by
    rw [hyA, map_prod]; simp only [map_pow]
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (maximalIdeal Λ) : (maximalIdeal Λ).FG)
  have hTu : ∀ a ∈ T, ∃ v ∉ q, ∃ d, v * algebraMap Λ A a = CompletedCoordinateChart.monomial x α * d := fun a ha =>
    exists_mul_eq_mul_of_algebraMap_mem_span_atPrime q (hm a (hT ▸ Submodule.subset_span ha))
  choose! v hvq d hd using hTu
  obtain ⟨h0, hh0def⟩ : ∃ h0 : A, h0 = ∏ a ∈ T, v a := ⟨_, rfl⟩
  have hh0 : h0 ∉ q := fun hmem => by
    rw [hh0def] at hmem
    obtain ⟨a, ha, hv⟩ := (Ideal.IsPrime.prod_mem_iff (p := q)).mp hmem
    exact hvq a ha hv
  have hmC : ∀ a ∈ maximalIdeal Λ, algebraMap A (Localization.Away h0) (algebraMap Λ A a) ∈
      Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)} := by
    intro a ha
    rw [← hT] at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      have hvU : IsUnit (algebraMap A (Localization.Away h0) (v a)) :=
        IsLocalization.Away.isUnit_of_dvd (S := Localization.Away h0) h0
          (hh0def ▸ Finset.dvd_prod_of_mem v ha)
      obtain ⟨w, hw⟩ := hvU.exists_left_inv
      have : algebraMap A (Localization.Away h0) (algebraMap Λ A a) =
          w * algebraMap A (Localization.Away h0) (d a) * algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α) := by
        rw [mul_assoc, mul_comm (algebraMap A _ (d a)), ← map_mul, ← hd a ha, map_mul, ← mul_assoc, hw, one_mul]
      rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add]; exact Ideal.add_mem _ ha hb
    | smul c a _ ha => rw [smul_eq_mul, map_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
  letI : Algebra Λ κ := red.toAlgebra
  have hkerC : RingHom.ker red ≤ RingHom.ker (algebraMap Λ (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)})) := by
    rw [hW.red_ker]; intro a ha
    rw [RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap,
      IsScalarTower.algebraMap_apply Λ A (Localization.Away h0), Ideal.Quotient.eq_zero_iff_mem]
    exact hmC a ha
  obtain ⟨kC, hkC⟩ : ∃ kC : κ →+* (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)}), ∀ a, kC (red a) = algebraMap Λ (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)}) a :=
    ⟨(RingHom.liftOfSurjective red hW.red_surj) ⟨_, hkerC⟩,
      fun a => RingHom.liftOfSurjective_comp_apply red hW.red_surj _ a⟩
  letI : Algebra κ (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)}) := kC.toAlgebra
  haveI : IsScalarTower Λ κ (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)}) := IsScalarTower.of_algebraMap_eq fun a => (hkC a).symm
  haveI : Algebra.FiniteType κ (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)}) := Algebra.FiniteType.of_restrictScalars_finiteType Λ κ _
  have hkerM : RingHom.ker red ≤ RingHom.ker ((Ideal.Quotient.mk (Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)})).comp
      ((algebraMap A R0).comp (algebraMap Λ A))) := by
    rw [hW.red_ker]; intro a ha
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← hyR]
    exact hm a ha
  obtain ⟨kM, hkM⟩ : ∃ kM : κ →+* (R0 ⧸ Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)}), ∀ a, kM (red a) = Ideal.Quotient.mk _ (algebraMap A R0 (algebraMap Λ A a)) :=
    ⟨(RingHom.liftOfSurjective red hW.red_surj) ⟨_, hkerM⟩,
      fun a => RingHom.liftOfSurjective_comp_apply red hW.red_surj _ a⟩
  letI : Algebra κ (R0 ⧸ Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)}) := kM.toAlgebra
  have hh0U : IsUnit (algebraMap A R0 h0) := IsLocalization.map_units R0 (⟨h0, hh0⟩ : q.primeCompl)
  obtain ⟨CMr, hCMr⟩ : ∃ CMr : (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)}) →+* (R0 ⧸ Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)}),
      ∀ b, CMr (Ideal.Quotient.mk _ (algebraMap A _ b)) = Ideal.Quotient.mk _ (algebraMap A R0 b) := by
    refine ⟨Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp
      (IsLocalization.Away.lift (S := Localization.Away h0) h0 hh0U)) ?_, fun b => ?_⟩
    · intro c0 hc0
      obtain ⟨c1, rfl⟩ := Ideal.mem_span_singleton'.mp hc0
      rw [RingHom.comp_apply, map_mul, IsLocalization.Away.lift_eq, map_mul, hyR,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero]
    · rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, IsLocalization.Away.lift_eq]
  have hCMalg : ∀ c : κ, CMr (algebraMap κ (Localization.Away h0 ⧸ Ideal.span {algebraMap A (Localization.Away h0) (CompletedCoordinateChart.monomial x α)}) c) = algebraMap κ (R0 ⧸ Ideal.span {∏ j, algebraMap A R0 (x (ι j)) ^ α (ι j)}) c := by
    intro c
    obtain ⟨a, rfl⟩ := hW.red_surj c
    show CMr (kC (red a)) = kM (red a)
    rw [hkC, hkM, ← Ideal.Quotient.mk_algebraMap,
      IsScalarTower.algebraMap_apply Λ A (Localization.Away h0), hCMr]
  exact exists_finiteType_isSMulRegular_monomial_quotient_equiv q x α hn ι hιinj hια hsupp hx h0 hh0 { CMr with commutes' := hCMalg } hCMr

end LocalTiltPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
