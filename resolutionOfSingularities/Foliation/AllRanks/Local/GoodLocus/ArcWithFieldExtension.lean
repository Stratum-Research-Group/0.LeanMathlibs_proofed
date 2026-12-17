import Mathlib
import Foliation.AllRanks.Local.GoodLocus.CohenChartAtClosedPoint

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing

theorem exists_powerSeries_fin_one_embedding (k : Type u) [Field k] :
    ∃ e : MvPowerSeries (Fin 1) k →ₐ[k] PowerSeries k, Function.Injective e ∧
      e (MvPowerSeries.X 0) = PowerSeries.X := by
  have ha : MvPowerSeries.HasSubst (fun _ : Fin 1 => (PowerSeries.X : PowerSeries k)) :=
    ⟨fun _ => by
      show IsNilpotent (MvPowerSeries.constantCoeff (MvPowerSeries.X () : MvPowerSeries Unit k))
      simp, fun d => Set.toFinite _⟩
  have hb : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) k)) :=
    ⟨fun _ => by simp, fun d => Set.toFinite _⟩
  refine ⟨MvPowerSeries.substAlgHom ha, ?_, MvPowerSeries.substAlgHom_X ha 0⟩
  have hinv : ∀ f, MvPowerSeries.substAlgHom hb (MvPowerSeries.substAlgHom ha f) = f := by
    intro f
    simp only [MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_comp_subst_apply ha hb]
    have e2 : (fun s : Fin 1 => MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) k))
        (PowerSeries.X : PowerSeries k)) = MvPowerSeries.X := by
      funext s
      rw [Subsingleton.elim s 0]
      exact MvPowerSeries.subst_X hb ()
    rw [e2, MvPowerSeries.subst_self]
    rfl
  exact Function.LeftInverse.injective hinv

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem exists_laurent_embedding_of_maximal (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Ring.DimensionLEOne A] (M : Ideal A) [M.IsMaximal] (hM : M ≠ ⊥)
    (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] :
    ∃ (χ : L →+* LaurentSeries k) (ψ : A →ₐ[k] PowerSeries k),
      (∀ a, χ (algebraMap K L (algebraMap A K a)) = HahnSeries.ofPowerSeries ℤ k (ψ a)) ∧
      Function.Injective ψ ∧ (∀ a ∈ M, PowerSeries.constantCoeff (ψ a) = 0) := by
  classical
  obtain ⟨d, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin d) k
  letI : Algebra P A := g.toRingHom.toAlgebra
  haveI : Module.Finite P A := hgfin
  letI : Algebra P K := ((algebraMap A K).comp (algebraMap P A)).toAlgebra
  haveI : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq' rfl
  haveI : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 hginj
  haveI : FaithfulSMul P K :=
    (faithfulSMul_iff_algebraMap_injective P K).2 ((IsFractionRing.injective A K).comp hginj)
  letI : Algebra (FractionRing P) K := FractionRing.liftAlgebra P K
  haveI : IsScalarTower P (FractionRing P) K := FractionRing.isScalarTower_liftAlgebra P K
  haveI : Algebra.IsIntegral P A := Algebra.IsIntegral.of_finite P A
  haveI : FiniteDimensional (FractionRing P) K := Module.Finite.of_isLocalization P A (nonZeroDivisors P)
  letI : Algebra (FractionRing P) L := ((algebraMap K L).comp (algebraMap (FractionRing P) K)).toAlgebra
  haveI : IsScalarTower (FractionRing P) K L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : FiniteDimensional (FractionRing P) L := Module.Finite.trans K L
  letI : Algebra P L := ((algebraMap K L).comp (algebraMap P K)).toAlgebra
  haveI : IsScalarTower P K L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower P (FractionRing P) L := IsScalarTower.of_algebraMap_eq fun x => by
    have h := IsScalarTower.algebraMap_apply P (FractionRing P) K x
    show algebraMap K L (algebraMap P K x) = _
    rw [h]; rfl
  haveI : CharZero (FractionRing P) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing P)).injective
  haveI : Algebra.IsSeparable (FractionRing P) L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let C := integralClosure P L
  haveI : IsNoetherianRing C := IsIntegralClosure.isNoetherianRing P (FractionRing P) L C
  haveI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension (FractionRing P) L
  let φA : A →+* L := (algebraMap K L).comp (algebraMap A K)
  have hφAinj : Function.Injective φA := (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  letI : Algebra A L := φA.toAlgebra
  haveI : IsScalarTower P A L := IsScalarTower.of_algebraMap_eq fun x => rfl
  have hint : ∀ a : A, φA a ∈ C := fun a =>
    (Algebra.IsIntegral.isIntegral (R := P) a).map (IsScalarTower.toAlgHom P A L)
  let aC : A →+* C := φA.codRestrict C hint
  have haCinj : Function.Injective aC := fun a b h => hφAinj (congrArg Subtype.val h)
  letI : Algebra A C := aC.toAlgebra
  haveI : IsScalarTower P A C := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext rfl
  haveI : Algebra.IsIntegral A C := ⟨fun c => (Algebra.IsIntegral.isIntegral (R := P) c).tower_top⟩
  haveI : Ring.DimensionLEOne C := Ring.DimensionLEOne.of_isIntegral A C
  haveI : IsDedekindDomain C :=
    { (inferInstance : IsNoetherianRing C), (inferInstance : Ring.DimensionLEOne C),
      (isIntegrallyClosed_iff L).mpr fun {x} hx =>
        ⟨IsIntegralClosure.mk' C x (isIntegral_trans (R := P) _ hx), IsIntegralClosure.algebraMap_mk' _ _ _⟩ with :
      IsDedekindDomain C }

  have hker : RingHom.ker (algebraMap A C) ≤ M := by
    intro a ha
    rw [RingHom.mem_ker] at ha
    rw [haCinj (ha.trans (map_zero aC).symm)]
    exact zero_mem _
  obtain ⟨m, hmmax, hmc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral M hker
  have hm0 : m ≠ ⊥ := by
    rintro rfl
    apply hM
    rw [← hmc]
    ext a
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun h => haCinj (h.trans (map_zero aC).symm), fun h => by rw [h, map_zero]⟩
  let R := Localization.AtPrime m
  haveI : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hm0 R
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hspan : Ideal.span (Set.range fun _ : Fin 1 => π) = maximalIdeal R := by
    rw [Set.range_const, hπ.maximalIdeal_eq]
  letI : Algebra k C := ((algebraMap P C).comp (algebraMap k P)).toAlgebra
  haveI : IsScalarTower k P C := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Module.Finite P C := IsIntegralClosure.finite P (FractionRing P) L C
  haveI : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := P) inferInstance inferInstance
  have hres := exists_sub_algebraMap_mem_maximalIdeal_atClosedPoint (k := k) (B := C) m
  have hdim : ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one]; simp
  let ι := cohenChart hspan hres hdim
  have hιinj : Function.Injective ι := cohenChart_injective hspan hres hdim
  have hιπ : ι π = MvPowerSeries.X 0 := cohenChart_coord hspan hres hdim 0
  obtain ⟨e, he_inj, heX⟩ := exists_powerSeries_fin_one_embedding k
  let ι1 : R →ₐ[k] PowerSeries k := e.comp ι
  have hι1inj : Function.Injective ι1 := he_inj.comp hιinj
  have hι1m : ∀ z ∈ maximalIdeal R, PowerSeries.constantCoeff (ι1 z) = 0 := by
    intro z hz
    rw [hπ.maximalIdeal_eq] at hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    simp only [ι1, map_mul, AlgHom.comp_apply, hιπ, heX, PowerSeries.constantCoeff_X, mul_zero]
  have hCR : Function.Injective (algebraMap C R) :=
    IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors m)
  let θC : C →+* LaurentSeries k :=
    (HahnSeries.ofPowerSeries ℤ k).comp (ι1.toRingHom.comp (algebraMap C R))
  have hθC : Function.Injective θC :=
    (HahnSeries.ofPowerSeries_injective).comp (hι1inj.comp hCR)
  let χ : L →+* LaurentSeries k := IsFractionRing.lift hθC
  have hkC : ∀ c : k, aC (algebraMap k A c) = algebraMap k C c := fun c => by
    apply Subtype.ext
    show φA (algebraMap k A c) = algebraMap P L (algebraMap k P c)
    rw [← g.commutes c]
    rfl
  let ψ : A →ₐ[k] PowerSeries k :=
    { toRingHom := ι1.toRingHom.comp ((algebraMap C R).comp aC)
      commutes' := fun c => by
        show ι1 (algebraMap C R (aC (algebraMap k A c))) = algebraMap k (PowerSeries k) c
        rw [hkC, ← IsScalarTower.algebraMap_apply, AlgHom.commutes] }
  refine ⟨χ, ψ, fun a => ?_, ?_, fun a ha => ?_⟩
  · show χ (algebraMap C L (aC a)) = _
    rw [IsFractionRing.lift_algebraMap]
    rfl
  · exact hι1inj.comp (hCR.comp haCinj)
  · have h1 : aC a ∈ m := by
      have : a ∈ Ideal.under A m := hmc ▸ ha
      exact this
    exact hι1m _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff R m _).2 h1)

end Foliation.AllRanks.Local.GoodLocus
