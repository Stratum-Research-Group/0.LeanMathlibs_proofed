import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.RegularityAlongSmooth.BaseAndFiberCriterion
import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.FunctorialResolution.KaehlerRank.DomainNeighbourhoods
universe u

section

open IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.isDomain_localization_of_unramified_flat {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A'] [IsNoetherianRing A]
    [IsNoetherianRing A'] [Module.Flat A A'] [Algebra.FormallyUnramified A A'] [Algebra.FiniteType A A']
    (IS : Ideal A) [IS.IsPrime] (P : Ideal A') [P.IsPrime] (hP : P.comap (algebraMap A A') = IS)
    (hreg : IsRegularLocalRing (Localization.AtPrime IS)) : IsDomain (Localization.AtPrime P) := by
  have : P.LiesOver IS := ⟨hP.symm⟩
  let _ := Localization.AtPrime.algebraOfLiesOver IS P
  have : IsNoetherianRing (Localization.AtPrime IS) :=
    IsLocalization.isNoetherianRing IS.primeCompl _ inferInstance
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : Algebra.EssFiniteType A (Localization.AtPrime P) := .comp A A' _
  have : Algebra.EssFiniteType (Localization.AtPrime IS) (Localization.AtPrime P) := .of_comp A _ _
  have : Algebra.FormallyUnramified A (Localization.AtPrime P) := .comp _ A' _
  have : Algebra.FormallyUnramified (Localization.AtPrime IS) (Localization.AtPrime P) :=
    .of_restrictScalars A _ _
  have : IsLocalHom (algebraMap (Localization.AtPrime IS) (Localization.AtPrime P)) := by
    rw [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq]; infer_instance
  have hfield := Algebra.FormallyUnramified.isField_quotient_map_maximalIdeal
    (R := Localization.AtPrime IS) (S := Localization.AtPrime P)
  let _ := hfield.toField
  have h1 : IsRegularLocalRing (Localization.AtPrime P ⧸ (maximalIdeal (Localization.AtPrime IS)).map
      (algebraMap (Localization.AtPrime IS) (Localization.AtPrime P))) := inferInstance
  have h2 := (_root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.regular_iff_base_and_fiber _root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber IS P h1).mp hreg
  exact _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.exists_not_mem_mul_eq_zero_of_map_eq_zero {R : Type u} [CommRing R] [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] :
    ∃ g : R, g ∉ P ∧ ∀ y : R, algebraMap R (Localization.AtPrime P) y = 0 → g * y = 0 := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (RingHom.ker (algebraMap R (Localization.AtPrime P))) :
    Submodule.FG _)
  have h : ∀ x ∈ S, ∃ c : R, c ∉ P ∧ c * x = 0 := by
    intro x hx
    have hx' : x ∈ RingHom.ker (algebraMap R (Localization.AtPrime P)) := hS ▸ Submodule.subset_span hx
    obtain ⟨⟨c, hc⟩, hcx⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ x).1 hx'
    exact ⟨c, hc, hcx⟩
  choose c hcP hcx using h
  refine ⟨∏ x ∈ S.attach, c x.1 x.2, ?_, ?_⟩
  · show _ ∈ P.primeCompl
    exact prod_mem fun x _ => hcP x.1 x.2
  · intro y hy
    have hy' : y ∈ Submodule.span R (S : Set R) := by rw [hS]; exact hy
    refine Submodule.span_induction (p := fun z _ => (∏ x ∈ S.attach, c x.1 x.2) * z = 0) ?_ ?_ ?_ ?_ hy'
    · intro x hx
      obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun x : S => c x.1 x.2) (Finset.mem_attach S ⟨x, hx⟩)
      rw [he, mul_comm, ← mul_assoc, mul_comm x, hcx x hx, zero_mul]
    · exact mul_zero _
    · intro a b _ _ ha hb
      rw [mul_add, ha, hb, add_zero]
    · intro a b _ hb
      rw [smul_eq_mul, mul_left_comm, hb, mul_zero]

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.isDomain_away_of_isDomain_localization {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime] [IsDomain (Localization.AtPrime P)]
    (h : R) (hh : h ∉ P) (hk : ∀ y : R, algebraMap R (Localization.AtPrime P) y = 0 → h * y = 0) :
    IsDomain (Localization.Away h) := by
  have hu : IsUnit (algebraMap R (Localization.AtPrime P) h) :=
    IsLocalization.map_units (Localization.AtPrime P) (⟨h, hh⟩ : P.primeCompl)
  let f : Localization.Away h →+* Localization.AtPrime P := IsLocalization.Away.lift h hu
  have hf : ∀ a : R, f (algebraMap R _ a) = algebraMap R _ a := IsLocalization.Away.lift_eq h hu
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (Submonoid.powers h) x
    have hsu : IsUnit (algebraMap R (Localization.Away h) s) := IsLocalization.map_units _ s
    have h1 : f (algebraMap R _ a) = 0 := by rw [← has, map_mul, hx, zero_mul]
    rw [hf] at h1
    have h2 : algebraMap R (Localization.Away h) (h * a) = 0 := by rw [hk a h1, map_zero]
    rw [map_mul] at h2
    have h3 : algebraMap R (Localization.Away h) a = 0 :=
      (IsLocalization.Away.algebraMap_isUnit h).mul_right_eq_zero.mp h2
    rw [h3] at has
    exact hsu.mul_left_eq_zero.mp has
  exact hinj.isDomain f

end

end Desingularization.FunctorialResolution.KaehlerRank.DomainNeighbourhoods
