import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogChartAtPrime
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace LogChart

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization IsLocalRing

variable {p : ℕ} [Fact p.Prime]

theorem logChartExistsOverBase_of_frobeniusLiftBase {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ}
    {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hLocalTilt : LocalTiltExists Λ)
    (hK2 : PBasisOfRegularLocalRing.{u} p) (hN : PBasisSpreadsOut.{u} p) : LogChartExistsOverBase p Λ := by
  intro A _ _ _ _ q _ R0 _ _ _ r x α g1 hα hpg hnn hrsop hdimR
  haveI : IsNoetherianRing Λ := FrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase hB
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Λ A
  have hκ : (frobenius κ p).Finite :=
    MixedTaylorPresentation.PBasisKaehler.finite_frobenius_of_isPBasisOfRing p _ ((isPBasis_iff_isPBasisOfRing _).1 hB.pbasis)
  have hmΛ : ∀ a ∈ maximalIdeal Λ,
      algebraMap A R0 (algebraMap Λ A a) ∈ Ideal.span {algebraMap A R0 (monomial x α)} :=
    fun a ha => hnn a ((mem_maximalIdeal a).1 ha)
  obtain ⟨h0, hh0, Rb, _, _, _, X, eb0, hXr, heb0⟩ := hLocalTilt p κ red e m s t φ hB A q R0 r x α hα hmΛ hrsop hdimR
  exact hasLogChartAtPrime_of_quotientEquiv hK2 hN κ hκ q R0 x α g1 hα hpg hrsop hdimR h0 hh0 Rb X eb0 hXr heb0

theorem logChartExistsOverBase_of_field {k : Type u} [Field k] [CharP k p] (hk : (frobenius k p).Finite)
    (hK2 : PBasisOfRegularLocalRing.{u} p) (hN : PBasisSpreadsOut.{u} p) : LogChartExistsOverBase p k := by
  intro A _ _ _ _ q _ R0 _ _ _ r x α g1 hα hpg _ hrsop hdimR
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let L := Localization.Away (1 : A)
  let eA : A ≃+* L := (IsLocalization.atOne A L).toRingEquiv
  have heA : ∀ a : A, eA a = algebraMap A L a := fun a => (IsLocalization.atOne A L).commutes a
  let eb0 : A ⧸ Ideal.span {monomial x α} ≃+* L ⧸ Ideal.span {algebraMap A L (monomial x α)} :=
    Ideal.quotientEquiv _ _ eA (by rw [Ideal.map_span, Set.image_singleton]; simp [heA])
  have hne := monomial_ne_zero q R0 x α hrsop hdimR
  have hXr : IsSMulRegular A (monomial x α) := fun y z hyz => mul_left_cancel₀ hne hyz
  have h1q : (1 : A) ∉ q := fun h => ‹q.IsPrime›.ne_top ((Ideal.eq_top_iff_one q).2 h)
  refine hasLogChartAtPrime_of_quotientEquiv hK2 hN k hk q R0 x α g1 hα hpg hrsop hdimR 1 h1q A x eb0 hXr ?_
  intro i
  simp only [eb0, Ideal.quotientEquiv_mk]
  rw [heA]

theorem linearIndependent_toCotangent_of_krullDim_eq {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {r : ℕ} (x : Fin r → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) (hnon : (Ideal.span (Set.range x) : Set R) = nonunits R)
    (hdim : ringKrullDim R = r) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) := by
  classical
  let s : Set (maximalIdeal R) := Set.range fun i => (⟨x i, hx i⟩ : maximalIdeal R)
  have hm : Ideal.span (Set.range x) = maximalIdeal R := SetLike.coe_injective (by rw [hnon]; rfl)
  have hsp : Submodule.span R s = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hm
  have htop : Submodule.span (ResidueField R) (Set.range fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) = ⊤ := by
    rw [← (CotangentSpace.span_image_eq_top_iff (R := R)).2 hsp, ← Set.range_comp]
    rfl
  apply linearIndependent_of_top_le_span_of_card_le_finrank htop.ge
  rw [Fintype.card_fin]
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R, hdim] at h1
  exact_mod_cast h1

end LogChart
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
