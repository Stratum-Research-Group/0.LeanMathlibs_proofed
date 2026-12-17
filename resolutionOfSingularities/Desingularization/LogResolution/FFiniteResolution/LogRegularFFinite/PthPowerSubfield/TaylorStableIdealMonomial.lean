import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.HasseSystem
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PBasisTaylorIntegralOfFrobeniusFinite
open scoped BigOperators
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

universe u

theorem laurentMonomial_eq_of_forall_isYVar_eq_zero {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K) {p : Q.TaylorVar → ℤ}
    (hp : ∀ i, Q.isYVar i = true → p i = 0) : Q.laurentMonomial p = laurentMonomial Q.L.e (fun i => p (Sum.inl i)) := by
  rw [TaylorChartData.laurentMonomial_eq_mul_prod_parameters]
  have hz : ∀ j, p (Sum.inr (Sum.inl j)) = 0 := fun j => hp _ rfl
  simp [hz]

theorem eq_spanIn_monomials_of_coeffsIn_taylor {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {R : Subalgebra k K} [IsLocalRing R] [IsNoetherianRing R] {πR : Set K} (L : LogCoordinatesFFinite R πR)
    (τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K) (I : Set K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hTay : IsLogTaylorShape L 1 τ) (hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f))
    (hIdealSubsetRing : I ⊆ R) (hspan : Desingularization.LogRegularModels.spanIn R I = I) (hIst : ∀ f ∈ I, CoeffsIn I (τ f)) :
    I = Desingularization.LogRegularModels.spanIn R (I ∩ {m | ∃ a ∈ L.Q, m = laurentMonomial L.e a}) := by
  have hy : ∀ j, L.y j ≠ 0 := fun j hj => by
    have h := hTay.2.1 j
    rw [hj, map_zero, map_zero, zero_add, map_one, one_mul] at h
    have h2 := congrArg (coeff (Finsupp.single (Sum.inr (Sum.inl j) : Fin L.r ⊕ Fin L.c ⊕ Fin L.d) 1)) h
    rw [map_zero, coeff_X, if_pos rfl] at h2
    exact zero_ne_one h2
  have hB := Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hp : ringExpChar K = p := ringExpChar.eq K p
  let Q : TaylorChartData k K := ⟨R, πR, L, τ, h0, hTay, hK, hy, fun x => hB.isU_iff x⟩
  let J : Ideal R := (Submodule.span R I).comap (Algebra.linearMap R K)
  have hJ : ∀ x : R, x ∈ J ↔ (x : K) ∈ I := by
    intro x
    show (x : K) ∈ (Submodule.span R I : Set K) ↔ _
    rw [show ((Submodule.span R I : Submodule R K) : Set K) = I from hspan]
  have hstab : ∀ N, ∀ f ∈ J, Q.hasseSystem.D N f ∈ J := by
    intro N f hf
    rw [hJ] at hf ⊢
    exact hIst f hf N
  have hEqSpanMonomial := Q.hasseSystem.eq_span_yFree_monomial_of_hasseDeriv_mem (Q.hasseSystem_existsApproxConstantLift p hp) J hstab
  apply Set.Subset.antisymm
  · intro f hf
    have hfJ : (⟨f, hIdealSubsetRing hf⟩ : R) ∈ J := (hJ _).2 hf
    rw [hEqSpanMonomial] at hfJ
    have key : ∀ x ∈ Ideal.span {x | ∃ p, Q.hasseSystem.Valid p ∧ (∀ i, Q.hasseSystem.isY i = true → p i = 0) ∧ Q.hasseSystem.mon p ∈ J ∧
        x = Q.hasseSystem.mon p}, (x : K) ∈ Submodule.span R (I ∩ {m | ∃ a ∈ L.Q, m = laurentMonomial L.e a}) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hp, hpy, hpJ, rfl⟩ := hx
        refine Submodule.subset_span ⟨(hJ _).1 hpJ, fun i => p (Sum.inl i), hp.1, ?_⟩
        show ((Q.monomial p : R) : K) = _
        rw [TaylorChartData.coe_monomial _ hp, laurentMonomial_eq_of_forall_isYVar_eq_zero Q hpy]
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx => exact Submodule.smul_mem _ r hx
    exact key _ hfJ
  · intro f hf
    have hf' : f ∈ (Submodule.span R I : Set K) :=
      Submodule.span_mono Set.inter_subset_left hf
    rwa [show ((Submodule.span R I : Submodule R K) : Set K) = I from hspan] at hf'

theorem isLocalRing_and_isNoetherianRing_of_mem_spec {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K} (hA : A.FG)
    (hR : R ∈ Desingularization.LogRegularModels.spec A) : IsLocalRing R ∧ IsNoetherianRing R := by
  have hB := Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k
  have h1 := hB.spec_iff.1 hR
  refine ⟨hB.loc_iff.1 h1.1, ?_⟩
  obtain ⟨P, _, _, _, hloc⟩ := hB.atPrime h1.2.1 hR
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact @IsLocalization.isNoetherianRing A _ P.primeCompl R _ (Subalgebra.inclusion h1.2.1).toRingHom.toAlgebra
    hloc inferInstance

theorem eq_spanIn_monomials_of_mem_spec {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A R : Subalgebra k K} (hA : A.FG) (hR : R ∈ Desingularization.LogRegularModels.spec A) {πR : Set K} (L : LogCoordinatesFFinite R πR)
    (τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K) (I : Set K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hTay : IsLogTaylorShape L 1 τ) (hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f))
    (hIdealSubsetRing : I ⊆ R) (hspan : Desingularization.LogRegularModels.spanIn R I = I) (hIst : ∀ f ∈ I, CoeffsIn I (τ f)) :
    I = Desingularization.LogRegularModels.spanIn R (I ∩ {m | ∃ a ∈ L.Q, m = laurentMonomial L.e a}) := by
  have h := isLocalRing_and_isNoetherianRing_of_mem_spec hA hR
  haveI := h.1
  haveI := h.2
  exact eq_spanIn_monomials_of_coeffsIn_taylor p L τ I h0 hTay hK hIdealSubsetRing hspan hIst

theorem taylorStableIdealIsMonomial_of_logCoordPBasisTaylorIntegral (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hA : LogChartRing.LogCoordPBasisTaylorIntegral k) :
    LogChartRing.TaylorStableIdealIsMonomial k := by
  intro K _ _ π R hR L τ I h0 hTay hIdealSubsetRing hspan hIst
  have hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f) := (hA K π R hR L).2.2 τ ⟨h0, hTay⟩
  have hB := Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k
  have hpt := hB.pt hR
  haveI : IsLocalRing R := hB.loc_iff.1 hpt.1
  haveI : IsNoetherianRing R := hpt.2.2.2.1
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact eq_spanIn_monomials_of_coeffsIn_taylor p L τ I h0 hTay hK hIdealSubsetRing hspan hIst

theorem taylorStableIdealIsMonomial_of_frobeniusFinite (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] : LogChartRing.TaylorStableIdealIsMonomial k :=
  taylorStableIdealIsMonomial_of_logCoordPBasisTaylorIntegral k p (logCoordPBasisTaylorIntegral_of_frobeniusFinite k p)

theorem taylorStableIdealIsMonomial_of_fFiniteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : LogChartRing.TaylorStableIdealIsMonomial k := by
  have h := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨h.1⟩
  haveI : CharP k (ringExpChar k) := h.2
  exact taylorStableIdealIsMonomial_of_frobeniusFinite k (ringExpChar k)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
