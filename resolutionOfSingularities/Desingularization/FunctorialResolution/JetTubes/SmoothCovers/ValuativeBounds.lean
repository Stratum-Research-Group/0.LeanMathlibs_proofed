import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCovers

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution Polynomial

theorem mem_of_valuative_bound {k P : Type u} [Field k] [CommRing P] [Algebra k P] (T : P) (aa : Ideal P)
    [IsNoetherianRing P] [IsIntegrallyClosed P] [Algebra.FiniteType k P] (hT : T ∈ nonZeroDivisors P)
    {m : ℕ} (hm : T ^ m ∈ aa) (hicl : Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal aa ≤ aa) (x : P)
    (hx : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : P →ₐ[k] HahnRing κ, 0 < hahnNorm (y T) →
      hahnNorm (y T) < 1 → hahnNorm (y x) ≤ setNorm y (aa : Set P)) : x ∈ aa := by
  have hOF : HahnNormProperties.{u} := Desingularization.FunctorialResolution.FormalTubes.hahnNorm_properties
  have key := valuative_criterion_integralClosure k P T (aa ⊔ Ideal.span {x}) aa ‹IsNoetherianRing P›
    ‹IsIntegrallyClosed P› ‹Algebra.FiniteType k P› hT ⟨m, Ideal.mem_sup_left hm⟩ ⟨m, hm⟩
  have hsub : ((aa ⊔ Ideal.span {x} : Ideal P) : Set P) ⊆ integralClosureOfIdeal aa := by
    refine key.mp ?_
    intro κ _ _ hκ y
    have hpos : 0 < hahnNorm (y.toAlgHom T) := by
      rw [Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_of_ne_zero y.parameter_ne_zero]
      exact Real.exp_pos _
    have hxb : hahnNorm (y.toAlgHom x) ≤ FormalTubes.supNorm y (aa : Set P) :=
      hx κ hκ y.toAlgHom hpos y.hahnNorm_parameter_lt_one
    apply ValuativeCriterion.supNorm_le y
    intro a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hc
    have h1 := ValuativeCriterion.hahnNorm_apply_le_supNorm hOF y aa hb
    have h2 : hahnNorm (y.toAlgHom (r * x)) ≤ FormalTubes.supNorm y (aa : Set P) := by
      rw [map_mul, ValuativeCriterion.hahnNorm_mul hOF]
      calc hahnNorm (y.toAlgHom r) * hahnNorm (y.toAlgHom x) ≤ 1 * hahnNorm (y.toAlgHom x) :=
            mul_le_mul_of_nonneg_right (ValuativeCriterion.hahnNorm_le_one hOF _)
              (ValuativeCriterion.hahnNorm_nonneg hOF _)
        _ ≤ _ := by rw [one_mul]; exact hxb
    rw [map_add]
    exact (ValuativeCriterion.hahnNorm_add_le_max hOF _ _).trans (max_le h1 h2)
  have hxi : x ∈ integralClosureOfIdeal aa :=
    hsub (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
  apply hicl
  rw [Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureIdeal_iff]
  obtain ⟨n, c, -, hc, he⟩ := hxi
  exact ⟨n, c, hc, he⟩

theorem integralClosure_integralClosureIdeal_subset {R : Type u} [CommRing R] (I : Ideal R) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal I) ⊆ (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal I : Set R) := by
  intro x hx
  set J := Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal I with hJ
  set T := integralClosure (reesAlgebra I) R[X] with hT
  have hle : ∀ p ∈ reesAlgebra J, p ∈ T := by
    intro p hp
    have hadj : reesAlgebra J ≤ T.restrictScalars R := by
      rw [← adjoin_monomial_eq_reesAlgebra]
      apply Algebra.adjoin_le
      rintro _ ⟨j, hj, rfl⟩
      exact hj
    exact hadj hp
  let f : reesAlgebra J →+* T :=
    { toFun := fun a => ⟨a.1, hle a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hxT : IsIntegral T (monomial 1 x : R[X]) := by
    obtain ⟨p, hp, hpz⟩ := (hx : IsIntegral (reesAlgebra J) (monomial 1 x : R[X]))
    refine ⟨p.map f, hp.map f, ?_⟩
    rw [eval₂_map]
    exact hpz
  have hmem : (monomial 1 x : R[X]) ∈ integralClosure T R[X] := hxT
  rw [integralClosure_idem, Algebra.mem_bot] at hmem
  obtain ⟨t, ht⟩ := hmem
  show IsIntegral (reesAlgebra I) (monomial 1 x : R[X])
  rw [← ht]
  exact t.2

theorem isDomain_isIntegrallyClosed_away {B : Type u} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] (u : B) (hu : u ≠ 0) :
    IsDomain (Localization.Away u) ∧ IsIntegrallyClosed (Localization.Away u) := by
  have hM : Submonoid.powers u ≤ nonZeroDivisors B := powers_le_nonZeroDivisors_of_noZeroDivisors hu
  exact ⟨IsLocalization.isDomain_localization hM, isIntegrallyClosed_of_isLocalization _ _ hM⟩

end Desingularization.FunctorialResolution.JetTubes.SmoothCovers
