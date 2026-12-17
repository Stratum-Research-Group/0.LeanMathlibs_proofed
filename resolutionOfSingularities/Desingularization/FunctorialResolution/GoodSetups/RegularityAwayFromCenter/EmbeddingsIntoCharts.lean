import Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.LaurentTorus
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.LaurentRegularity
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.RegularityTransfer
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.ChartExceptionalDivisor
namespace Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.EmbeddingsIntoCharts
universe u

open Polynomial AddMonoidAlgebra

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.chartT_mul_el_eq (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))
    (hx0 : c' * c' ∈ Q.piece (1, 1)) :
    Q.chartParameter hc hc' * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc') =
      (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx0) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ 1) *
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc) := by
  have e : Q.generator (Q.piece_step 0 0 hc') * Q.generator hc * Q.generator hc' = Q.generator hx0 * Q.generator hc := by
    apply Subtype.ext
    simp only [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, Subalgebra.coe_mul, single_mul_single]
    congr 1
    ring
  unfold _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.chartParameter
  rw [pow_one, mul_right_comm, ← map_mul, e, map_mul]
  ring

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.el_mul_el_eq_pow_mul (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))
    (hx0 : c' * c' ∈ Q.piece (1, 1)) (g : A) (hx1 : algebraMap A K g * c * c ∈ Q.piece (1, 1)) :
    Q.generator hx0 * Q.generator hx1 = (Q.generator hc * Q.generator hc') ^ 2 * algebraMap A Q.bigradedAlgebra g := by
  apply Subtype.ext
  simp only [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
    single_mul_single, single_pow, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.algebraMap_monoidAlgebra_eq_single]
  congr 1
  ring

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.regular_of_embedding_into_chart (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    (hsm : _root_.Desingularization.FunctorialResolution.GoodSetups.IsSmoothOffCenter k Q) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))
    (hx0 : c' * c' ∈ Q.piece (1, 1)) (g : A) (hx1 : algebraMap A K g * c * c ∈ Q.piece (1, 1))
    {R₀ : Type u} [CommRing R₀] [Algebra A R₀] (ρ : R₀ →+* Q.Chart hc hc') (hinj : Function.Injective ρ)
    (hval : ρ (algebraMap A R₀ g) = algebraMap A (Q.Chart hc hc') g)
    (hrange : ∀ z : Q.Chart hc hc', (∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
        z = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) ↔
      z ∈ Set.range ρ)
    (𝔓 : Ideal R₀) [𝔓.IsPrime] (hg : algebraMap A R₀ g ∉ 𝔓) : IsRegularLocalRing (Localization.AtPrime 𝔓) := by
  obtain ⟨r₀, hr₀⟩ := (hrange _).1 ⟨1, _, hx0, rfl⟩
  obtain ⟨y₁, hy₁⟩ := (hrange _).1 ⟨1, _, hx1, rfl⟩
  have hry : r₀ * y₁ = algebraMap A R₀ g := by
    apply hinj
    rw [map_mul, hr₀, hy₁, hval, show ∀ a b i : Q.Chart hc hc', a * i ^ 1 * (b * i ^ 1) = (a * b) * i ^ 2 by
      intros; ring, ← map_mul, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.el_mul_el_eq_pow_mul Q hc hc' hx0 g hx1, map_mul, map_pow, mul_right_comm, ← mul_pow,
      IsLocalization.Away.mul_invSelf, one_pow, one_mul, ← IsScalarTower.algebraMap_apply]
  have hr₀P : r₀ ∉ 𝔓 := fun h => hg (hry ▸ Ideal.mul_mem_right y₁ 𝔓 h)
  have hB : ∀ (P : Ideal (Q.Chart hc hc')) [P.IsPrime], ρ r₀ ∉ P →
      IsRegularLocalRing (Localization.AtPrime P) := by
    intro P _ hP
    have hT : Q.chartParameter hc hc' ∉ P := by
      intro hT
      have h2 := Ideal.mul_mem_right (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc')) P hT
      rw [_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.chartT_mul_el_eq Q hc hc' hx0, ← hr₀] at h2
      rcases Ideal.IsPrime.mem_or_mem ‹_› h2 with h3 | h3
      · exact hP h3
      · exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h3 (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_firstGenerator Q hc hc'))
    exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.isRegularLocalRing_of_away _ P hT fun Q' _ => _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_of_smooth_over_polynomial _ (hsm 0 0 c c' hc hc') Q'
  have hAw := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_localization_away (ρ r₀) hB
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).1 hFG
  haveI : IsNoetherianRing Q.bigradedAlgebra := Algebra.FiniteType.isNoetherianRing A Q.bigradedAlgebra
  haveI : IsNoetherianRing (Q.Chart hc hc') := IsLocalization.isNoetherianRing (Submonoid.powers (Q.generator hc * Q.generator hc')) (Q.Chart hc hc') inferInstance
  haveI : IsNoetherianRing (Localization.Away (ρ r₀)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (ρ r₀)) (Localization.Away (ρ r₀)) inferInstance
  have h1top : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (⊤ : Ideal (Q.Chart hc hc')) (ρ r₀) = ⊤ :=
    _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.normalizedBlowupChart_eq_top_of_one_mem _ _ Submodule.mem_top
  have h0top : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ ⊤) r₀ = ⊤ :=
    _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.normalizedBlowupChart_eq_top_of_one_mem _ _ (Ideal.mem_comap.2 Submodule.mem_top)
  haveI : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (⊤ : Ideal (Q.Chart hc hc')) (ρ r₀)) := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isNoetherianRing_subalgebra_of_eq_top _ h1top
  have hN1 := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_subalgebra_of_eq_top _ h1top hAw
  obtain ⟨Θ, -⟩ := _root_.Desingularization.FunctorialResolution.ChainConstruction.LaurentTorus.exists_laurent_equiv (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_isTorusCoaction Q hc hc') (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_firstGenerator Q hc hc').unit
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_secondGenerator Q hc hc').unit (by rw [IsUnit.unit_spec]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_firstGenerator Q hc hc')
    (by rw [IsUnit.unit_spec]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_secondGenerator Q hc hc') ρ hinj (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_eq_single_zero_iff Q hc hc' ρ hrange) ⊤
    (by rw [Ideal.map_top, Ideal.map_top]) r₀
  have hS : ∀ (P : Ideal (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ ⊤) r₀) (Fin 2 →₀ ℤ))) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P) := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_of_ringEquiv Θ hN1
  have hN0 := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_of_laurent_two_variables (isNoetherianRing_of_ringEquiv _ Θ) hS
  exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.isRegularLocalRing_of_away r₀ 𝔓 hr₀P (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.isRegularLocalRing_of_subalgebra_eq_top _ h0top hN0)

end

end Desingularization.FunctorialResolution.GoodSetups.RegularityAwayFromCenter.EmbeddingsIntoCharts
