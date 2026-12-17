import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.ChartQuotientToField
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.RegularLocalRingAtPrime
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.isRegularLocalRing_atPrime_away_of_comap {O : Type u} [CommRing O] (g : O) (Q : Ideal (Localization.Away g)) [Q.IsPrime]
    (J : Ideal O) [J.IsPrime] (hJ : J = Q.comap (algebraMap O (Localization.Away g)))
    (hreg : IsRegularLocalRing (Localization.AtPrime J)) : IsRegularLocalRing (Localization.AtPrime Q) := by
  subst hJ
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers g) Q).toRingEquiv

section

variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}
  {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} {R : Subalgebra k K'}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartQuotientEquiv (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartAt p F₀ X' V R) : D.c.S ⧸ Ideal.span {D.c.C.equation p} ≃+* D.c.A :=
  RingEquiv.ofBijective (Ideal.Quotient.lift _ D.c.σ (fun a ha => by
    rw [← D.c.ker] at ha
    exact ha)) ⟨fun a b hab => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartQuotientToField_injective D (by simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartQuotientToField, RingHom.comp_apply, hab]), fun z => by
      obtain ⟨s, rfl⟩ := D.c.surj z
      exact ⟨Ideal.Quotient.mk _ s, rfl⟩⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartPrime (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartAt p F₀ X' V R) (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.equation p})) : Ideal D.c.A :=
  u.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartQuotientEquiv D).symm : D.c.A →+* D.c.S ⧸ Ideal.span {D.c.C.equation p})

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.instIsPrimeChartPrime
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartAt p F₀ X' V R) (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.equation p})) [u.IsPrime] :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartPrime D u).IsPrime := Ideal.comap_isPrime _ _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.RegularLocalRingAtPrime
