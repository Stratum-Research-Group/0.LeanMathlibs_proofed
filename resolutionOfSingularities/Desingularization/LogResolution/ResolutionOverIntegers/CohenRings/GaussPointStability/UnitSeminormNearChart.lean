import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogCoordSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltPointChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveBoundaryNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveCenterCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MoveReflexivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallOfOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LocalizedToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentMonomialGeneration
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (toricChart FrameOverBase)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm (toFun_prod_zpow_of_isUnitIn toFun_prod_zpow_of_isUnitIn_of_ne_zero)

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem seminorm_eq_one_of_isUnitIn_of_chartDistance_lt_one (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}
    {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'} {P Q : UntiltPoint V k K' t} {wP wQ : LocalSeminorm k K'} (hwP : P.LiesOver wP)
    (hwQ : Q.LiesOver wQ) {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hlP : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) (hlQ : IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ')
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j') (hd1 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1)
    (hxP : ∀ i ∈ c.C.xs, IsUnitIn wP.R (algebraMap K K' ((c.xA i : c.A) : K)))
    (hxQ : ∀ i ∈ c.C.xs, IsUnitIn wQ.R (algebraMap K K' ((c.xA i : c.A) : K)))
    (hvP : ∀ i, IsUnitIn wP.R (X'.v i)) (hvQ : ∀ i, IsUnitIn wQ.R (X'.v i)) (hvQv : ∀ i, wQ.v (X'.v i) = wP.v (X'.v i))
    {R' : Subalgebra k K'} (hcP' : wP.IsCentredAt R') (hTR' : toricChart c.A (E : Set K') ≤ R')
    {f : K'} {d : Fin l → ℤ} {r : ℕ} {s : Fin r → c.A} {e : Fin r → Fin c.n → ℤ}
    (he0 : ∀ m i, i ∉ c.C.xs → e m i = 0)
    (hmem : ∀ m, coordinateMonomial (K' := K') c (e m) * laurentMonomial X'.v d ∈ toricChart c.A (E : Set K'))
    (hf : f = ∑ m, chartElement c (s m) * coordinateMonomial (K' := K') c (e m) * laurentMonomial X'.v d) (hfU : IsUnitIn R' f) : wQ.v f = 1 := by
  set g : K' := ∑ m, chartElement c (s m) * coordinateMonomial (K' := K') c (e m) with hg
  have hfg : f = g * laurentMonomial X'.v d := by rw [hf, hg, Finset.sum_mul]
  obtain ⟨hvmP, hvmPv⟩ := toFun_prod_zpow_of_isUnitIn wP Finset.univ X'.v d (fun i _ => hvP i)
  obtain ⟨hvmQ, hvmQv⟩ := toFun_prod_zpow_of_isUnitIn wQ Finset.univ X'.v d (fun i _ => hvQ i)
  change IsUnitIn wP.R (laurentMonomial X'.v d) at hvmP
  change IsUnitIn wQ.R (laurentMonomial X'.v d) at hvmQ
  change wP.v (laurentMonomial X'.v d) = _ at hvmPv
  change wQ.v (laurentMonomial X'.v d) = _ at hvmQv
  set Λ := wP.v (laurentMonomial X'.v d) with hΛdef
  have hΛQ : wQ.v (laurentMonomial X'.v d) = Λ := by
    rw [hvmQv, hvmPv]; exact Finset.prod_congr rfl fun i _ => by rw [hvQv i]
  have hΛpos : 0 < Λ := by
    rcases (wP.nonneg (laurentMonomial X'.v d)).lt_or_eq with h | h
    · exact h
    · exact absurd hvmP ((wP.supp _ hvmP.1).1 h.symm)
  have hfP : wP.v f = 1 := by
    obtain ⟨h1, h2⟩ := hcP'.2 f hfU.1
    exact le_antisymm h1 (not_lt.1 fun h => h2.1 h hfU)
  have hfR : f ∈ wP.R := hcP'.1 hfU.1
  have hgR : g ∈ wP.R := by
    have : g = f * (laurentMonomial X'.v d)⁻¹ := by rw [hfg, mul_assoc, mul_inv_cancel₀ hvmP.2.1, mul_one]
    rw [this]; exact mul_mem hfR hvmP.2.2
  have hgP : wP.v g = 1 / Λ := by
    have h := wP.mul g hgR _ hvmP.1
    rw [← hfg, hfP] at h
    field_simp; linarith
  have hxm : ∀ m, IsUnitIn wP.R (coordinateMonomial (K' := K') c (e m)) ∧ IsUnitIn wQ.R (coordinateMonomial (K' := K') c (e m)) := fun m =>
    ⟨(toFun_prod_zpow_of_isUnitIn_of_ne_zero wP Finset.univ (fun i => algebraMap K K' ((c.xA i : c.A) : K)) (e m)
      (fun i _ hne => hxP i (by by_contra h; exact hne (he0 m i h)))).1,
     (toFun_prod_zpow_of_isUnitIn_of_ne_zero wQ Finset.univ (fun i => algebraMap K K' ((c.xA i : c.A) : K)) (e m)
      (fun i _ hne => hxQ i (by by_contra h; exact hne (he0 m i h)))).1⟩
  have hbound : ∀ m, P.seminorm (coordinateMonomial (K' := K') c (e m)) ≤ 1 / Λ := by
    intro m
    rw [← hwP.2]
    have h1 := (hcP'.2 _ (hTR' (hmem m))).1
    rw [wP.mul _ (hxm m).1.1 _ hvmP.1] at h1
    rw [le_div_iff₀ hΛpos]; exact h1
  have hPg : P.seminorm g = 1 / Λ := by rw [← hwP.2]; exact hgP
  have hxP' : ∀ i ∈ c.C.xs, IsUnitIn P.R (algebraMap K K' ((c.xA i : c.A) : K)) := by
    rw [← hwP.1]; exact hxP
  have hxQ' : ∀ i ∈ c.C.xs, IsUnitIn Q.R (algebraMap K K' ((c.xA i : c.A) : K)) := by
    rw [← hwQ.1]; exact hxQ
  have hQg := hLaurentConstOnBall K K' p O V mt t hCy F₀.π F₀.X c P Q j j' τ τ' hlP hlQ hsc hd1 hxP' hxQ' r s e (1 / Λ) he0
    (by positivity) hbound hPg
  have hQg' : wQ.v g = 1 / Λ := by rw [hwQ.2]; exact hQg
  have hgQ : g ∈ wQ.R := by
    by_contra h
    have := wQ.junk g h
    rw [hQg'] at this
    have : (0 : ℝ) < 1 / Λ := by positivity
    linarith
  rw [hfg, wQ.mul g hgQ _ hvmQ.1, hQg', hΛQ]
  field_simp
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
