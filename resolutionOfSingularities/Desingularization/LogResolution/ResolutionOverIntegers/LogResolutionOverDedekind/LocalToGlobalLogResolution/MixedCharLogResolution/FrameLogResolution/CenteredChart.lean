import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharInBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CenteredChartMonomials

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact le_localizationAt A q

theorem unitMonomial_mem {p : ℕ} {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α β : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) : unitMonomial e α ∈ A :=
  T.emem α T.αmem

theorem exists_natCast_eq_unitMonomial_mul {p : ℕ} {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α β : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) : ∃ a ∈ A, (p : K) = unitMonomial e α * a := by
  have hx : ((p : ℕ) : A) ∈ Ideal.span {(⟨unitMonomial e α, T.emem α T.αmem⟩ : A)} := by
    have h := (T.O.modπ 1).2 ((p : ℕ) : A) ⟨T.T.g, by
      rw [map_natCast, pow_one, ← map_natCast (Ideal.Quotient.mk _) p, Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_singleton_iff.2 rfl)⟩
    rwa [pow_one] at h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hx
  refine ⟨a, a.2, ?_⟩
  have h2 := congrArg (fun z : A => (z : K)) ha
  simp only [Subalgebra.coe_mul] at h2
  rw [mul_comm, h2]
  exact (map_natCast A.val p).symm

theorem natCast_mem_boundaryIdeal_of_mem_spec {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {p : ℕ} {A : Subalgebra k K} {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β)
    (hb : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β) : ∀ R' ∈ spec A, (p : K) ∈ π R' := by
  intro R' hR'
  obtain ⟨a, ha, hpa⟩ := exists_natCast_eq_unitMonomial_mul T
  rw [(hb R' hR').1, hpa, mul_comm]
  have haR : a ∈ R' := le_of_mem_spec hR' ha
  show a * unitMonomial e α ∈ (Submodule.span R' {unitMonomial e α} : Set K)
  exact Submodule.smul_mem _ (⟨a, haR⟩ : R') (Submodule.subset_span rfl)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CenteredChartMonomials

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CenteredChartMonomials

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u})

theorem exists_centered_chart [h : Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ExistsCentredChart.{u} p := by
  intro K _ _ _ F nD D V hV R hR h1
  obtain ⟨hOK, hDD, -, -, hpts⟩ := hV
  obtain ⟨⟨-, hC⟩, hGDP⟩ := hpts R hR
  obtain ⟨A, r, Q, e, α, β, hch, hRA, ⟨T⟩, hb, -⟩ := hC.resolve_left (fun h => h1 h.1)
  obtain ⟨C⟩ := hGDP.1
  have hpn : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    have h := F.p_nonunit; rwa [hOK.1] at h
  have hGen : IsGeneratedOn A (pullback F.X F.π) {unitMonomial e α} :=
    ⟨Set.singleton_subset_iff.2 (unitMonomial_mem T), fun R' hR' => (hb R' hR').1⟩
  obtain ⟨s, hsA, hsU, α', β', hT', hb', hnu', hcs'⟩ :=
    h.out.ex p.p p.κ p.red p.e p.m0 p.s p.parameters p.φ p.hB K (pullback F.X F.π) D A R {unitMonomial e α} hpn hch hRA
      (Set.finite_singleton _) hGen (natCast_mem_boundaryIdeal_of_mem_spec T hb)
      (fun R' hR' i => ResidueCharacteristicBoundary.algebraMap_mem_pullback_boundaryIdeal_of_ne_zero F (hOK.2.2.1 rfl) (natCast_mem_boundaryIdeal_of_mem_spec T hb R' hR') (ResidueCharacteristicBoundary.residueChar_cast_ne_zero p K) i) h1 hGDP (fun i => (hDD.1 i).1)
      (fun i O hO => ((hDD.1 i).2 O hO).2.1) C
  have hs0 : s ≠ 0 := hsU.2.1
  obtain ⟨hch', hspec⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hch hsA hs0
  refine ⟨away A s, C.r, C.Q, C.e, α', β', hch', ?_, hT', hb', hnu', hcs'⟩
  rw [hspec]; exact ⟨hRA, hsU⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
