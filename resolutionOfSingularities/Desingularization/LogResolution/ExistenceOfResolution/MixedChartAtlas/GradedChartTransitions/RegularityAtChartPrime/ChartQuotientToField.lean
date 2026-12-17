import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.DvrDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtBoundaryPrime
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.EvalVarFieldLift
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.ChartQuotientToField
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_eq_div_of_forall_subfield_eq_top {P K' : Type*} [CommRing P] [IsDomain P] [Field K'] (ρ : P →+* K') (hρ : Function.Injective ρ)
    (hgen : ∀ s : Subfield K', Set.range ρ ⊆ s → s = ⊤) (x : K') : ∃ a b, ρ b ≠ 0 ∧ x = ρ a / ρ b := by
  let ρe : FractionRing P →+* K' := IsFractionRing.lift hρ
  have h1 : ρe.fieldRange = ⊤ := hgen _ (by
    rintro _ ⟨y, rfl⟩
    exact ⟨algebraMap P _ y, IsFractionRing.lift_algebraMap hρ y⟩)
  have hx : x ∈ ρe.fieldRange := by rw [h1]; trivial
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := P) z
  refine ⟨a, b, (map_ne_zero_iff _ hρ).mpr (nonZeroDivisors.ne_zero hb), ?_⟩
  rw [map_div₀]
  simp only [ρe, IsFractionRing.lift_algebraMap]

section

variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}
  {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} {R : Subalgebra k K'}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartQuotientToField (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartAt p F₀ X' V R) : D.c.S ⧸ Ideal.span {D.c.C.equation p} →+* K' :=
  D.c.A.val.toRingHom.comp (Ideal.Quotient.lift _ D.c.σ (fun a ha => by
    rw [← D.c.ker] at ha
    exact ha))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartQuotientToField_mk (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartAt p F₀ X' V R) (s : D.c.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartQuotientToField D (Ideal.Quotient.mk _ s) = ((D.c.σ s : D.c.A) : K') :=
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartQuotientToField_injective (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartAt p F₀ X' V R) : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartQuotientToField D) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.chartQuotientToField_mk] at hz
  have h1 : s ∈ RingHom.ker D.c.σ := by
    rw [RingHom.mem_ker]
    exact Subtype.ext hz
  rw [D.c.ker] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.ChartQuotientToField
