import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsSmallerZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftAtBoundaryPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AwayCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.SmallerZariskiChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem existsSmallerZariskiChart (Λ : Type u) [CommRing Λ] : ExistsSmallerZariskiChart Λ := by
  intro K _ _ p _ π U c R T hR hT hTR
  obtain ⟨f, hfA, hfU, hTf⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization.exists_isUnitIn_subset_away_of_mem_spec hR hT hTR
  have h0 : f ≠ 0 := hfU.2.1
  obtain ⟨hch, hspec⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization.isNormalAffineChart_away_and_spec_away_eq c.chart hfA h0
  let _ : Algebra c.A (away c.A f) :=
    (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization.le_away c.A f)).toRingHom.toAlgebra
  have : IsLocalization.Away (⟨f, hfA⟩ : c.A) (away c.A f) :=
    Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization.away_isLocalization hfA h0
  obtain ⟨S1, _, C1, E1, θ1, hxs, hα, ht, hE1⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.exists_chartOfAffine_away_ringHom (Fact.out : p.Prime) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian c.C c.fch
      (⟨f, hfA⟩ : c.A) (away c.A f)
  let xA' : Fin c.n → away c.A f := fun i => algebraMap c.A (away c.A f) (c.xA i)
  have hX : algebraMap c.A (away c.A f) (∏ i, c.xA i ^ c.C.α i) = ∏ i, xA' i ^ C1.α i := by
    rw [hα, map_prod]; simp only [map_pow, xA']
  have hI : Ideal.span {algebraMap c.A (away c.A f) (∏ i, c.xA i ^ c.C.α i)} =
      Ideal.span {∏ i, xA' i ^ C1.α i} := by rw [hX]
  have hK : ((∏ i, xA' i ^ C1.α i : away c.A f) : K) = ((∏ i, c.xA i ^ c.C.α i : c.A) : K) := by
    rw [← hX]; rfl
  have hsub : ∀ {R' : Subalgebra Λ K}, R' ∈ spec (away c.A f) → R' ∈ spec c.A := fun hR' => by
    rw [hspec] at hR'; exact hR'.1
  refine ⟨{ n := c.n, S := S1, C := C1, A := away c.A f, chart := hch,
            sub := fun R' hR' => c.sub (hsub hR'),
            xA := xA', fch := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.ChartIdealCongruence.congrIdeal E1 hI,
            hx := fun i => ?_, pi := fun R' hR' => ?_ }, ?_, hTf⟩
  · show E1.ι (algebraMap c.A (away c.A f) (c.xA i)) = _
    rw [hE1 (c.xA i) (c.C.coord i) (c.hx i).symm, ht i]
  · rw [c.pi R' (hsub hR'), hK]
  · show R ∈ spec (away c.A f)
    rw [hspec]; exact ⟨hR, hfU⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.SmallerZariskiChart
