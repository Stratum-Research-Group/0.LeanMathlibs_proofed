import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafColumns
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafZeroPartEquiv
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.RingEquivLocalization
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafDivisorCondition
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.pi_clause (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)
    (hZ : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set (FractionRing A)))
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients ∅ N.divisorGenerators) (π₀ : N.constants)
    (hπ : AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent)
    (Q : Ideal N.constants) [Q.IsPrime] :
    π₀ ∈ Q ↔ ∃ i, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets i)).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantsEquiv N hZ hI.1 hI.2.2.2.2.2.2.2.2.2.2.1) ≤ Q := by
  have hgr := hI.1
  have hwt := hI.2.2.2.2.2.2.2.2.2.2.1
  have hc0 : N.piCoefficient ≠ 0 := hI.2.2.2.2.2.2.2.1
  have hmem : (single N.piExponent N.piCoefficient : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N.chart := hI.2.2.2.2.2.2.2.2.1
  have hpiZ := hI.2.2.2.2.2.2.2.2.2.1
  have hhom : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (single N.piExponent N.piCoefficient : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) N.piExponent := by
    intro m hm
    rw [coeff_single] at hm
    exact Set.mem_singleton_iff.mpr (Finset.mem_singleton.mp (Finsupp.support_single_subset hm))
  have hne : (single N.piExponent N.piCoefficient : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ≠ 0 := by
    rw [Ne, single_eq_zero]; exact hc0
  have hn0 : N.piExponent = 0 := funext fun D => hwt _ hmem N.piExponent hhom hne D (Finset.notMem_empty D)
  have hπ' : (π₀ : FractionRing A) = N.piCoefficient ^ 2 := by
    have h1 := congrArg (fun g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => g.coeff 0) hπ
    simpa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm, hn0, coeff_single] using h1
  let e := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantsEquiv N hZ hgr hwt
  let pi : N.chart := ⟨single N.piExponent N.piCoefficient, hmem⟩
  have he : e π₀ = pi ^ 2 := by
    apply Subtype.ext
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.coe_constantsEquiv, hπ']
    show (single 0 (N.piCoefficient ^ 2) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = (single N.piExponent N.piCoefficient) ^ 2
    rw [hn0, single_pow]
    simp
  let P : Ideal N.chart := Q.comap e.symm
  have hPQ : ∀ x, x ∈ Q ↔ e x ∈ P := fun x => by
    simp only [P, Ideal.mem_comap, RingEquiv.symm_apply_apply]
  have hZP := hpiZ P (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.isHomogeneousIdeal_of_weight_zero N hgr hwt P)
  have hpiP : (∀ h : single N.piExponent N.piCoefficient ∈ N.chart, (⟨_, h⟩ : N.chart) ∈ P) ↔ pi ∈ P :=
    ⟨fun h => h hmem, fun h _ => h⟩
  rw [hPQ, he, (inferInstance : P.IsPrime).pow_mem_iff_mem 2 (by norm_num), ← hpiP, hZP]
  constructor
  · intro h
    refine h.elim fun i hi => ⟨i, ?_⟩
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.comap_le_iff e Q P hPQ _).2 hi
  · intro h
    refine h.elim fun i hi => ⟨i, ?_⟩
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.comap_le_iff e Q P hPQ _).1 hi

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafDivisorCondition
