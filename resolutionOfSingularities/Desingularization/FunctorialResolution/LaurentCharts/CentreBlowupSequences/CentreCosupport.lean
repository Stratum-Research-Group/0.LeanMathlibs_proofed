import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NodeInvariantFacts
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.CentreCosupport
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

private theorem divisorBranchCount_eq_zero {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hρ : ρ ∈ R) (P : Ideal R) [P.IsPrime]
    (hP : (⟨ρ, hρ⟩ : R) ∉ P) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R ρ P = 0 := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount
  rw [dif_pos hρ]
  have hu : IsUnit (algebraMap R (Localization.AtPrime P) ⟨ρ, hρ⟩) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P _).2 hP
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.minimalPrimeCount
  rw [Ideal.span_singleton_eq_top.2 hu, Ideal.minimalPrimes_top]
  exact Set.ncard_empty _

private theorem mem_gradedCentre_of_dvd {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {ρ π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {b : ℕ} (hb : 1 ≤ b) (hρ : ρ ∈ R)
    (hπ : π ∈ R) (hQ : ∃ Q ∈ R, π = ρ * Q) : (⟨π, hπ⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre
  refine Submodule.mem_sInf.2 fun P hP => ?_
  refine hP.elim fun hPp hP' => ?_
  have hρP : (⟨ρ, hρ⟩ : R) ∈ P := by
    by_contra hn
    have h0 := divisorBranchCount_eq_zero hρ P hn
    have := hP'.2
    omega
  refine hQ.elim fun Q hQ' => ?_
  have he : (⟨π, hπ⟩ : R) = ⟨ρ, hρ⟩ * ⟨Q, hQ'.1⟩ := Subtype.ext hQ'.2
  rw [he]
  exact Ideal.mul_mem_right _ P hρP

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.centreList_cosupport : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListCosupport.{u} := by
  intro k _ A _ _ _ r Sj IW pw CI Dom cidx b N hb hN L hL
  have hZ := hN.2.1
  have hC := hN.2.2.1
  have hG := hC.2.2.1
  have hπR : (single N.piExponent N.piCoefficient : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ N.chart := hC.2.2.2.2.2.1
  have hcen := mem_gradedCentre_of_dvd (by omega : 1 ≤ b) hG.2.2.1 hπR hC.2.2.2.2.2.2.1
  have hsq := hL.2.2.2 N.piCoefficient N.piExponent hπR hcen
  have h1 : N.piCoefficient ^ 2 * ∏ D : Fin r, N.coordinateScales D ^ (-(N.piExponent D)) ∈
      Submodule.span N.baseSubalgebra {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L} := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_of_single_mem_span_squareNorm hZ hsq
  have hlk := hN.2.2.2.1
  refine hlk.elim fun hπ₀ hV => ?_
  have : IsNoetherianRing N.baseSubalgebra := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isNoetherianRing_chart_of_graded hG.1 hG.2.1 hZ
  have hrad : Sj.map (algebraMap A N.baseSubalgebra) ≤ (Ideal.span {(⟨_, hπ₀⟩ : N.baseSubalgebra)}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q hQ => ?_
    have := hQ.2
    exact (hV Q).2 (hQ.1 (Ideal.mem_span_singleton_self _))
  refine (Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)).elim fun e he => ?_
  refine ⟨e, fun a ha => ?_⟩
  let J : Ideal N.baseSubalgebra :=
    Submodule.comap (Algebra.linearMap N.baseSubalgebra (FractionRing A)) (Submodule.span N.baseSubalgebra {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L})
  have hJ : Ideal.span {(⟨_, hπ₀⟩ : N.baseSubalgebra)} ≤ J := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact h1
  have h2 : algebraMap A N.baseSubalgebra a ∈ (Sj.map (algebraMap A N.baseSubalgebra)) ^ e := by
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
  exact hJ (he h2)

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.CentreCosupport
