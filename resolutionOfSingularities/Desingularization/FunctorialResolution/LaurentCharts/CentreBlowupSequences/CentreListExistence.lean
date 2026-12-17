import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareNormList
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.TraceGeneratorIdeals
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialGeneration
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.CentreListExistence
universe u

section

open AddMonoidAlgebra

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.centreMonomials (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (b : ℕ) : Set (K × (Fin r → ℤ)) :=
  {p | p.1 ≠ 0 ∧ ∃ h : (single p.2 p.1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.mem_gradedCentre_self (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (b : ℕ) (hb : 1 ≤ b) (hρ : ρ ∈ R) :
    (⟨ρ, hρ⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre
  refine Submodule.mem_sInf.mpr fun P hP => ?_
  refine hP.elim fun hPp hP' => ?_
  have := hPp
  by_contra hn
  have hu : IsUnit (algebraMap R (Localization.AtPrime P) ⟨ρ, hρ⟩) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mpr hn
  have h0 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R ρ P = 0 := by
    unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount
    rw [dif_pos hρ, Ideal.span_singleton_eq_top.mpr hu]
    unfold _root_.Desingularization.FunctorialResolution.SncCharts.minimalPrimeCount
    rw [Ideal.minimalPrimes_top, Set.ncard_empty]
  have h1 : b ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R ρ P := hP'.2
  omega

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.exists_isCentreList (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {s : ℕ} (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (cπ : K)
    (nπ : Fin r → ℤ) (τ : Fin r → K) (b : ℕ) (hb : 2 ≤ b) (hI : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R e ρ cπ nπ τ b) :
    ∃ L, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList R ρ b τ L := by
  classical
  have hG := hI.2.2.1
  have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hG.1
  have : IsNoetherianRing R := hG.2.1
  have hρR : ρ ∈ R := hG.2.2.1
  have hτI := hI.2.2.2.2.2.2.2.2.1
  have hτ : ∀ D ∈ (Finset.univ : Finset (Fin r)), (single (2 • Pi.single D (1 : ℤ)) (τ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧
      (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R :=
    fun D _ => ⟨(hτI D).2.1, (hτI D).2.2.1⟩
  have hρ0 : ρ ≠ 0 := by
    intro h0
    refine hI.2.2.2.2.2.2.1.elim fun Q hQ => ?_
    have h := hQ.2
    rw [h0, zero_mul, single_eq_zero] at h
    exact hI.2.2.2.2.1 h
  have hρC := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.mem_gradedCentre_self R ρ b (by omega) hρR
  have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.exists_list_absorbing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal_mono R) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.centreMonomials R ρ b)
  have h2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.exists_list_absorbing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal_mono R) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.centreMonomials R ρ b)
  refine h1.elim fun L1 hL1 => h2.elim fun L2 hL2 => ?_
  have hle : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R L1 := by
    have hCG := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_generatedByMonomials k K r R ρ b hR
    refine hCG.elim fun Lg hLg => ?_
    rw [hLg.2, Ideal.span_le]
    intro x hx
    have hxC : x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b := by rw [hLg.2]; exact Ideal.subset_span hx
    refine (hLg.1 x hx).elim fun n hn => hn.elim fun c hc => ?_
    have hm : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hc.2 ▸ x.2
    have hxe : x = ⟨_, hm⟩ := Subtype.ext hc.2
    have hp : (c, n) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.centreMonomials R ρ b := ⟨hc.1, hm, hxe ▸ hxC⟩
    exact hL1.2 _ hp (Ideal.subset_span ⟨(c, n), List.mem_singleton_self _, hc.2⟩)
  let F : List (K × (Fin r → ℤ)) := L1 ++ L2
  have hsub1 : ∀ p ∈ L1, p ∈ F := fun p hp => List.mem_append_left _ hp
  have hsub2 : ∀ p ∈ L2, p ∈ F := fun p hp => List.mem_append_right _ hp
  have hFmon : ∀ p ∈ F, p ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.centreMonomials R ρ b := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hL1.1 p h
    · exact hL2.1 p h
  refine ⟨F, ?_, fun p hp => hFmon p hp, ?_, ?_⟩
  · intro hF
    have hL1n : L1 = [] := (List.append_eq_nil_iff.mp hF).1
    have hmem : (⟨ρ, hρR⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R L1 := hle hρC
    have hbot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R L1 = ⊥ := by
      rw [hL1n]
      unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal
      simp
    rw [hbot, Ideal.mem_bot] at hmem
    exact hρ0 (congrArg Subtype.val hmem)
  · intro x hx
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.exists_sum_of_mem_monomialsIdeal R F x (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal_mono R L1 F hsub1 (hle hx))
  · intro c m h hJ
    by_cases hc : c = 0
    · have h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m = 0 := by
        unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
        rw [hc, zero_pow two_ne_zero, zero_mul, single_zero]
      rw [h0]
      exact Submodule.zero_mem _
    · have hp : (c, m) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.centreMonomials R ρ b := ⟨hc, h, hJ⟩
      have hsq : (⟨single m c ^ 2, R.pow_mem h 2⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal R F :=
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal_mono R L2 F hsub2 (hL2.2 _ hp (Ideal.subset_span ⟨(c, m), List.mem_singleton_self _, rfl⟩))
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squareNorm_mem_span_squareNorms (Dset := Finset.univ) hR (fun _ _ _ _ _ D hD => absurd (Finset.mem_univ D) hD)
        (fun D _ => (hτI D).1) hτ F (fun p hp => ⟨(hFmon p hp).1, (hFmon p hp).2.fst⟩) c m hc h hsq

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.centreList_exists : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListExists.{u} := by
  intro k K _ _ _ r R s e ρ cπ nπ τ b hb hI
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.exists_isCentreList R e ρ cπ nπ τ b hb hI

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.CentreListExistence
