import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.ColumnSteps
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.BranchCountOne
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.ColumnEndsAndRoots
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.idealOfSet_singleton_eq_span {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R {x} = Ideal.span {(⟨x, hx⟩ : R)} := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet
  congr 1
  ext y
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.hasNormalCrossingsAtGradedPrimes_of_extendsToGradedParameters {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {t : ℕ} {e' : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (G : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExtendsToGradedParameters R e') :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasNormalCrossingsAtGradedPrimes R (fun i => {e' i}) Finset.univ (fun _ => ∅) := by
  intro P _ hP
  have H := G.2.2.2 P hP
  refine ⟨H.1, ?_⟩
  refine H.2.elim fun d hd => hd.elim fun y hy => ?_
  refine hy.2.2.elim fun σ hσ => ?_
  have hmem : ∀ i : {i : Fin t // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R {e' i} ≤ P}, ∀ h : e' i.1 ∈ R, (⟨e' i.1, h⟩ : R) ∈ P :=
    fun i => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.idealOfSet_singleton_le_iff (G.2.2.1 i.1).1 P).1 i.2
  let σ' : {i : Fin t // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R {e' i} ≤ P} ⊕
      {D : Fin r // D ∉ Finset.univ ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (∅ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ≤ P} → Fin d :=
    Sum.elim (fun i => σ ⟨i.1, hmem i⟩) (fun D => absurd (Finset.mem_univ D.1) D.2.1)
  refine ⟨d, y, hy.1, hy.2.1, σ', ?_, ?_, ?_⟩
  · rintro (i | D) (j | D') h
    · have h' := hσ.1 h
      have h2 : (i.1 : Fin t) = j.1 :=
        congrArg (fun z : {i : Fin t // ∀ h : e' i ∈ R, (⟨e' i, h⟩ : R) ∈ P} => z.1) h'
      exact congrArg Sum.inl (Subtype.ext h2)
    · exact absurd (Finset.mem_univ _) D'.2.1
    · exact absurd (Finset.mem_univ _) D.2.1
    · exact absurd (Finset.mem_univ _) D.2.1
  · intro i
    have hy' : y (σ ⟨i.1, hmem i⟩) = ⟨e' i.1, (G.2.2.1 i.1).1⟩ := Subtype.ext (hσ.2 _)
    show (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R {e' i.1}).map _ = Ideal.span {algebraMap R _ (y (σ ⟨i.1, hmem i⟩))}
    rw [hy', _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.idealOfSet_singleton_eq_span (G.2.2.1 i.1).1, Ideal.map_span, Set.image_singleton]
  · intro D; exact absurd (Finset.mem_univ _) D.2.1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.centreBlowupSequence_zero (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s₀ : ℕ) (c : ℕ → K) (n : ℕ → Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupSequence R π s₀ c n 0 = R := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.centreBlowupSequence_succ (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s₀ : ℕ) (c : ℕ → K) (n : ℕ → Fin r → ℤ)
    (m : ℕ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupSequence R π s₀ c n (m + 1) =
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupSequence R π s₀ c n m) (_root_.Desingularization.FunctorialResolution.LaurentCharts.sequenceResidual π s₀ c n m) (s₀ + 1 - m) (c m) (n m) := rfl

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedInversion_of_centreSequence_end : _root_.Desingularization.FunctorialResolution.LaurentCharts.IteratedInversionOfCentreSequenceEnd.{u} := by
  intro k K _ _ _ r R s e πres cπ nπ τ b hb hI
  obtain ⟨_, _, hgd, hnb, hcπ, hπR, _, hzero, hτ, hroot⟩ := hI
  have G := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.sncChart_of_branchCount_one k K r R πres e hgd (fun P _ hP => (hnb P hP).trans hb)
  refine ⟨G.1, G.2.1, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.hasNormalCrossingsAtGradedPrimes_of_extendsToGradedParameters G, fun i => ?_, fun D hD => absurd (Finset.mem_univ D) hD,
    fun i => Set.singleton_subset_iff.mpr (G.2.2.1 i).1, fun D hD => absurd (Finset.mem_univ D) hD,
    hcπ, hπR, hzero, fun _ _ _ _ _ D hD => absurd (Finset.mem_univ D) hD,
    fun _ _ D₀ hD₀ => absurd (Finset.mem_univ D₀) hD₀, fun D _ => hτ D, hroot⟩
  show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (Ideal.span {x : R | (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets e πres i})
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_span R G.1 _ (fun y hy => ?_)
  have h' : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e πres i := hy
  rw [h']; exact (G.2.2.1 i).2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.centreSequenceInvariant_start : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariantStart.{u} := by
  intro k K _ _ _ r R cπ nπ τ b hY hic hnb
  obtain ⟨_, _, hft, hcπ, hπR, hgd, hτ, hroot⟩ := hY
  refine ⟨hft, hic, hgd, hnb, hcπ, hπR, ⟨1, R.one_mem, (mul_one _).symm⟩, fun P _ _ => ?_, hτ, hroot⟩
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.exists_exceptionalGeneratorSets_le_iff hπR (fun j => j.elim0)]
  exact ⟨fun h => Or.inl h, fun h => h.elim id (fun hj => hj.elim fun j _ => j.elim0)⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.divisorBranchCount_bounded : _root_.Desingularization.FunctorialResolution.LaurentCharts.DivisorBranchCountBounded.{u} := by
  intro k K _ _ _ r R _ π
  classical
  by_cases h : π ∈ R
  · refine ⟨(Ideal.span {(⟨π, h⟩ : R)}).minimalPrimes.ncard, fun P _ => ?_⟩
    unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount _root_.Desingularization.FunctorialResolution.SncCharts.minimalPrimeCount
    rw [dif_pos h]
    have e : Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, h⟩} =
        (Ideal.span {(⟨π, h⟩ : R)}).map (algebraMap R (Localization.AtPrime P)) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [e, IsLocalization.minimalPrimes_map P.primeCompl (Localization.AtPrime P)]
    refine Set.ncard_le_ncard_of_injOn (Ideal.under R) (fun a ha => ha) ?_
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R _)
    intro a _ b _ hab
    rw [← IsLocalization.map_under P.primeCompl (Localization.AtPrime P) a,
      ← IsLocalization.map_under P.primeCompl (Localization.AtPrime P) b, hab]
  · exact ⟨0, fun P _ => by unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount; rw [dif_neg h]⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.ColumnEndsAndRoots
