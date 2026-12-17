import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.ColumnChartMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCountDecrease
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreChartNormality
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.ColumnSteps
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (P : Ideal R) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop := ∀ h : x ∈ R, (⟨x, h⟩ : R) ∈ P

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.idealOfSet_singleton_le_iff {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ R) (P : Ideal R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R {x} ≤ P ↔ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R P x := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal
  rw [Ideal.span_le]
  constructor
  · intro h _
    exact h (show ((⟨x, hx⟩ : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ ({x} : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) from rfl)
  · intro h y hy
    have e : y = ⟨x, hx⟩ := Subtype.ext (Set.mem_singleton_iff.mp hy)
    rw [e]
    exact h hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.exists_exceptionalGeneratorSets_le_iff {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {s : ℕ} {e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {πres : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hπ : πres ∈ R) (he : ∀ j, e j ∈ R) (P : Ideal R) :
    (∃ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets e πres i) ≤ P) ↔ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R P πres ∨ ∃ j, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R P (e j)) := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last =>
      left
      simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets, Fin.snoc_last] at hi
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.idealOfSet_singleton_le_iff hπ P).1 hi
    | cast j =>
      right
      simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets, Fin.snoc_castSucc] at hi
      exact ⟨j, (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.idealOfSet_singleton_le_iff (he j) P).1 hi⟩
  · rintro (h | ⟨j, h⟩)
    · refine ⟨Fin.last s, ?_⟩
      simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets, Fin.snoc_last]
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.idealOfSet_singleton_le_iff hπ P).2 h
    · refine ⟨Fin.castSucc j, ?_⟩
      simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets, Fin.snoc_castSucc]
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.idealOfSet_singleton_le_iff (he j) P).2 h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.exists_snoc_liesInIdeal_iff {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {s : ℕ} (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (P : Ideal R) :
    (∃ j : Fin (s + 1), _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R P (Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e g j)) ↔
      ((∃ j, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R P (e j)) ∨ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R P g) := by
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.lastCases with
    | last => right; simpa only [Fin.snoc_last] using hj
    | cast j => left; exact ⟨j, by simpa only [Fin.snoc_castSucc] using hj⟩
  · rintro (⟨j, hj⟩ | h)
    · exact ⟨Fin.castSucc j, by simpa only [Fin.snoc_castSucc] using hj⟩
    · exact ⟨Fin.last s, by simpa only [Fin.snoc_last] using h⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isHomogeneousIdeal_comap_inclusion {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hle : R ≤ R') {P' : Ideal R'} (hP' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R' P') :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (P'.comap (Subalgebra.inclusion hle)) :=
  fun f hf n h => hP' (Subalgebra.inclusion hle f) hf n (hle h)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.liesInIdeal_comap_iff {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hle : R ≤ R') (P' : Ideal R') {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ R) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R (P'.comap (Subalgebra.inclusion hle)) x ↔ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R' P' x :=
  ⟨fun H _ => H hx, fun H h => H (hle h)⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.liesInIdeal_mul_pow_iff {R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {P' : Ideal R'} [hP : P'.IsPrime] {x y z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {b : ℕ}
    (hb : 0 < b) (hy : y ∈ R') (hz : z ∈ R') (hxyz : x = y * z ^ b) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R' P' x ↔ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R' P' y ∨ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R' P' z := by
  have hx : x ∈ R' := hxyz ▸ R'.mul_mem hy (R'.pow_mem hz b)
  have e : (⟨x, hx⟩ : R') = ⟨y, hy⟩ * ⟨z, hz⟩ ^ b := Subtype.ext (by simp [hxyz])
  constructor
  · intro H
    have H' := H hx
    rw [e] at H'
    rcases hP.mem_or_mem H' with h | h
    · exact Or.inl fun _ => h
    · exact Or.inr fun _ => hP.mem_of_pow_mem _ h
  · rintro (H | H) _
    · exact (show (⟨x, hx⟩ : R') ∈ P' by rw [e]; exact Ideal.mul_mem_right _ _ (H hy))
    · exact (show (⟨x, hx⟩ : R') ∈ P' by
        rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (H hz) _ hb))

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.centreSequenceInvariant_step : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariantStep.{u} := by
  intro k K _ _ _ r R s e πres cπ nπ τ b hb hI c n hc hg hcen
  obtain ⟨hft, hic, hgd, hnb, hcπ, hπR, ⟨Q, hQR, hQeq⟩, hzero, hτ, hroot⟩ := hI
  have hst := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowup_lowersBranchCount k K r R πres e b hb hgd hnb c n hc hg hcen
  have hnorm := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart_normal k K r R πres e b hb hgd hnb c n hc hg hcen hic
  obtain ⟨hft', π', hπ'R, hπ'eq, hgood, hnbr⟩ := hst
  have hπ'val : π' = πres * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ b := by
    calc π' = π' * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) ^ b := by
          rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, one_pow, mul_one]
      _ = (π' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ b) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ b := by ring
      _ = _ := by rw [hπ'eq]
  rw [← hπ'val]
  have hle : R ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R πres b c n := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.le_centreBlowupChart
  have hb0 : 0 < b := by omega
  have hπresR : πres ∈ R := hgd.2.2.1
  have heR : ∀ j, e j ∈ R := fun j => (hgd.2.2.2.2.1 j).1
  have hπ'R' : π' ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R πres b c n := hgood.2.2.1
  have he'R : ∀ j, Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (single n c) j ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R πres b c n :=
    fun j => (hgood.2.2.2.2.1 j).1
  have hinv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R πres b c n) cπ nπ := by
    have hX : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (π' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (b - 1) * Q * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) = 1 := by
      have hb1 : b = (b - 1) + 1 := by omega
      calc (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (π' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (b - 1) * Q * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ)
          = π' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ ((b - 1) + 1) * Q * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ := by ring
        _ = 1 := by rw [← hb1, hπ'eq, ← hQeq, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hcπ]
    have e1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = π' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (b - 1) * Q * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ := by
      calc _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (π' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (b - 1) * Q *
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ)) := by rw [hX, mul_one]
        _ = ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) * (π' * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (b - 1) * Q * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) := by
            ring
        _ = _ := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, one_mul]
    rw [e1]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted hπ'R')
      (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (hle hg)) _)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (hle hQR))) _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialInverse_mem_piInverted
  refine ⟨hft', hnorm, hgood, hnbr, hcπ, hle hπR,
    ⟨(single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ b * Q, Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hle hg) _) (hle hQR), ?_⟩,
    ?_, fun D => ⟨(hτ D).1, hle (hτ D).2.1, hle (hτ D).2.2.1, hle (hτ D).2.2.2⟩,
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.hasParityFactorization_of_le hle hc hg (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.exists_mul_pow_mem_of_mem_centreBlowupChart hc hg hy) hinv hroot⟩
  · rw [hQeq, ← hπ'eq]; ring
  · intro P' _ hP'h
    have hR0 := hzero (P'.comap (Subalgebra.inclusion hle)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isHomogeneousIdeal_comap_inclusion hle hP'h)
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.exists_exceptionalGeneratorSets_le_iff hπresR heR] at hR0
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.exists_exceptionalGeneratorSets_le_iff hπ'R' he'R, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.exists_snoc_liesInIdeal_iff]
    change _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal _ P' _ ↔ _
    change _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R _ _ ↔ _ at hR0
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.liesInIdeal_comap_iff hle P' hπR, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.liesInIdeal_comap_iff hle P' hπresR,
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.liesInIdeal_mul_pow_iff hb0 hπ'R' (hle hg) hπ'eq.symm] at hR0
    have hE : (∃ j, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal R (P'.comap (Subalgebra.inclusion hle)) (e j)) ↔ ∃ j, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.LiesInIdeal _ P' (e j) :=
      exists_congr fun j => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.liesInIdeal_comap_iff hle P' (heR j)
    rw [hE] at hR0
    rw [hR0]
    exact ⟨fun h => h.elim (fun h => h.elim Or.inl (fun g => Or.inr (Or.inr g))) (fun x => Or.inr (Or.inl x)),
      fun h => h.elim (fun a => Or.inl (Or.inl a)) (fun h => h.elim Or.inr (fun g => Or.inl (Or.inr g)))⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.ColumnSteps
