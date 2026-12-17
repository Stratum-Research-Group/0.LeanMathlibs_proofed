import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PartialRegularSystemOfParameters
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n : ℕ}

theorem exists_isHomogeneous_eq_unit_mul_of_eq_unit_mul_prod_pow (G : TorusGrading k K n) {B : Subalgebra k K} (hB : G.IsHomogeneous B) {q0 : Ideal B} [hq0 : q0.IsPrime]
    [IsRegularLocalRing (localizationAt B q0)] {s : ℕ} (x0 : Fin s → localizationAt B q0) (hx0 : IsPartOfRegularSystemOfParameters x0) (α : Fin s → ℕ)
    (hα : ∀ l, 1 ≤ α l) (g : B) (hg : IsHomogeneous G (g : K)) (u : localizationAt B q0) (hu : IsUnit u)
    (hgx : toLocalization B q0 g = u * ∏ l, x0 l ^ α l) (i : Fin s) :
    ∃ t : B, IsHomogeneous G (t : K) ∧ ∃ v : localizationAt B q0, IsUnit v ∧ toLocalization B q0 t = v * x0 i := by
  classical
  letI := (toLocalization B q0).toAlgebra
  have := isLocalization_localizationAt B q0
  obtain ⟨hp, hnd⟩ := prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x0 hx0
  letI : DecidableEq (Lex (Fin n → ℤ)) := LinearOrder.toDecidableEq
  letI : GradedRing (GradedPiece.gradedPiece G B) := GradedPiece.gradedRingOfIsHomogeneous G hB
  haveI hsp : (Ideal.span {x0 i}).IsPrime := (Ideal.span_singleton_prime (hp i).ne_zero).2 (hp i)
  set P := Ideal.comap (algebraMap B (localizationAt B q0)) (Ideal.span {x0 i}) with hPdef
  have hPprime : P.IsPrime := Ideal.comap_isPrime _ _
  have hgP : g ∈ P := by
    show algebraMap B (localizationAt B q0) g ∈ Ideal.span {x0 i}
    change toLocalization B q0 g ∈ _
    rw [hgx]
    refine Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 ?_)
    exact dvd_trans (dvd_pow_self _ (by have := hα i; omega)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hPq0 : P ≤ q0 := by
    intro b hb
    have hb' : algebraMap B (localizationAt B q0) b ∈ Ideal.span {x0 i} := hb
    have hm : algebraMap B (localizationAt B q0) b ∈ maximalIdeal (localizationAt B q0) :=
      (Ideal.span_singleton_le_iff_mem _).2 (hx0.1 i) hb'
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (localizationAt B q0) q0 b).1 hm
  have hmin : ∀ P' : Ideal B, P'.IsPrime → g ∈ P' → P' ≤ P → P ≤ P' := by
    intro P' hP' hgP' hle
    have hdisj : Disjoint (q0.primeCompl : Set B) (P' : Set B) :=
      Set.disjoint_left.2 fun b hb hbP => hb (hPq0 (hle hbP))
    have hmap := IsLocalization.isPrime_of_isPrime_disjoint q0.primeCompl (localizationAt B q0) P' hP' hdisj
    have h1 : u * ∏ l, x0 l ^ α l ∈ P'.map (algebraMap B (localizationAt B q0)) := by
      rw [← hgx]; exact Ideal.mem_map_of_mem _ hgP'
    have h2 : ∏ l, x0 l ^ α l ∈ P'.map (algebraMap B (localizationAt B q0)) := by
      have := Ideal.mul_mem_left _ (↑hu.unit⁻¹) h1
      rwa [← mul_assoc, hu.val_inv_mul, one_mul] at this
    obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hmap)).1 h2
    have hj' : x0 j ∈ P'.map (algebraMap B (localizationAt B q0)) := hmap.mem_of_pow_mem _ hj
    have hji : x0 j ∈ Ideal.span {x0 i} := ((Ideal.map_mono hle).trans Ideal.map_comap_le) hj'
    have hij : i = j := by
      by_contra hne
      exact hnd i j hne (Ideal.mem_span_singleton.1 hji)
    subst hij
    intro b hb
    have hb' : algebraMap B (localizationAt B q0) b ∈ Ideal.span {x0 i} := hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hb'
    have : algebraMap B (localizationAt B q0) b ∈ P'.map (algebraMap B (localizationAt B q0)) := by
      rw [← hc]; exact Ideal.mul_mem_left _ _ hj'
    rw [← IsLocalization.under_map_of_isPrime_disjoint q0.primeCompl (localizationAt B q0) hP' hdisj]
    exact this
  obtain ⟨l, hl⟩ := hg
  have hcore := hPprime.homogeneousCore (𝒜 := GradedPiece.gradedPiece G B)
  have hgcore : g ∈ (P.homogeneousCore (GradedPiece.gradedPiece G B)).toIdeal :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨toLex l, GradedPiece.mem_gradedPiece.2 hl⟩ hgP
  have heq : (P.homogeneousCore (GradedPiece.gradedPiece G B)).toIdeal = P :=
    le_antisymm (Ideal.toIdeal_homogeneousCore_le _ _)
      (hmin _ hcore hgcore (Ideal.toIdeal_homogeneousCore_le _ _))
  have hPhom : P.IsHomogeneous (GradedPiece.gradedPiece G B) := heq ▸ (P.homogeneousCore _).isHomogeneous
  obtain ⟨T, hT⟩ := (Ideal.IsHomogeneous.iff_exists (GradedPiece.gradedPiece G B) P).1 hPhom
  have hmapP : P.map (algebraMap B (localizationAt B q0)) = Ideal.span {x0 i} :=
    IsLocalization.map_under q0.primeCompl _ _
  rw [hT, Ideal.map_span] at hmapP
  obtain ⟨t', ht', v, hv, htv⟩ := exists_mem_eq_unit_mul_of_span_eq_span_singleton _ (hp i).ne_zero hmapP
  obtain ⟨_, ⟨t, htT, rfl⟩, rfl⟩ := ht'
  obtain ⟨l', hl'⟩ := t.2
  exact ⟨t, ⟨ofLex l', GradedPiece.mem_gradedPiece.1 hl'⟩, v, hv, htv⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
