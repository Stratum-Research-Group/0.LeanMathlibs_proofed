import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.AffineBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.NodeChartRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.BlowupRegularSequence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization IsLocalRing Polynomial
universe u

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {KY : Type u} [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]

theorem exists_isRegularLocalRing_of_isRegularRing_quotient_span [IsNoetherianRing Λ] (C : Subalgebra Λ KY) [IsNoetherianRing C] (t : C) (ht0 : (t : KY) ≠ 0)
    (hr : IsRegularRing (C ⧸ Ideal.span {t})) {R : Subalgebra Λ KY} (hR : R ∈ spec C) (hu : ¬ IsUnitIn R (t : KY)) :
    ∃ _ : IsRegularLocalRing R, ∃ hT : (t : KY) ∈ R, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters ![(⟨_, hT⟩ : R)] := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hle : C ≤ R := ((hB.spec_iff).1 hR).2.1
  obtain ⟨P, hP, hPU, -, hloc⟩ := hB.atPrime hle hR
  let _ : Algebra C R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsLocalization.AtPrime R P := hloc
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  have htP : t ∈ P := (hPU t).2 hu
  have hTR : (t : KY) ∈ R := hle t.2
  have hx_eq : algebraMap C R t = ⟨_, hTR⟩ := Subtype.ext rfl
  have hx : algebraMap C R t ∈ maximalIdeal R := (IsLocalization.AtPrime.to_map_mem_maximal_iff R P t).2 htP
  have hx0 : algebraMap C R t ≠ 0 := by
    rw [hx_eq]; intro h; exact ht0 (congrArg Subtype.val h)
  have hnz : algebraMap C R t ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx0
  set I : Ideal C := Ideal.span {t} with hI
  have hIP : I ≤ P := by rw [hI, Ideal.span_le, Set.singleton_subset_iff]; exact htP
  have : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hsub : Algebra.algebraMapSubmonoid (C ⧸ I) P.primeCompl = (P.map (Ideal.Quotient.mk I)).primeCompl := by
    ext z
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    constructor
    · rintro ⟨c', hc', hcc⟩
      show _ ∉ _
      rw [← hcc]
      exact fun h => hc' ((Ideal.mem_quotient_iff_mem hIP).1 h)
    · intro hc
      exact ⟨c, fun h => hc ((Ideal.mem_quotient_iff_mem hIP).2 h), rfl⟩
  have hloc2 : IsLocalization.AtPrime (R ⧸ I.map (algebraMap C R)) (P.map (Ideal.Quotient.mk I)) := by
    unfold IsLocalization.AtPrime; rw [← hsub]; infer_instance
  have hl : IsRegularLocalRing (Localization.AtPrime (P.map (Ideal.Quotient.mk I))) :=
    hr.isRegularLocalRing_localization _
  have hq : IsRegularLocalRing (R ⧸ I.map (algebraMap C R)) :=
    IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime (P.map (Ideal.Quotient.mk I)))
      (IsLocalization.algEquiv (P.map (Ideal.Quotient.mk I)).primeCompl _ _).toRingEquiv
  have hmap : I.map (algebraMap C R) = Ideal.span {algebraMap C R t} := by
    rw [hI, Ideal.map_span, Set.image_singleton]
  rw [hmap] at hq
  obtain ⟨hreg, hpart⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity.isRegularLocalRing_of_quotient_span_singleton hx hnz hq
  rw [hx_eq] at hpart
  exact ⟨hreg, hTR, hpart⟩

theorem isNoetherianRing_affineBlowupTower (A : Subalgebra Λ KY) [IsNoetherianRing A] (x : KY) (g : ℕ → KY) :
    ∀ n, IsNoetherianRing (affineBlowupTower A x g n)
  | 0 => ‹IsNoetherianRing A›
  | n + 1 => by
    have := isNoetherianRing_affineBlowupTower A x g n
    exact isNoetherianRing_of_surjective _ _ _ (eval₂RingHom_adjoinSingleton_surjective (affineBlowupTower A x g n) (g n / x))

theorem affineBlowupTower_le_away [IsNoetherianRing Λ] (A : Subalgebra Λ KY) {x : KY} (hxA : x ∈ A) (g : ℕ → KY) (hg : ∀ i, g i ∈ A) :
    ∀ n, affineBlowupTower A x g n ≤ away A x
  | 0 => fun z hz => Algebra.subset_adjoin (Or.inl hz)
  | n + 1 => by
    refine Algebra.adjoin_le ?_
    rintro z (hz | hz)
    · exact affineBlowupTower_le_away A hxA g hg n hz
    · rw [Set.mem_singleton_iff] at hz
      rw [hz, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hg n))) (Algebra.subset_adjoin (Or.inr rfl))

theorem mem_spec_of_isUnitIn [IsNoetherianRing Λ] (A C : Subalgebra Λ KY) {x : KY} (hxA : x ∈ A) (hx0 : x ≠ 0)
    (hAC : A ≤ C) (hCa : C ≤ away A x) {R : Subalgebra Λ KY} (hR : R ∈ spec C) (hu : IsUnitIn R x) : R ∈ spec A := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  obtain ⟨hloc, hle, hfr⟩ := (hB.spec_iff).1 hR
  refine (hB.spec_iff).2 ⟨hloc, le_trans hAC hle, fun z hz => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr z hz
  obtain ⟨m, hm⟩ := (hB.mem_away hxA hx0).1 (hCa ha)
  obtain ⟨n, hn⟩ := (hB.mem_away hxA hx0).1 (hCa hb)
  refine ⟨x ^ n * (x ^ m * a), A.mul_mem (A.pow_mem hxA n) hm, x ^ m * (x ^ n * b), A.mul_mem (A.pow_mem hxA m) hn, ?_, ?_⟩
  · exact Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity.isUnitIn_pow hu m) (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity.isUnitIn_pow hu n) hbu)
  · have hb0 : b ≠ 0 := hbu.2.1
    field_simp

theorem exists_isRegularLocalRing_of_mem_spec_affineBlowupTower [IsNoetherianRing Λ] (A : Subalgebra Λ KY) [IsNoetherianRing A] (hA : IsRegularRing A) (x : A)
    (g : ℕ → A) (r : ℕ) (hr : IsRegularSequence A x g r) (hq : IsRegularRing (A ⧸ prefixIdeal A x g r)) {R : Subalgebra Λ KY}
    (hR : R ∈ spec (affineBlowupTower A (x : KY) (fun i => (g i : KY)) r)) :
    ∃ _ : IsRegularLocalRing R, ¬ IsUnitIn R (x : KY) → ∃ hT : (x : KY) ∈ R, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters ![(⟨_, hT⟩ : R)] := by
  have := isNoetherianRing_affineBlowupTower A (x : KY) (fun i => (g i : KY)) r
  by_cases hu : IsUnitIn R (x : KY)
  · have hRA := mem_spec_of_isUnitIn A _ x.2 hr.1 (le_affineBlowupTower A _ _ r) (affineBlowupTower_le_away A x.2 _ (fun i => (g i).2) r) hR hu
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity.isRegularLocalRing_of_mem_spec hA hRA, fun h => absurd hu h⟩
  · obtain ⟨h1, h2⟩ := exists_isRegularLocalRing_of_isRegularRing_quotient_span (affineBlowupTower A (x : KY) (fun i => (g i : KY)) r) (toAffineBlowupTower A x g r x) hr.1
      (isRegularRing_affineBlowupTower_quotient_span A x g r hr hq) hR hu
    exact ⟨h1, fun _ => h2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.BlowupRegularSequence
