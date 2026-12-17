import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedChartDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormProperties
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DerivationCriterionCharP
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayGradedRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GradingPreservingMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LexGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart IsLocalRing DirectSum

universe w

section
variable {S : Type w} [CommRing S]

theorem exists_not_mem_mul_mem_of_mem_map_localization (I Q : Ideal S) [Q.IsPrime] (z : S)
    (hz : algebraMap S (Localization.AtPrime Q) z ∈ I.map (algebraMap S (Localization.AtPrime Q))) :
    ∃ μ, μ ∉ Q ∧ μ * z ∈ I := by
  obtain ⟨⟨y, m⟩, hym⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl (Localization.AtPrime Q)).1 hz
  simp only at hym
  rw [← map_mul] at hym
  obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hym
  refine ⟨c * m, ?_, ?_⟩
  · exact (Q.primeCompl.mul_mem c.2 m.2 : ((c : S) * m) ∈ Q.primeCompl)
  · have : (c : S) * m * z = c * y := by rw [← hc]; ring
    rw [this]; exact I.mul_mem_left _ y.2

theorem comap_map_localization_isPrime_minimal (I Q : Ideal S) [hQ : Q.IsPrime] (hIQ : I ≤ Q)
    (hpr : (I.map (algebraMap S (Localization.AtPrime Q))).IsPrime) :
    let P := (I.map (algebraMap S (Localization.AtPrime Q))).comap (algebraMap S (Localization.AtPrime Q))
    P.IsPrime ∧ I ≤ P ∧ P ≤ Q ∧ (∀ x ∈ P, ∃ μ, μ ∉ Q ∧ μ * x ∈ I) ∧ P ∈ I.minimalPrimes := by
  intro P
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hIP : I ≤ P := Ideal.le_comap_map
  have hsat : ∀ x ∈ P, ∃ μ, μ ∉ Q ∧ μ * x ∈ I := fun x hx => exists_not_mem_mul_mem_of_mem_map_localization I Q x hx
  have hPQ : P ≤ Q := by
    intro x hx
    obtain ⟨μ, hμ, h⟩ := hsat x hx
    exact (hQ.mem_or_mem (hIQ h)).resolve_left hμ
  refine ⟨hP, hIP, hPQ, hsat, ⟨hP, hIP⟩, ?_⟩
  rintro P' ⟨hP', hIP'⟩ hle x hx
  obtain ⟨μ, hμ, h⟩ := hsat x hx
  exact (hP'.mem_or_mem (hIP' h)).resolve_left (fun h' => hμ (hPQ (hle h')))

end

section
variable {S : Type w} [CommRing S] {j : ℕ} (𝒜 : (Fin j → ℤ) → AddSubgroup S) [GradedRing 𝒜]

theorem exists_homogeneous_not_mem_mul_mem {I Q : Ideal S} (hI : I.IsHomogeneous 𝒜) {x u : S} {e : Fin j → ℤ} (hx : x ∈ 𝒜 e)
    (hu : u ∉ Q) (hux : u * x ∈ I) : ∃ d, ∃ v ∈ 𝒜 d, v ∉ Q ∧ v * x ∈ I := by
  classical
  by_contra hno
  push Not at hno
  apply hu
  rw [← DirectSum.sum_support_decompose 𝒜 u]
  refine Ideal.sum_mem _ fun d _ => ?_
  by_contra hdQ
  apply hno d _ (decompose 𝒜 u d).2 hdQ
  rw [← DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 hx]
  exact hI (d + e) hux

theorem forall_exists_homogeneous_not_mem_mul_mem {I Q P : Ideal S} (hI : I.IsHomogeneous 𝒜) (hP : P.IsHomogeneous 𝒜)
    (hsat : ∀ x ∈ P, ∃ μ, μ ∉ Q ∧ μ * x ∈ I) (hQ : Q.IsPrime) :
    ∀ x ∈ P, ∃ d, ∃ v ∈ 𝒜 d, v ∉ Q ∧ v * x ∈ I := by
  classical
  let J : Ideal S :=
    { carrier := {x | ∃ d, ∃ v ∈ 𝒜 d, v ∉ Q ∧ v * x ∈ I}
      zero_mem' := ⟨0, 1, SetLike.GradedOne.one_mem, fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h),
        by simp⟩
      add_mem' := by
        rintro a b ⟨d1, v1, h1, hq1, ha⟩ ⟨d2, v2, h2, hq2, hb⟩
        refine ⟨d1 + d2, v1 * v2, SetLike.GradedMul.mul_mem h1 h2,
          fun h => (hQ.mem_or_mem h).elim hq1 hq2, ?_⟩
        have : v1 * v2 * (a + b) = v2 * (v1 * a) + v1 * (v2 * b) := by ring
        rw [this]
        exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)
      smul_mem' := by
        rintro c a ⟨d, v, h, hq, ha⟩
        refine ⟨d, v, h, hq, ?_⟩
        have : v * (c • a) = c * (v * a) := by rw [smul_eq_mul]; ring
        rw [this]; exact I.mul_mem_left _ ha }
  intro x hx
  show x ∈ J
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Ideal.sum_mem _ fun e _ => ?_
  have hxe : (decompose 𝒜 x e : S) ∈ P := hP e hx
  obtain ⟨μ, hμ, h⟩ := hsat _ hxe
  exact exists_homogeneous_not_mem_mul_mem 𝒜 hI (decompose 𝒜 x e).2 hμ h

theorem exists_homogeneous_forall_mul_mem_of_fg {I Q P : Ideal S} (hQ : Q.IsPrime) (hfg : P.FG)
    (hk : ∀ x ∈ P, ∃ d, ∃ v ∈ 𝒜 d, v ∉ Q ∧ v * x ∈ I) :
    ∃ d, ∃ v ∈ 𝒜 d, v ∉ Q ∧ ∀ x ∈ P, v * x ∈ I := by
  classical
  obtain ⟨T, hT⟩ := hfg
  have key : ∀ T' : Finset S, (∀ t ∈ T', t ∈ P) → ∃ d, ∃ v ∈ 𝒜 d, v ∉ Q ∧ ∀ t ∈ T', v * t ∈ I := by
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨0, 1, SetLike.GradedOne.one_mem,
        fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    | insert a T' _ ih =>
      intro hmem
      obtain ⟨d1, v1, h1, hq1, hv1⟩ := ih fun t ht => hmem t (Finset.mem_insert_of_mem ht)
      obtain ⟨d2, v2, h2, hq2, hv2⟩ := hk a (hmem a (Finset.mem_insert_self a T'))
      refine ⟨d1 + d2, v1 * v2, SetLike.GradedMul.mul_mem h1 h2,
        fun h => (hQ.mem_or_mem h).elim hq1 hq2, fun t ht => ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · rw [mul_assoc]; exact I.mul_mem_left _ hv2
      · rw [mul_comm v1, mul_assoc]; exact I.mul_mem_left _ (hv1 t ht)
  obtain ⟨d, v, hv, hq, hvT⟩ := key T (fun t ht => hT ▸ Ideal.subset_span ht)
  refine ⟨d, v, hv, hq, fun x hx => ?_⟩
  rw [← hT] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hvT y hy
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact I.add_mem ha hb
  | smul c a _ ha =>
    have : v * (c • a) = c * (v * a) := by rw [smul_eq_mul]; ring
    rw [this]; exact I.mul_mem_left _ ha

theorem exists_homogeneous_prime_mul_mem_of_isPrime_map [IsNoetherianRing S] {I Q : Ideal S} [hQ : Q.IsPrime] (hI : I.IsHomogeneous 𝒜) (hIQ : I ≤ Q)
    (hpr : (I.map (algebraMap S (Localization.AtPrime Q))).IsPrime) :
    ∃ d, ∃ f ∈ 𝒜 d, f ∉ Q ∧ ∃ P : Ideal S, P.IsPrime ∧ I ≤ P ∧ P ≤ Q ∧ ∀ x ∈ P, f * x ∈ I := by
  obtain ⟨hP, hIP, hPQ, hsat, hmin⟩ := comap_map_localization_isPrime_minimal I Q hIQ hpr
  have hPh := GradedEtalePresentation.isHomogeneous_of_mem_minimalPrimes 𝒜 hI hmin
  obtain ⟨d, f, hf, hfQ, hk⟩ := exists_homogeneous_forall_mul_mem_of_fg 𝒜 hQ (IsNoetherian.noetherian _)
    (forall_exists_homogeneous_not_mem_mul_mem 𝒜 hI hPh hsat hQ)
  exact ⟨d, f, hf, hfQ, _, hP, hIP, hPQ, hk⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousPrimeLocalization
