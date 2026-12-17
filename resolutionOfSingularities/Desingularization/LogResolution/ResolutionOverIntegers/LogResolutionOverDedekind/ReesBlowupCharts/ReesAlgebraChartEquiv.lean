import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ReesBlowupCharts.BlowupChartsOverAffineOpens
open Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupChartsAndQuasiExcellence

open Desingularization.Blowup

section

variable {R : Type u} [CommRing R]

theorem algebraMap_self_mul_invSelf (s : R) :
    algebraMap R (Localization.Away s) s * Localization.Away.invSelf s = 1 := by
  have h : Localization.Away.invSelf s = Localization.mk 1 ⟨s, Submonoid.mem_powers s⟩ := rfl
  rw [h, Localization.mk_eq_mk', mul_comm, IsLocalization.mk'_spec, map_one]

noncomputable def reesAlgebraEval (I : Ideal R) (s : R) : ↥(reesAlgebra I) →+* Localization.Away s :=
  (Polynomial.eval₂RingHom (algebraMap R (Localization.Away s)) (Localization.Away.invSelf s)).comp
    ((reesAlgebra I).val : ↥(reesAlgebra I) →+* R[X])

theorem reesAlgebraEval_apply (I : Ideal R) (s : R) (p : ↥(reesAlgebra I)) :
    reesAlgebraEval I s p =
      Polynomial.eval₂ (algebraMap R (Localization.Away s)) (Localization.Away.invSelf s) (p : R[X]) :=
  rfl

theorem reesAlgebraEval_monomial (I : Ideal R) (s : R) (p : ↥(reesAlgebra I)) (n : ℕ) (c : R)
    (hp : (p : R[X]) = Polynomial.monomial n c) :
    reesAlgebraEval I s p = algebraMap R (Localization.Away s) c * Localization.Away.invSelf s ^ n := by
  rw [reesAlgebraEval_apply, hp, Polynomial.eval₂_monomial]

theorem reesAlgebraEval_reesGenerator (I : Ideal R) (a : ↥I) : reesAlgebraEval I (a : R) (Desingularization.Blowup.reesGenerator I a) = 1 := by
  rw [reesAlgebraEval_monomial I (a : R) (Desingularization.Blowup.reesGenerator I a) 1 (a : R) (Desingularization.Blowup.reesGenerator_coe I a), pow_one,
    algebraMap_self_mul_invSelf]

theorem isUnit_reesAlgebraEval_reesGenerator (I : Ideal R) (a : ↥I) :
    IsUnit (reesAlgebraEval I (a : R) (Desingularization.Blowup.reesGenerator I a)) := by
  rw [reesAlgebraEval_reesGenerator]
  exact isUnit_one

noncomputable def reesAlgebraLocalizationAwayEval (I : Ideal R) (a : ↥I) :
    Localization.Away (Desingularization.Blowup.reesGenerator I a) →+* Localization.Away (a : R) :=
  IsLocalization.Away.lift (Desingularization.Blowup.reesGenerator I a) (isUnit_reesAlgebraEval_reesGenerator I a)

theorem reesAlgebraLocalizationAwayEval_mk (I : Ideal R) (a : ↥I) (p d : ↥(reesAlgebra I))
    (hd : d ∈ Submonoid.powers (Desingularization.Blowup.reesGenerator I a)) :
    reesAlgebraLocalizationAwayEval I a (Localization.mk p ⟨d, hd⟩) = reesAlgebraEval I (a : R) p := by
  rw [Localization.mk_eq_mk']
  unfold reesAlgebraLocalizationAwayEval IsLocalization.Away.lift
  rw [IsLocalization.lift_mk'_spec]
  obtain ⟨k, hk⟩ := hd
  show reesAlgebraEval I (a : R) p = reesAlgebraEval I (a : R) d * reesAlgebraEval I (a : R) p
  rw [← hk, map_pow, reesAlgebraEval_reesGenerator, one_pow, one_mul]

noncomputable def reesChartEval (I : Ideal R) (a : ↥I) :
    HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I a) →+* Localization.Away (a : R) :=
  (reesAlgebraLocalizationAwayEval I a).comp
    (algebraMap (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I a))
      (Localization (Submonoid.powers (Desingularization.Blowup.reesGenerator I a))))

theorem reesChartEval_apply (I : Ideal R) (a : ↥I)
    (x : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I a)) :
    reesChartEval I a x = reesAlgebraLocalizationAwayEval I a (HomogeneousLocalization.val x) := rfl

theorem reesChartEval_eq_reesAlgebraEval_num (I : Ideal R) (a : ↥I)
    (x : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I a)) :
    reesChartEval I a x = reesAlgebraEval I (a : R) (HomogeneousLocalization.num x) := by
  rw [reesChartEval_apply, HomogeneousLocalization.eq_num_div_den x]
  exact reesAlgebraLocalizationAwayEval_mk I a _ _ _

theorem exists_monomial_num (I : Ideal R) (a : ↥I)
    (x : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I a)) :
    ∃ c ∈ I ^ HomogeneousLocalization.deg x,
      (HomogeneousLocalization.num x : R[X]) = Polynomial.monomial (HomogeneousLocalization.deg x) c :=
  (Desingularization.Blowup.mem_reesGrading_iff_monomial I _ _).1 (HomogeneousLocalization.num_mem_deg x)

theorem reesChartEval_chartRingHom (I : Ideal R) (a : ↥I) (r : R) :
    reesChartEval I a (Desingularization.Blowup.chartRingHom I a r) = algebraMap R (Localization.Away (a : R)) r := by
  rw [reesChartEval_apply]
  show reesAlgebraLocalizationAwayEval I a (Localization.mk ((Desingularization.Blowup.reesDegreeZeroEquiv I r : ↥(reesAlgebra I)))
    ⟨1, Submonoid.one_mem _⟩) = _
  rw [reesAlgebraLocalizationAwayEval_mk, reesAlgebraEval_monomial I (a : R) _ 0 r (by
    rw [Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe, Polynomial.monomial_zero_left]), pow_zero, mul_one]

theorem reesChartEval_chartFraction (I : Ideal R) (a b : ↥I) :
    reesChartEval I a (Desingularization.Blowup.chartFraction I a b) =
      algebraMap R (Localization.Away (a : R)) (b : R) * Localization.Away.invSelf (a : R) := by
  rw [reesChartEval_apply, Desingularization.Blowup.chartFraction_eq_mk, HomogeneousLocalization.val_mk]
  rw [reesAlgebraLocalizationAwayEval_mk, reesAlgebraEval_monomial I (a : R) (Desingularization.Blowup.reesGenerator I b) 1 (b : R) (Desingularization.Blowup.reesGenerator_coe I b), pow_one]

theorem reesChartEval_injective (I : Ideal R) (a : ↥I) : Function.Injective (reesChartEval I a) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, -, hnum⟩ := exists_monomial_num I a x
  rw [reesChartEval_eq_reesAlgebraEval_num, reesAlgebraEval_monomial I (a : R) _ _ c hnum] at hx
  have h0 : algebraMap R (Localization.Away (a : R)) c = 0 := by
    have h1 := congrArg (· * algebraMap R (Localization.Away (a : R)) ((a : R) ^
      HomogeneousLocalization.deg x)) hx
    rw [zero_mul, map_pow, mul_assoc, ← mul_pow, mul_comm (Localization.Away.invSelf (a : R)),
      algebraMap_self_mul_invSelf, one_pow, mul_one] at h1
    exact h1
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (a : R)) (Localization.Away (a : R)) c).1 h0
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
    HomogeneousLocalization.eq_num_div_den, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨Desingularization.Blowup.reesGenerator I a ^ k, k, rfl⟩, ?_⟩
  apply Subtype.ext
  show ((Desingularization.Blowup.reesGenerator I a : R[X]) ^ k * (HomogeneousLocalization.num x : R[X])) = 0
  rw [Desingularization.Blowup.reesGenerator_coe, hnum, Polynomial.monomial_pow, Polynomial.monomial_mul_monomial, one_mul]
  rw [show (a : R) ^ k * c = 0 from hk, Polynomial.monomial_zero_right]

end

section

variable {R : Type u} [CommRing R] {m : ℕ} (g : Fin m → R) (i : Fin m)

theorem isLocalizationMk_eq_mul_invSelf (k : Fin m) :
    IsLocalization.mk' (Localization.Away (g i)) (g k)
        (⟨g i, Submonoid.mem_powers _⟩ : Submonoid.powers (g i)) =
      algebraMap R (Localization.Away (g i)) (g k) * Localization.Away.invSelf (g i) := by
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  show _ = Localization.mk 1 _
  rw [Localization.mk_eq_mk']

theorem mul_invSelf_mem_blowupChartSubalgebra {x : R} (hx : x ∈ Ideal.span (Set.range g)) :
    algebraMap R (Localization.Away (g i)) x * Localization.Away.invSelf (g i) ∈
      Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions.blowupChartSubalgebra g i := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [← isLocalizationMk_eq_mul_invSelf]
    exact Algebra.subset_adjoin ⟨k, rfl⟩
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add, add_mul]; exact add_mem hy hz
  | smul r y _ hy =>
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) hy

theorem mul_invSelf_pow_mem_blowupChartSubalgebra (n : ℕ) :
    ∀ c ∈ Ideal.span (Set.range g) ^ n,
      algebraMap R (Localization.Away (g i)) c * Localization.Away.invSelf (g i) ^ n ∈
        Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions.blowupChartSubalgebra g i := by
  induction n with
  | zero =>
    intro c _
    rw [pow_zero, mul_one]
    exact Subalgebra.algebraMap_mem _ c
  | succ n ih =>
    intro c hc
    rw [pow_succ'] at hc
    refine Submodule.mul_induction_on hc (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    · have e : algebraMap R (Localization.Away (g i)) (y * z) *
          Localization.Away.invSelf (g i) ^ (n + 1) =
          (algebraMap R (Localization.Away (g i)) y * Localization.Away.invSelf (g i)) *
            (algebraMap R (Localization.Away (g i)) z * Localization.Away.invSelf (g i) ^ n) := by
        rw [map_mul, pow_succ]; ring
      rw [e]
      exact Subalgebra.mul_mem _ (mul_invSelf_mem_blowupChartSubalgebra g i hy) (ih z hz)
    · rw [map_add, add_mul]; exact add_mem hy hz

end

theorem reesChartRingEquivBlowupChartSubalgebra : ReesChartRingEquivBlowupChartSubalgebra.{u} := by
  intro R _ I m g hI i hg
  subst hI
  have hmem : ∀ x : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading (Ideal.span (Set.range g)))
      (Desingularization.Blowup.reesGenerator (Ideal.span (Set.range g)) ⟨g i, hg⟩),
      reesChartEval (Ideal.span (Set.range g)) ⟨g i, hg⟩ x ∈ Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions.blowupChartSubalgebra g i := by
    intro x
    obtain ⟨c, hc, hnum⟩ := exists_monomial_num _ _ x
    rw [reesChartEval_eq_reesAlgebraEval_num, reesAlgebraEval_monomial _ _ _ _ c hnum]
    exact mul_invSelf_pow_mem_blowupChartSubalgebra g i _ c hc
  let F := (reesChartEval (Ideal.span (Set.range g)) ⟨g i, hg⟩).codRestrict
    (Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions.blowupChartSubalgebra g i) hmem
  let S : Subalgebra R (Localization.Away (g i)) :=
    { (reesChartEval (Ideal.span (Set.range g)) ⟨g i, hg⟩).rangeS with
      algebraMap_mem' := fun r => ⟨_, reesChartEval_chartRingHom _ ⟨g i, hg⟩ r⟩ }
  have hle : Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions.blowupChartSubalgebra g i ≤ S := by
    apply Algebra.adjoin_le
    rintro _ ⟨k, rfl⟩
    refine ⟨Desingularization.Blowup.chartFraction _ ⟨g i, hg⟩ ⟨g k, Ideal.subset_span (Set.mem_range_self k)⟩, ?_⟩
    rw [reesChartEval_chartFraction]
    exact (isLocalizationMk_eq_mul_invSelf g i k).symm
  have hbij : Function.Bijective F := by
    refine ⟨fun x y hxy => reesChartEval_injective _ _ (congrArg Subtype.val hxy), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hle y.2
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨RingEquiv.ofBijective F hbij, RingHom.ext fun r => Subtype.ext ?_⟩
  exact reesChartEval_chartRingHom _ ⟨g i, hg⟩ r

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupChartsAndQuasiExcellence
