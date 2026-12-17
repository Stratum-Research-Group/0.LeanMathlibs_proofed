import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.IdealNormConstantOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ChartSeminormsAndCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace UnitBallSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (IsSncInvariantOpen frameBoundaryIdeal)
universe u

namespace NormalizedBlowupSeparated
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianNorm (IsSeparated)

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra Λ K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra Λ K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap Λ A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt {A : Subalgebra Λ K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem mem_localizationAt_of_isIntegral {A : Subalgebra Λ K} {p : Ideal A} (hp : p.IsPrime) (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (x : K) (hx : IsIntegral (localizationAt A p) x) : x ∈ localizationAt A p := by
  letI : Algebra A (localizationAt A p) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt A p)).toRingHom.toAlgebra
  haveI : IsScalarTower A (localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization p.primeCompl (localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  refine (mem_localizationAt_iff hp).2 ⟨⟨_, hA _ hm⟩, m, m.2, ?_⟩
  show x = ((m : A) : K) * x / _
  rw [mul_div_cancel_left₀ _ (coe_ne_zero_of_not_mem m.2)]

theorem mem_normalization_iff {A : Subalgebra Λ K} {x : K} : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap Λ A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem le_normalization (A : Subalgebra Λ K) : A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := fun x hx =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem mem_normalization_of_isIntegral (A : Subalgebra Λ K) (x : K) (hx : IsIntegral (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) x) :
    x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := by
  letI : Algebra A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) := (Subalgebra.inclusion (le_normalization A)).toRingHom.toAlgebra
  haveI : IsScalarTower A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) := ⟨fun y => by
    have hy : IsIntegral A (y : K) := mem_normalization_iff.1 y.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) K)
      (fun a b h => Subtype.ext h)).1 hy⟩
  exact mem_normalization_iff.2 (isIntegral_trans x hx)

theorem isIntegral_mono {A B : Subalgebra Λ K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x := by
  letI : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem le_of_mem_spec {A R : Subalgebra Λ K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt A q

theorem le_of_mem_spec_normalization_adjoin_div {R0 : Subalgebra Λ K} {J0 : Set K} {j j' : K} (hj : j ∈ J0) (hj0 : j ≠ 0) (hj0' : j' ≠ 0)
    (hj' : j' ∈ J0) {R1 R2 B : Subalgebra Λ K}
    (h1 : R1 ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin Λ ((R0 : Set K) ∪ (fun f => f / j) '' J0))))
    (hd1 : Dominates R1 R0)
    (h2 : R2 ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin Λ ((R0 : Set K) ∪ (fun f => f / j') '' J0))))
    (hB1 : Dominates B R1) (hB2 : Dominates B R2) : R2 ≤ R1 := by
  have hA1 := le_of_mem_spec h1
  have hA2 := le_of_mem_spec h2
  have hdiv1 : ∀ f ∈ J0, f / j ∈ R1 := fun f hf =>
    hA1 (NormalizedBlowupSeparated.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hdiv2 : ∀ f ∈ J0, f / j' ∈ R2 := fun f hf =>
    hA2 (NormalizedBlowupSeparated.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hu1 : j' / j ∈ R1 := hdiv1 j' hj'
  have hv2 : j / j' ∈ R2 := hdiv2 j hj
  have huB : IsUnitIn B (j' / j) := ⟨hB1.1 hu1, div_ne_zero hj0' hj0, by rw [inv_div]; exact hB2.1 hv2⟩
  have huR1 : IsUnitIn R1 (j' / j) := by
    by_contra hn
    exact (hB1.2 ⟨hu1, hn⟩).2 huB
  have hv1 : j / j' ∈ R1 := by rw [← inv_div]; exact huR1.2.2
  have hB2R1 : Algebra.adjoin Λ ((R0 : Set K) ∪ (fun f => f / j') '' J0) ≤ R1 := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hd1.1 hx
    · have e : f / j' = f / j * (j / j') := by
        rw [div_mul_div_comm, mul_comm j j', mul_div_mul_right _ _ hj0]
      show f / j' ∈ R1
      rw [e]; exact R1.mul_mem (hdiv1 f hf) hv1
  have hnR1 : ∀ x : K, IsIntegral R1 x → x ∈ R1 := by
    obtain ⟨q, hq, hR1⟩ := h1
    rw [hR1]
    exact NormalizedBlowupSeparated.mem_localizationAt_of_isIntegral hq (NormalizedBlowupSeparated.mem_normalization_of_isIntegral _)
  have hA2R1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin Λ ((R0 : Set K) ∪ (fun f => f / j') '' J0)) ≤ R1 :=
    fun x hx => hnR1 x (NormalizedBlowupSeparated.isIntegral_mono hB2R1 (NormalizedBlowupSeparated.mem_normalization_iff.1 hx))
  obtain ⟨q2, hq2, rfl⟩ := h2
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hA2R1 hx
  · have hbU := NormalizedBlowupSeparated.isUnitIn_localizationAt hb
    have hbB : IsUnitIn B (b : K) := ⟨hB2.1 hbU.1, hbU.2.1, hB2.1 hbU.2.2⟩
    have hbR1 : (b : K) ∈ R1 := hA2R1 b.2
    have hU : IsUnitIn R1 (b : K) := by
      by_contra hn
      exact (hB1.2 ⟨hbR1, hn⟩).2 hbB
    exact hU.2.2

theorem isSeparated_normalizedBlowup {W : PointSpace Λ K} (hW : IsSeparated W) (J : IdealSheaf Λ K) : IsSeparated (normalizedBlowup W J) := by
  rintro R1 ⟨R0, hR0, j, hj, hj0, A, rfl, h1, hd1⟩ R2 ⟨R0', hR0', j', hj', hj0', A', rfl, h2, hd2⟩ B hB hB1 hB2
  have e : R0 = R0' := hW R0 hR0 R0' hR0' B hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.dominates_trans hB1 hd1) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.dominates_trans hB2 hd2)
  subst e
  exact le_antisymm (le_of_mem_spec_normalization_adjoin_div hj' hj0' hj0 hj h2 hd2 h1 hB2 hB1) (le_of_mem_spec_normalization_adjoin_div hj hj0 hj0' hj' h1 hd1 h2 hB1 hB2)

theorem isSeparated_of_isSncInvariantOpen {jj : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {V : PointSpace Λ K} (hV : IsSncInvariantOpen F V) : IsSeparated V := by
  obtain ⟨W₀, ⟨J, -, hW₀⟩, hVW₀⟩ := hV.1
  have hs := isSeparated_normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianNorm.isSeparated_of_subset_isNormalVariety F.var (subset_refl F.X)) J
  rw [← hW₀] at hs
  exact fun R hR R' hR' => hs R (hVW₀.1 hR) R' (hVW₀.1 hR')

end NormalizedBlowupSeparated

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem idealNormConstantOnBall (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) :
    IdealNormConstantOnBall Vp t F := by
  intro hAC V I hV hI P r hr1 hr Q hB
  obtain ⟨W₀, -, hVW₀⟩ := hV.1
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianNorm.idealNorm_eq_of_inBall_of_separated hAC F (NormalizedBlowupSeparated.isSeparated_of_isSncInvariantOpen hV) hI
    (fun R hR => isCoherentIdeal_apply_subset hI (hVW₀.2 R hR)) P r hr1 hr Q hB

end

end UnitBallSubalgebra
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
