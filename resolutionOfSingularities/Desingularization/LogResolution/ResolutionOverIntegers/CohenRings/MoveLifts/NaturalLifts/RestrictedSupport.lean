import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.DominationNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.SupportRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization (isUnitIn_of_le isUnitIn_mul)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt' : ℕ} {tt : Fin mt' → k}

noncomputable def kernelOn (Q : UntiltPoint Vp k K tt) {A : Subalgebra k K} (hA : A ≤ Q.R) : Ideal A :=
  RingHom.ker ((Q.η : Q.R →+* UntiltField Vp Q.ξ).comp (Subalgebra.inclusion hA).toRingHom)

theorem mem_kernelOn_iff (Q : UntiltPoint Vp k K tt) {A : Subalgebra k K} (hA : A ≤ Q.R) (a : A) :
    a ∈ kernelOn Q hA ↔ ¬ IsUnitIn Q.R (a : K) := Q.ker ⟨a, hA a.2⟩

theorem kernelOn_isPrime (hC : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp k K tt) {A : Subalgebra k K} (hA : A ≤ Q.R) :
    (kernelOn Q hA).IsPrime := by
  have : IsDomain (UntiltRing Vp Q.ξ) := (hC Q.ξ Q.dist).2.1
  exact RingHom.ker_isPrime _

theorem localizationAt_kernelOn_le_support (Q : UntiltPoint Vp k K tt) {A : Subalgebra k K} (hA : A ≤ Q.R) :
    localizationAt A (kernelOn Q hA) ≤ Q.R := by
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hA hx
  · exact (not_not.1 (mt (mem_kernelOn_iff Q hA b).2 hb)).2.2

theorem dominates_localizationAt_kernelOn (hC : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp k K tt) {A : Subalgebra k K} (hA : A ≤ Q.R) :
    Dominates Q.R (localizationAt A (kernelOn Q hA)) := by
  refine ⟨localizationAt_kernelOn_le_support Q hA, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨localizationAt_kernelOn_le_support Q hA hx, fun hu => hnu ?_⟩
  obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A _ (kernelOn_isPrime hC Q hA) x hx
  have hbu : IsUnitIn Q.R (b : K) := not_not.1 (mt (mem_kernelOn_iff Q hA b).2 hb)
  have hau : IsUnitIn Q.R (a : K) := by rw [← e]; exact isUnitIn_mul hu hbu
  have ha : a ∉ kernelOn Q hA := fun h => (mem_kernelOn_iff Q hA a).1 h hau
  refine ⟨hx, hu.2.1, ?_⟩
  have ex : x⁻¹ = (b : K) * (a : K)⁻¹ := by
    rw [← e, mul_inv, mul_comm x⁻¹, ← mul_assoc, mul_inv_cancel₀ hbu.2.1, one_mul]
  rw [ex]
  exact mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A _ ha)

noncomputable def restrictSupport (hC : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp k K tt) {A : Subalgebra k K} (hA : A ≤ Q.R) :
    UntiltPoint Vp k K tt where
  ξ := Q.ξ
  dist := Q.dist
  R := localizationAt A (kernelOn Q hA)
  η := Q.η.comp (Subalgebra.inclusion (localizationAt_kernelOn_le_support Q hA)).toRingHom
  ker := fun x => by
    show Q.η ⟨(x : K), localizationAt_kernelOn_le_support Q hA x.2⟩ = 0 ↔ _
    rw [Q.ker]
    constructor
    · intro h hu; exact h (isUnitIn_of_le (localizationAt_kernelOn_le_support Q hA) hu)
    · intro h hu; exact ((dominates_localizationAt_kernelOn hC Q hA).2 ⟨x.2, h⟩).2 hu
  adm := Q.adm
  bdd := Q.bdd

theorem restrictSupport_support (hC : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp k K tt) {A : Subalgebra k K} (hA : A ≤ Q.R) :
    (restrictSupport hC Q hA).R = localizationAt A (kernelOn Q hA) := rfl

theorem restrictSupport_seminorm (hC : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp k K tt) {A : Subalgebra k K} (hA : A ≤ Q.R) {f : K}
    (hf : f ∈ (restrictSupport hC Q hA).R) : (restrictSupport hC Q hA).seminorm f = Q.seminorm f := by
  unfold UntiltPoint.seminorm
  rw [dif_pos hf, dif_pos (localizationAt_kernelOn_le_support Q hA hf)]
  rfl

theorem isCenter_restrictSupport_iff (hC : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp k K tt) {A : Subalgebra k K} (hA : A ≤ Q.R)
    {R : Subalgebra k K} (hle : R ≤ (restrictSupport hC Q hA).R) : IsCenter (restrictSupport hC Q hA) R ↔ IsCenter Q R := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hle.trans (localizationAt_kernelOn_le_support Q hA), fun g hg => ?_⟩
    rw [← restrictSupport_seminorm hC Q hA (hle hg)]
    exact h g hg
  · rintro ⟨-, h⟩
    refine ⟨hle, fun g hg => ?_⟩
    rw [restrictSupport_seminorm hC Q hA (hle hg)]
    exact h g hg

theorem subalgebra_le_support_of_isChartLift {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {Q : UntiltPoint Vp k K tt}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) Q j τ) :
    c.A ≤ Q.R :=
  fun a ha => (hL.1 a ha).1

theorem isChartLift_restrictSupport (hC : UntiltFieldIsValued Vp) {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U}
    {Q : UntiltPoint Vp k K tt} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) Q j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) (restrictSupport hC Q (subalgebra_le_support_of_isChartLift hL)) j τ := by
  refine ⟨fun a ha => ?_, hL.2.1, fun a s hs => ?_⟩
  · have hm : a ∈ (restrictSupport hC Q (subalgebra_le_support_of_isChartLift hL)).R := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ ha
    refine ⟨hm, ?_⟩
    rw [AlgHom.id_apply, restrictSupport_seminorm hC Q _ hm]
    simpa using (hL.1 a ha).2
  · obtain ⟨h, he⟩ := hL.2.2 a s hs
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2, he⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.SupportRestriction
