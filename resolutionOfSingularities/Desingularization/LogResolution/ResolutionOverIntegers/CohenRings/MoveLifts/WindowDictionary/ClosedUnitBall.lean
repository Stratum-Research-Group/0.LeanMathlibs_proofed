import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormOfChartLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

namespace ClosedUnitBall
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

def closedUnitBall (P : UntiltPoint Vp k K t) (A : Subalgebra k K) (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) : Subalgebra k K where
  carrier := {x | x ∈ P.R ∧ P.seminorm x ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨P.R.mul_mem ha hb, ?_⟩
    rw [seminorm_mul (ChartDistanceProperties.untiltFieldIsValued Vp) P ha hb]
    exact mul_le_one₀ ha' (seminorm_nonneg P _) hb'
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨P.R.add_mem ha hb, (seminorm_add_le_max (ChartDistanceProperties.untiltFieldIsValued Vp) P ha hb).trans (max_le ha' hb')⟩
  algebraMap_mem' := fun r => hA _ (A.algebraMap_mem r)

variable {P : UntiltPoint Vp k K t} {A : Subalgebra k K} {hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1}

theorem le_closedUnitBall : A ≤ closedUnitBall P A hA := fun a ha => hA a ha

theorem seminorm_mul_seminorm_inv {x : K} (hx : x ∈ P.R) (h0 : x ≠ 0) (hi : x⁻¹ ∈ P.R) : P.seminorm x * P.seminorm x⁻¹ = 1 := by
  rw [← seminorm_mul (ChartDistanceProperties.untiltFieldIsValued Vp) P hx hi, mul_inv_cancel₀ h0, seminorm_one (ChartDistanceProperties.untiltFieldIsValued Vp)]

theorem seminorm_eq_one_of_le_one_of_inv_le_one {x : K} (hx : x ∈ P.R) (h0 : x ≠ 0) (hi : x⁻¹ ∈ P.R) (h1 : P.seminorm x ≤ 1)
    (h2 : P.seminorm x⁻¹ ≤ 1) : P.seminorm x = 1 := by
  have hm := seminorm_mul_seminorm_inv hx h0 hi
  have n1 := seminorm_nonneg P x
  have n2 := seminorm_nonneg P x⁻¹
  nlinarith

theorem isUnitIn_closedUnitBall_of_seminorm_eq_one {x : K} (hx : x ∈ closedUnitBall P A hA) (h1 : P.seminorm x = 1) : IsUnitIn (closedUnitBall P A hA) x := by
  have hCy := ChartDistanceProperties.untiltFieldIsValued Vp
  have hx' := hx.1
  have hne : P.η ⟨_, hx'⟩ ≠ 0 := by
    intro h0
    have : P.seminorm x = 0 := by
      unfold UntiltPoint.seminorm; rw [dif_pos hx', h0, ((hCy P.ξ P.dist).2.2.2.2.1 0).2 rfl]; rfl
    rw [h1] at this; exact one_ne_zero this
  have hU : IsUnitIn P.R x := by
    by_contra hn; exact hne ((P.ker _).2 hn)
  refine ⟨hx, hU.2.1, hU.2.2, ?_⟩
  have hm := seminorm_mul_seminorm_inv hx' hU.2.1 hU.2.2
  rw [h1, one_mul] at hm
  exact hm.le

theorem seminorm_lt_one_of_not_isUnitIn {x : K} (hx : x ∈ closedUnitBall P A hA) (hn : ¬ IsUnitIn (closedUnitBall P A hA) x) : P.seminorm x < 1 :=
  lt_of_le_of_ne hx.2 (fun h => hn (isUnitIn_closedUnitBall_of_seminorm_eq_one hx h))

theorem isLocalSubalgebra_closedUnitBall : IsLocalSubalgebra (closedUnitBall P A hA) := by
  have hCy := ChartDistanceProperties.untiltFieldIsValued Vp
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hlt | heq
  · right
    have h1x : (1 - x) ∈ closedUnitBall P A hA := (closedUnitBall P A hA).sub_mem (closedUnitBall P A hA).one_mem hx
    apply isUnitIn_closedUnitBall_of_seminorm_eq_one h1x
    apply le_antisymm h1x.2
    have ha := seminorm_add_le_max hCy P h1x.1 hx.1
    rw [sub_add_cancel, seminorm_one hCy] at ha
    rcases le_max_iff.1 ha with h | h
    · exact h
    · exact absurd hlt (not_lt.2 h)
  · left; exact isUnitIn_closedUnitBall_of_seminorm_eq_one hx heq

theorem closedUnitBall_dominates_of_isCenter {R : Subalgebra k K} (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) : Dominates (closedUnitBall P A hA) R := by
  refine ⟨fun x hx => ⟨hR.1 hx, (hR.2 x hx).1⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨⟨hR.1 hx, (hR.2 x hx).1⟩, ?_⟩
  rintro ⟨hxb, hx0, hib⟩
  apply hnu
  have hv1 : P.seminorm x = 1 := seminorm_eq_one_of_le_one_of_inv_le_one hxb.1 hx0 hib.1 hxb.2 hib.2
  by_contra hn
  have := ((hR.2 x hx).2).2 hn
  rw [hv1] at this; exact lt_irrefl _ this

theorem isCenter_of_closedUnitBall_dominates {R : Subalgebra k K} (hd : Dominates (closedUnitBall P A hA) R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
  refine ⟨fun x hx => (hd.1 hx).1, fun f hf => ⟨(hd.1 hf).2, ?_⟩⟩
  constructor
  · intro hlt hU
    have hv := seminorm_eq_one_of_le_one_of_inv_le_one (hd.1 hf).1 hU.2.1 (hd.1 hU.2.2).1 (hd.1 hf).2 (hd.1 hU.2.2).2
    rw [hv] at hlt; exact lt_irrefl _ hlt
  · intro hn
    have h := hd.2 ⟨hf, hn⟩
    exact seminorm_lt_one_of_not_isUnitIn h.1 h.2

variable [FaithfulSMul k K]

theorem exists_mem_spec_isCenter_iff_eq (hB : ChartAxioms k) (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) (hAW : spec A ⊆ W) :
    ∃ R₂ ∈ spec A, Dominates (closedUnitBall P A hA) R₂ ∧ ∀ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ↔ R = R₂ := by
  obtain ⟨R₂, ⟨hR₂, hd₂⟩, -⟩ := hB.centre (isLocalSubalgebra_closedUnitBall (P := P) (A := A) (hA := hA)) le_closedUnitBall
  refine ⟨R₂, hR₂, hd₂, fun R hR => ⟨fun hc => ?_, fun h => h ▸ isCenter_of_closedUnitBall_dominates hd₂⟩⟩
  exact hV.dom_eq hW hR (hAW hR₂) isLocalSubalgebra_closedUnitBall (closedUnitBall_dominates_of_isCenter hc) hd₂

end

end ClosedUnitBall

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
