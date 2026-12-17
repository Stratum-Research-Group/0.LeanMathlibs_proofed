import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltCorrespondenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u
namespace CanonicalLift
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
theorem isUnitIn_iff_isUnit {R : Subalgebra k K} (a : R) : IsUnitIn R (a : K) ↔ IsUnit a :=
  ⟨fun h => IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1)), fun h => by
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have e : (a : K) * b = 1 := congrArg Subtype.val hb
    exact ⟨a.2, left_ne_zero_of_mul_eq_one e, by rw [inv_eq_of_mul_eq_one_right e]; exact b.2⟩⟩
theorem eq_of_dominates_of_mem_space {j : ℕ} (F : EquivariantBoundaryVariety k K j) {RB Rb : Subalgebra k K} (hRB : RB ∈ F.X) (hRb : Rb ∈ F.X)
    (hloc : ∀ x ∈ RB, ∀ y ∈ RB, IsUnitIn RB (x + y) → IsUnitIn RB x ∨ IsUnitIn RB y) (hd : Dominates RB Rb) : Rb = RB := by
  have : IsLocalRing RB := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    have h1 : IsUnitIn RB ((a : K) + ((1 - a : RB) : K)) := by
      rw [show (a : K) + ((1 - a : RB) : K) = 1 by push_cast; ring]; exact ⟨RB.one_mem, one_ne_zero, by rw [inv_one]; exact RB.one_mem⟩
    rcases hloc _ a.2 _ (1 - a).2 h1 with h | h
    · exact Or.inl ((isUnitIn_iff_isUnit a).1 h)
    · exact Or.inr ((isUnitIn_iff_isUnit (1 - a)).1 h)
  let L : LocalSubring K := LocalSubring.mk RB.toSubring (isLocalRing := inferInstanceAs (IsLocalRing RB))
  obtain ⟨B, hle, hlh⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := ⟨B.toSubring.toSubsemiring, fun c => hle (RB.algebraMap_mem c)⟩
  have hval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := fun x => B.mem_or_inv_mem x
  have hdom : Dominates O RB := by
    refine ⟨fun x hx => hle hx, fun x hx => ⟨hle hx.1, fun hu => hx.2 ?_⟩⟩
    have hu' : IsUnit (Subring.inclusion hle ⟨x, hx.1⟩) := by
      obtain ⟨-, hne, hinv⟩ := hu
      exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
    exact (isUnitIn_iff_isUnit (R := RB) ⟨x, hx.1⟩).2 (hlh.map_nonunit _ hu')
  have hdom' : Dominates O Rb := ⟨hd.1.trans hdom.1, hd.2.trans hdom.2⟩
  exact F.var.2 Rb hRb RB hRB O hval hdom' hdom

theorem isUnitIn_of_seminorm_ne_zero [FaithfulSMul k K] (P : UntiltPoint Vp k K t) {x : K} (hx : x ∈ P.R) (h : P.seminorm x ≠ 0) : IsUnitIn P.R x := by
  obtain ⟨w, hwR, hwv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq P
  by_contra hn
  exact h ((hwv x).symm.trans ((w.supp x (hwR ▸ hx)).2 (hwR ▸ hn)))
theorem exists_isCenter_of_le_one [FaithfulSMul k K] (P : UntiltPoint Vp k K t) (A : Subalgebra k K)
    (hA : ∀ a : A, (a : K) ∈ P.R ∧ P.seminorm (a : K) ≤ 1) : ∃ R ∈ spec A, IsCenter P R := by
  obtain ⟨w, hwR, hwv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq P
  have vadd : ∀ {x y : K}, x ∈ P.R → y ∈ P.R → P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := fun hx hy => by
    simp only [← hwv]; exact w.add _ (hwR ▸ hx) _ (hwR ▸ hy)
  have vmul : ∀ {x y : K}, x ∈ P.R → y ∈ P.R → P.seminorm (x * y) = P.seminorm x * P.seminorm y := fun hx hy => by
    simp only [← hwv]; exact w.mul _ (hwR ▸ hx) _ (hwR ▸ hy)
  have vnn : ∀ x, 0 ≤ P.seminorm x := fun x => hwv x ▸ w.nonneg x
  have vone : P.seminorm 1 = 1 := (hwv 1).symm.trans w.one
  have vzero : P.seminorm 0 = 0 := (hwv 0).symm.trans ((w.supp 0 w.R.zero_mem).2 fun h => h.2.1 rfl)
  let q : Ideal A :=
    { carrier := {a | P.seminorm (a : K) < 1}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Subalgebra.coe_add] at ha hb ⊢
        exact lt_of_le_of_lt (vadd (hA a).1 (hA b).1) (max_lt ha hb)
      zero_mem' := by
        simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero, vzero]; exact zero_lt_one
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at ha ⊢
        rw [vmul (hA r).1 (hA a).1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (vnn _) (hA r).2) ha }
  have hqmem : ∀ a : A, a ∈ q ↔ P.seminorm (a : K) < 1 := fun a => Iff.rfl
  have hq : q.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one, hqmem]
      simp [vone]
    · intro a b hab
      rw [hqmem, Subalgebra.coe_mul, vmul (hA a).1 (hA b).1] at hab
      rw [hqmem, hqmem]
      by_contra h
      push_neg at h
      have := mul_le_mul h.1 h.2 zero_le_one (vnn _)
      linarith
  have hunit : ∀ b : A, b ∉ q → IsUnitIn P.R (b : K) ∧ P.seminorm (b : K) = 1 := by
    intro b hb
    rw [hqmem, not_lt] at hb
    have h1 : P.seminorm (b : K) = 1 := le_antisymm (hA b).2 hb
    exact ⟨isUnitIn_of_seminorm_ne_zero P (hA b).1 (by rw [h1]; exact one_ne_zero), h1⟩
  refine ⟨localizationAt A q, ⟨q, hq, rfl⟩, ?_, ?_⟩
  · unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (hA ⟨x, hx⟩).1
    · exact (hunit b hb).1.2.2
  · intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (AdjoinInverseChart.mem_localizationAt_iff hq).1 hf
    obtain ⟨hbU, hb1⟩ := hunit b hb
    have hbinv : P.seminorm (b : K)⁻¹ = 1 := by
      have := vmul hbU.2.2 hbU.1
      rw [inv_mul_cancel₀ hbU.2.1, vone, hb1, mul_one] at this; exact this.symm
    have hv : P.seminorm ((a : K) / b) = P.seminorm (a : K) := by
      rw [div_eq_mul_inv, vmul (hA a).1 hbU.2.2, hbinv, mul_one]
    have hbR : IsUnitIn (localizationAt A q) (b : K) := (AdjoinInverseChart.isUnitIn_localizationAt_iff hq b).2 hb
    refine ⟨by rw [hv]; exact (hA a).2, ?_⟩
    rw [hv, ← hqmem, ← not_iff_not, not_not, ← AdjoinInverseChart.isUnitIn_localizationAt_iff hq a]
    constructor
    · intro ha
      refine ⟨hf, div_ne_zero ha.2.1 hbR.2.1, ?_⟩
      rw [inv_div, div_eq_mul_inv]; exact mul_mem hbR.1 ha.2.2
    · intro hf'
      have ea : (a : K) = (a : K) / b * b := by rw [div_mul_cancel₀ _ hbR.2.1]
      refine ⟨AdjoinInverseChart.le_localizationAt A q a.2, fun h0 => hf'.2.1 (by rw [h0, zero_div]), ?_⟩
      rw [ea, mul_inv]; exact mul_mem hf'.2.2 hbR.2.2

theorem isUnitIn_or_isUnitIn_of_add (P : UntiltPoint Vp k K t) : ∀ x ∈ P.R, ∀ y ∈ P.R, IsUnitIn P.R (x + y) → IsUnitIn P.R x ∨ IsUnitIn P.R y := by
  intro x hx y hy hxy
  by_contra hc
  rw [not_or] at hc
  have h1 : P.η ⟨x, hx⟩ = 0 := (P.ker _).2 hc.1
  have h2 : P.η ⟨y, hy⟩ = 0 := (P.ker _).2 hc.2
  have h3 : P.η ⟨x + y, P.R.add_mem hx hy⟩ = 0 := by
    have e : (⟨x + y, P.R.add_mem hx hy⟩ : P.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, h1, h2, add_zero]
  exact (P.ker _).1 h3 hxy

theorem cast_eq_zero_iff {a b : WittVector p O} (h : a = b) (y : UntiltField Vp b) :
    cast (congrArg (UntiltField Vp) h.symm) y = 0 ↔ y = 0 := by
  subst h; rfl
end
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem pullback_eq_boundaryIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) {A R : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ F.X)
    (hR : R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (hloc : ∀ x ∈ R, ∀ y ∈ R, IsUnitIn R (x + y) → IsUnitIn R x ∨ IsUnitIn R y) :
    pullback F.X F.π R = F.π R := by
  obtain ⟨S, -, -, -, hS⟩ := F.idl A hA hAX
  have hset : {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'} = F.π R := by
    ext f
    constructor
    · rintro ⟨R', hR', hd, hf⟩
      have e := eq_of_dominates_of_mem_space F (hAX hR) hR' hloc hd
      rw [← e]; exact hf
    · intro hf
      exact ⟨R, hAX hR, ⟨le_rfl, subset_rfl⟩, hf⟩
  show spanIn R _ = _
  rw [hset, hS R hR]
  unfold spanIn
  rw [Submodule.span_eq]
end

end CanonicalLift
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
