import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NormalAffineChartDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace UnitBallSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

noncomputable abbrev localSeminorm (P : UntiltPoint Vp Λ K t) : LocalSeminorm Λ K := UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) P

theorem seminorm_nonneg (P : UntiltPoint Vp Λ K t) (x : K) : 0 ≤ P.seminorm x := (localSeminorm P).nonneg x

theorem seminorm_one (P : UntiltPoint Vp Λ K t) : P.seminorm 1 = 1 := (localSeminorm P).one

theorem seminorm_mul (P : UntiltPoint Vp Λ K t) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y :=
  (localSeminorm P).mul x hx y hy

theorem seminorm_add_le_max (P : UntiltPoint Vp Λ K t) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) :=
  (localSeminorm P).add x hx y hy

theorem seminorm_algebraMap_le_one (P : UntiltPoint Vp Λ K t) (c : Λ) : P.seminorm (algebraMap Λ K c) ≤ 1 := (localSeminorm P).triv c

theorem seminorm_eq_zero_iff_not_isUnitIn (P : UntiltPoint Vp Λ K t) {x : K} (hx : x ∈ P.R) : P.seminorm x = 0 ↔ ¬ IsUnitIn P.R x :=
  (localSeminorm P).supp x hx

theorem isUnitIn_of_seminorm_eq_one (P : UntiltPoint Vp Λ K t) {x : K} (hx : x ∈ P.R) (h : P.seminorm x = 1) :
    IsUnitIn P.R x ∧ P.seminorm x⁻¹ = 1 := by
  have hU : IsUnitIn P.R x := by
    by_contra hn
    rw [(seminorm_eq_zero_iff_not_isUnitIn P hx).2 hn] at h
    exact zero_ne_one h
  refine ⟨hU, ?_⟩
  have e := seminorm_mul P hx hU.2.2
  rw [mul_inv_cancel₀ hU.2.1, seminorm_one, h, one_mul] at e
  exact e.symm

theorem isCenter_of_dominates {P : UntiltPoint Vp Λ K t} {R R₀ : Subalgebra Λ K} (hc : IsCenter P R)
    (hd : Dominates R R₀) : IsCenter P R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_, ?_⟩⟩
  · intro hlt hU
    exact ((hc.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro hnU
    exact (hc.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnU⟩).2

def unitBallSubalgebra (P : UntiltPoint Vp Λ K t) : Subalgebra Λ K where
  carrier := {x | x ∈ P.R ∧ P.seminorm x ≤ 1}
  mul_mem' := fun {a b} ha hb => ⟨P.R.mul_mem ha.1 hb.1, by
    rw [seminorm_mul P ha.1 hb.1]; exact mul_le_one₀ ha.2 (seminorm_nonneg P _) hb.2⟩
  add_mem' := fun {a b} ha hb => ⟨P.R.add_mem ha.1 hb.1, (seminorm_add_le_max P ha.1 hb.1).trans (max_le ha.2 hb.2)⟩
  algebraMap_mem' := fun c => ⟨P.R.algebraMap_mem c, seminorm_algebraMap_le_one P c⟩

theorem isUnit_of_seminorm_eq_one (P : UntiltPoint Vp Λ K t) (x : (unitBallSubalgebra P).toSubring) (h : P.seminorm (x : K) = 1) : IsUnit x := by
  obtain ⟨hU, h1⟩ := isUnitIn_of_seminorm_eq_one P x.2.1 h
  exact isUnit_of_inv_mem x hU.2.1 ⟨hU.2.2, h1.le⟩

theorem isLocalRing_unitBallSubalgebra (P : UntiltPoint Vp Λ K t) : IsLocalRing (unitBallSubalgebra P).toSubring := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  have ha : (a : K) ∈ unitBallSubalgebra P := a.2
  rcases ha.2.lt_or_eq with hlt | heq
  · right
    refine isUnit_of_seminorm_eq_one P _ ?_
    have hs : ((1 - a : (unitBallSubalgebra P).toSubring) : K) = 1 - (a : K) := by simp
    rw [hs]
    have hmem : (1 - (a : K)) ∈ unitBallSubalgebra P := (unitBallSubalgebra P).sub_mem (unitBallSubalgebra P).one_mem ha
    refine le_antisymm hmem.2 ?_
    have e : (1 : K) = (1 - (a : K)) + a := by ring
    have := seminorm_add_le_max P hmem.1 ha.1
    rw [← e, seminorm_one] at this
    rcases le_max_iff.1 this with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  · left
    exact isUnit_of_seminorm_eq_one P a heq

theorem exists_valuationSubalgebra_dominates_unitBallSubalgebra (P : UntiltPoint Vp Λ K t) :
    ∃ B : Subalgebra Λ K, (∀ x : K, x ∈ B ∨ x⁻¹ ∈ B) ∧ Dominates B (unitBallSubalgebra P) := by
  have := isLocalRing_unitBallSubalgebra P
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.mk (unitBallSubalgebra P).toSubring).exists_le_valuationSubring
  let B' : Subalgebra Λ K :=
    { B.toSubring with algebraMap_mem' := fun c => hle ((unitBallSubalgebra P).algebraMap_mem c) }
  refine ⟨B', fun x => B.mem_or_inv_mem x, fun x hx => hle hx,
    fun f ⟨hf, hnU⟩ => ⟨hle hf, fun hU => hnU ?_⟩⟩
  have h1 : IsUnit (Subring.inclusion hle ⟨f, hf⟩) :=
    isUnit_of_inv_mem (S := B.toSubring) _ hU.2.1 hU.2.2
  have h2 := isUnit_of_map_unit (Subring.inclusion hle) _ h1
  obtain ⟨hne, hinv⟩ := inv_mem_of_isUnit _ h2
  exact ⟨hf, hne, hinv⟩

theorem dominates_unitBallSubalgebra_of_isCenter {P : UntiltPoint Vp Λ K t} {R : Subalgebra Λ K} (hc : IsCenter P R) : Dominates (unitBallSubalgebra P) R := by
  refine ⟨fun f hf => ⟨hc.1 hf, (hc.2 f hf).1⟩,
    fun f ⟨hf, hnU⟩ => ⟨⟨hc.1 hf, (hc.2 f hf).1⟩, fun hU => ?_⟩⟩
  have hlt : P.seminorm f < 1 := (hc.2 f hf).2.2 hnU
  have hfP : f ∈ P.R := hc.1 hf
  have e := seminorm_mul P hfP hU.2.2.1
  rw [mul_inv_cancel₀ hU.2.1, seminorm_one] at e
  have h3 : P.seminorm f * P.seminorm f⁻¹ ≤ P.seminorm f * 1 :=
    mul_le_mul_of_nonneg_left hU.2.2.2 (seminorm_nonneg P f)
  linarith

theorem eq_of_isCenter_of_mem {X : PointSpace Λ K} (hX : IsNormalVariety X) {P : UntiltPoint Vp Λ K t} {R₁ R₂ : Subalgebra Λ K}
    (h1 : R₁ ∈ X) (h2 : R₂ ∈ X) (c1 : IsCenter P R₁) (c2 : IsCenter P R₂) : R₁ = R₂ := by
  obtain ⟨B, hB, hd⟩ := exists_valuationSubalgebra_dominates_unitBallSubalgebra P
  exact hX.2 R₁ h1 R₂ h2 B hB (dominates_trans hd (dominates_unitBallSubalgebra_of_isCenter c1)) (dominates_trans hd (dominates_unitBallSubalgebra_of_isCenter c2))

end UnitBallSubalgebra
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
