import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BoundaryRegularOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen
namespace CenterIntegerSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def integerSubalgebra (w : LocalSeminorm k K) : Subalgebra k K where
  carrier := {f | f ∈ w.R ∧ w.v f ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [w.mul _ ha _ hb]; nlinarith [w.nonneg a, w.nonneg b]
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, (w.add _ ha _ hb).trans (max_le ha' hb')⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem isUnitIn_point_of_toFun_ne_zero {w : LocalSeminorm k K} {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hn
  exact h ((w.supp x hx).2 hn)

theorem toFun_mul_toFun_inv_eq_one {w : LocalSeminorm k K} {x : K} (hx : IsUnitIn w.R x) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul _ hx.1 _ hx.2.2, mul_inv_cancel₀ hx.2.1, w.one]

theorem toFun_eq_one_of_isUnit_integerSubalgebra {w : LocalSeminorm k K} {f : K} (hf : f ∈ integerSubalgebra w) (hu : IsUnit (⟨f, hf⟩ : (integerSubalgebra w).toSubring)) :
    w.v f = 1 := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 hu
  have e : f * (g : K) = 1 := congrArg Subtype.val hg
  have hm := w.mul _ hf.1 _ g.2.1
  rw [e, w.one] at hm
  nlinarith [hf.2, g.2.2, w.nonneg f, w.nonneg (g : K)]

theorem isUnit_integerSubalgebra_of_toFun_eq_one {w : LocalSeminorm k K} {f : K} (hf : f ∈ integerSubalgebra w) (h1 : w.v f = 1) :
    IsUnit (⟨f, hf⟩ : (integerSubalgebra w).toSubring) := by
  have hu : IsUnitIn w.R f := isUnitIn_point_of_toFun_ne_zero hf.1 (by rw [h1]; norm_num)
  have hi := toFun_mul_toFun_inv_eq_one hu
  rw [h1, one_mul] at hi
  refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hu.2.2, hi.le⟩, Subtype.ext ?_⟩
  show f * f⁻¹ = 1
  exact mul_inv_cancel₀ hu.2.1

instance instIsLocalRingIntegerSubalgebra (w : LocalSeminorm k K) : IsLocalRing (integerSubalgebra w).toSubring := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨f, hf⟩ := a
  by_cases h : w.v f = 1
  · exact Or.inl (isUnit_integerSubalgebra_of_toFun_eq_one hf h)
  · right
    have hf' : 1 - f ∈ integerSubalgebra w := sub_mem (one_mem _) hf
    have hadd := w.add f hf.1 _ hf'.1
    rw [add_sub_cancel, w.one] at hadd
    have hlt : w.v f < 1 := lt_of_le_of_ne hf.2 h
    have h1 : w.v (1 - f) = 1 := by
      rcases le_max_iff.1 hadd with h' | h'
      · linarith
      · linarith [hf'.2]
    exact isUnit_integerSubalgebra_of_toFun_eq_one hf' h1

theorem exists_valuationSubalgebra_dominates_of_isCentredAt (w : LocalSeminorm k K) : ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧
    ∀ R, w.IsCentredAt R → Dominates O R := by
  obtain ⟨B, hB⟩ := (LocalSubring.mk (integerSubalgebra w).toSubring).exists_le_valuationSubring
  obtain ⟨h, hl⟩ := hB
  let O : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun c => h ((integerSubalgebra w).algebraMap_mem c) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, fun R hc => ⟨fun x hx => h ⟨hc.1 hx, (hc.2 x hx).1⟩, ?_⟩⟩
  rintro f ⟨hfR, hn⟩
  have hlt := ((hc.2 f hfR).2).2 hn
  have hfo : f ∈ integerSubalgebra w := ⟨hc.1 hfR, (hc.2 f hfR).1⟩
  refine ⟨h hfo, fun hu => ?_⟩
  have hU : IsUnit (Subring.inclusion h ⟨f, hfo⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hu.2.2⟩, Subtype.ext ?_⟩
    show f * f⁻¹ = 1
    exact mul_inv_cancel₀ hu.2.1
  have h1 := toFun_eq_one_of_isUnit_integerSubalgebra hfo (hl.map_nonunit _ hU)
  linarith

theorem eq_of_isCentredAt_of_isNormalVariety {W : PointSpace k K} {w : LocalSeminorm k K} {R R' : Subalgebra k K} (hW : IsNormalVariety W) (hR : R ∈ W)
    (hR' : R' ∈ W) (c : w.IsCentredAt R) (c' : w.IsCentredAt R') : R = R' := by
  obtain ⟨O, hO, hd⟩ := exists_valuationSubalgebra_dominates_of_isCentredAt w
  exact hW.2 R hR R' hR' O hO (hd R c) (hd R' c')

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R R₀ : Subalgebra k K} (c : w.IsCentredAt R) (d : Dominates R R₀) : w.IsCentredAt R₀ := by
  refine ⟨d.1.trans c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ⟨fun hlt hu => ?_, fun hn => ?_⟩⟩⟩
  · exact ((c.2 f (d.1 hf)).2.1 hlt) ⟨d.1 hu.1, hu.2.1, d.1 hu.2.2⟩
  · exact (c.2 f (d.1 hf)).2.2 (d.2 ⟨hf, hn⟩).2

theorem toFun_eq_one_of_isUnitIn {w : LocalSeminorm k K} {R : Subalgebra k K} (c : w.IsCentredAt R) {f : K} (hu : IsUnitIn R f) : w.v f = 1 :=
  le_antisymm (c.2 f hu.1).1 (not_lt.1 fun h => ((c.2 f hu.1).2.1 h) hu)

theorem isUnitIn_of_isCentredAt_of_toFun_eq_one {w : LocalSeminorm k K} {R : Subalgebra k K} (c : w.IsCentredAt R) {f : K} (hf : f ∈ R) (h : w.v f = 1) :
    IsUnitIn R f := by
  by_contra hn
  have hlt := (c.2 f hf).2.2 hn
  linarith

end CenterIntegerSubalgebra
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen
