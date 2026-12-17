import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K KY : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
  [Field KY] [Algebra k KY] [FaithfulSMul k KY] {F : EquivariantBoundaryVariety k K 0} {FY : EquivariantBoundaryVariety k KY 0}

theorem exists_lift_of_mem_tube (e : ClosedEmbedding F FY) {w : LocalSeminorm k K} (hw : w ∈ F.tube F.X) :
    ∃ RY ∈ FY.X, RY ≤ e.η ∧ imageSubalgebra e RY = w.R ∧ ∃ RY0 ∈ FY.X, RY0 ≤ RY ∧ w.IsCentredAt (imageSubalgebra e RY0) := by
  obtain ⟨hwX, -, R0, hR0, c0⟩ := hw
  obtain ⟨RY0, hRY0, hle0, rfl⟩ := (e.pts R0).1 hR0
  obtain ⟨A, -, hA0, hAY⟩ := exists_isNormalAffineChart_of_mem FY.var hRY0
  have hAle : A ≤ RY0 := NormalAffineChart.le_of_mem_spec hA0
  have hwl : IsLocalSubalgebra w.R := isLocalSubalgebra_of_mem F.var hwX
  have hSl := isLocalSubalgebra_liftSubalgebra e hwl
  have hAS : A ≤ liftSubalgebra e w.R := fun a ha =>
    (mem_liftSubalgebra e).2 ⟨⟨a, hle0 (hAle ha)⟩, c0.1 (residueMap_mem_imageSubalgebra e _ (hAle ha)), rfl⟩
  obtain ⟨RY, ⟨hRYA, hdom⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hSl hAS
  have hRYX : RY ∈ FY.X := hAY hRYA
  have hle : RY ≤ e.η := hdom.1.trans (liftSubalgebra_le_genericLocalRing e _)
  have hRYl : IsLocalSubalgebra RY := (NormalAffineChart.mem_spec_iff.1 hRYA).1
  have key : ∀ x : e.η, (x : KY) ∈ RY → IsUnitIn w.R (e.ρ x) → IsUnitIn RY (x : KY) := by
    intro x hx hu
    by_contra hn
    exact (hdom.2 ⟨hx, hn⟩).2 (isUnitIn_liftSubalgebra e hu)
  have himg : imageSubalgebra e RY = w.R := by
    have hmem : imageSubalgebra e RY ∈ F.X := (e.pts _).2 ⟨RY, hRYX, hle, rfl⟩
    obtain ⟨O, hO, hd⟩ := AwayLocalization.exists_isValuationSubalgebra_dominates hwl
    have hd1 : Dominates w.R (imageSubalgebra e RY) := by
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hy
        exact residueMap_mem_of_mem_liftSubalgebra e (hdom.1 hx)
      · obtain ⟨hy, hnu⟩ := hy
        obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hy
        exact ⟨residueMap_mem_of_mem_liftSubalgebra e (hdom.1 hx), fun hu => hnu ((isUnitIn_imageSubalgebra_iff e hle hRYl x hx).2 (key x hx hu))⟩
    exact F.var.2 _ hmem _ hwX O hO (NormalAffineChart.dominates_trans hd hd1) hd
  refine ⟨RY, hRYX, hle, himg, RY0, hRY0, fun x hx => ?_, c0⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (NormalAffineChart.mem_spec_iff.1 hA0).2.2 x hx
  have hbY : IsUnitIn RY b := by
    have h1 := (isUnitIn_imageSubalgebra_iff e hle0 (isLocalSubalgebra_of_mem FY.var hRY0) ⟨b, hle0 (hAle hb)⟩ (hAle hb)).2 hbu
    have h2 := c0.2 _ (residueMap_mem_imageSubalgebra e ⟨b, hle0 (hAle hb)⟩ (hAle hb))
    have hv : w.v (e.ρ ⟨b, hle0 (hAle hb)⟩) = 1 :=
      le_antisymm h2.1 (not_lt.1 fun h => (h2.2.1 h) h1)
    exact key _ (NormalAffineChart.le_of_mem_spec hRYA hb) (isUnitIn_point_of_toFun_ne_zero (c0.1 h1.1) (by rw [hv]; exact one_ne_zero))
  rw [div_eq_mul_inv]
  exact mul_mem (NormalAffineChart.le_of_mem_spec hRYA ha) hbY.2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
