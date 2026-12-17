import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TubeLift
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K KY : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
  [Field KY] [Algebra k KY] [FaithfulSMul k KY] {F : EquivariantBoundaryVariety k K 0} {FY : EquivariantBoundaryVariety k KY 0}

theorem residueMap_mem_point_of_imageSubalgebra_eq (e : ClosedEmbedding F FY) {RY : Subalgebra k KY} {w : LocalSeminorm k K} (himg : imageSubalgebra e RY = w.R)
    (x : e.η) (hx : (x : KY) ∈ RY) : e.ρ x ∈ w.R := himg ▸ residueMap_mem_imageSubalgebra e x hx

open Classical in
noncomputable def liftSeminorm (e : ClosedEmbedding F FY) {RY : Subalgebra k KY} (hle : RY ≤ e.η) (hl : IsLocalSubalgebra RY)
    (w : LocalSeminorm k K) (himg : imageSubalgebra e RY = w.R) : LocalSeminorm k KY where
  R := RY
  v x := if h : x ∈ RY then w.v (e.ρ ⟨x, hle h⟩) else 0
  junk x hx := dif_neg hx
  nonneg x := by split_ifs <;> simp [w.nonneg]
  one := by
    rw [dif_pos (one_mem _)]
    rw [show (⟨1, hle (one_mem _)⟩ : e.η) = 1 from rfl, map_one, w.one]
  mul x hx y hy := by
    rw [dif_pos (mul_mem hx hy), dif_pos hx, dif_pos hy,
      show (⟨x * y, hle (mul_mem hx hy)⟩ : e.η) = ⟨x, hle hx⟩ * ⟨y, hle hy⟩ from rfl, map_mul]
    exact w.mul _ (residueMap_mem_point_of_imageSubalgebra_eq e himg _ hx) _ (residueMap_mem_point_of_imageSubalgebra_eq e himg _ hy)
  add x hx y hy := by
    rw [dif_pos (add_mem hx hy), dif_pos hx, dif_pos hy,
      show (⟨x + y, hle (add_mem hx hy)⟩ : e.η) = ⟨x, hle hx⟩ + ⟨y, hle hy⟩ from rfl, map_add]
    exact w.add _ (residueMap_mem_point_of_imageSubalgebra_eq e himg _ hx) _ (residueMap_mem_point_of_imageSubalgebra_eq e himg _ hy)
  triv c := by
    rw [dif_pos (RY.algebraMap_mem c),
      show (⟨algebraMap k KY c, hle (RY.algebraMap_mem c)⟩ : e.η) = algebraMap k e.η c from rfl,
      AlgHom.commutes]
    exact w.triv c
  supp x hx := by
    have h := isUnitIn_imageSubalgebra_iff e hle hl ⟨x, hle hx⟩ hx
    rw [himg] at h
    rw [dif_pos hx, w.supp _ (residueMap_mem_point_of_imageSubalgebra_eq e himg _ hx)]
    exact not_congr h

variable (e : ClosedEmbedding F FY) {RY : Subalgebra k KY} (hle : RY ≤ e.η) (hl : IsLocalSubalgebra RY)
    {w : LocalSeminorm k K} (himg : imageSubalgebra e RY = w.R)

theorem liftSeminorm_point : (liftSeminorm e hle hl w himg).R = RY := rfl

theorem liftSeminorm_toFun (x : e.η) (hx : (x : KY) ∈ RY) : (liftSeminorm e hle hl w himg).v (x : KY) = w.v (e.ρ x) := by
  simp only [liftSeminorm, dif_pos hx]

include himg in
theorem liftSeminorm_isCentredAt_iff {RY' : Subalgebra k KY} (h' : RY' ≤ RY) (hl' : IsLocalSubalgebra RY') :
    (liftSeminorm e hle hl w himg).IsCentredAt RY' ↔ w.IsCentredAt (imageSubalgebra e RY') := by
  constructor
  · intro c
    refine ⟨fun y hy => ?_, fun g hg => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hy
      exact residueMap_mem_point_of_imageSubalgebra_eq e himg x (h' hx)
    · obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hg
      have := c.2 x hx
      rw [liftSeminorm_toFun e hle hl himg x (h' hx)] at this
      rw [isUnitIn_imageSubalgebra_iff e (h'.trans hle) hl' x hx]
      exact this
  · intro c
    refine ⟨h', fun f hf => ?_⟩
    have := c.2 _ (residueMap_mem_imageSubalgebra e ⟨f, hle (h' hf)⟩ hf)
    rw [isUnitIn_imageSubalgebra_iff e (h'.trans hle) hl' _ hf] at this
    rw [liftSeminorm_toFun e hle hl himg ⟨f, hle (h' hf)⟩ (h' hf)]
    exact this

theorem idealNorm_liftSeminorm {RY0 : Subalgebra k KY} (hRY0 : RY0 ∈ FY.X) (h0 : RY0 ≤ RY) (c0 : w.IsCentredAt (imageSubalgebra e RY0)) :
    idealNorm FY.X FY.π (liftSeminorm e hle hl w himg) = idealNorm F.X F.π w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨RY', hRY'X, c, f, hf, rfl⟩
    have hl' := isLocalSubalgebra_of_mem FY.var hRY'X
    have h' : RY' ≤ RY := c.1
    have hfR := subset_of_isCoherentIdeal FY.var FY.idl hRY'X hf
    refine ⟨imageSubalgebra e RY', (e.pts _).2 ⟨RY', hRY'X, h'.trans hle, rfl⟩, (liftSeminorm_isCentredAt_iff e hle hl himg h' hl').1 c,
      e.ρ ⟨f, hle (h' hfR)⟩, ?_, liftSeminorm_toFun e hle hl himg ⟨f, hle (h' hfR)⟩ (h' hfR)⟩
    show e.ρ ⟨f, hle (h' hfR)⟩ ∈ F.π ((RY'.comap e.η.val).map e.ρ)
    rw [e.π_eq RY' hRY'X (h'.trans hle)]
    exact ⟨_, hf, rfl⟩
  · rintro ⟨R, hRX, c, g, hg, rfl⟩
    have hR0 : imageSubalgebra e RY0 ∈ F.X := (e.pts _).2 ⟨RY0, hRY0, h0.trans hle, rfl⟩
    obtain rfl := eq_of_isCentredAt F.var hRX hR0 c c0
    have hg' : g ∈ F.π ((RY0.comap e.η.val).map e.ρ) := hg
    rw [e.π_eq RY0 hRY0 (h0.trans hle)] at hg'
    obtain ⟨x, hx, rfl⟩ := hg'
    have hxR := subset_of_isCoherentIdeal FY.var FY.idl hRY0 hx
    exact ⟨RY0, hRY0, (liftSeminorm_isCentredAt_iff e hle hl himg h0 (isLocalSubalgebra_of_mem FY.var hRY0)).2 c0, x, hx,
      (liftSeminorm_toFun e hle hl himg x (h0 hxR)).symm⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
