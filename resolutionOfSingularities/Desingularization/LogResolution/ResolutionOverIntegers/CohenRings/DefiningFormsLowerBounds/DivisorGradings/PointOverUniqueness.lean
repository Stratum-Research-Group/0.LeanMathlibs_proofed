import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImageIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (imageIdeal)
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ne mt : ℕ} {s : Fin ne → Λ} {t : Fin mt → Λ} {φ : Λ →+* Λ}
variable {K KY : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
  {F : EquivariantBoundaryVariety Λ K 0} {FY : EquivariantBoundaryVariety Λ KY 0}

theorem point_ext {L : Type u} [Field L] [Algebra Λ L] {w w' : LocalSeminorm Λ L} (hR : w.R = w'.R) (hv : w.v = w'.v) : w = w' := by
  cases w; cases w'; cases hR; cases hv; rfl

theorem image_genericPoint_eq_top (e : ClosedEmbedding F FY) : imageSubalgebra e e.η = ⊤ := by
  rw [eq_top_iff]; intro y _
  obtain ⟨x, rfl⟩ := e.surj y
  exact residueMap_mem_imageSubalgebra e x x.2

theorem image_injOn (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (e : ClosedEmbedding F FY)
    {RY1 RY2 : Subalgebra Λ KY} (hRY1 : RY1 ∈ FY.X) (hRY2 : RY2 ∈ FY.X)
    (h1 : RY1 ≤ e.η) (h2 : RY2 ≤ e.η) (h : imageSubalgebra e RY1 = imageSubalgebra e RY2) : RY1 = RY2 := by
  have hR : imageSubalgebra e RY1 ∈ F.X := (e.pts _).2 ⟨RY1, hRY1, h1, rfl⟩
  obtain ⟨⟨u, -, hu, cu⟩, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN).surj ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN).self F).1 hR
  have himg : imageSubalgebra e e.η = u.R := by rw [hu, image_genericPoint_eq_top]
  have hl := isLocalSubalgebra_of_mem FY.var e.mem
  have c1 := (liftSeminorm_isCentredAt_iff e le_rfl hl himg h1 (isLocalSubalgebra_of_mem FY.var hRY1)).2 cu
  have c2 := (liftSeminorm_isCentredAt_iff e le_rfl hl himg h2 (isLocalSubalgebra_of_mem FY.var hRY2)).2 (h ▸ cu)
  exact eq_of_isCentredAt FY.var hRY1 hRY2 c1 c2

open Classical in
theorem eq_liftPoint (e : ClosedEmbedding F FY) {wY : LocalSeminorm Λ KY} {w : LocalSeminorm Λ K} (hov : e.PointOver wY w) (hX : wY.R ∈ FY.X) :
    wY = liftSeminorm e hov.1 (isLocalSubalgebra_of_mem FY.var hX) w hov.2.1.symm := by
  refine point_ext rfl (funext fun x => ?_)
  show wY.v x = if h : x ∈ wY.R then w.v (e.ρ ⟨x, hov.1 h⟩) else 0
  split_ifs with hx
  · exact hov.2.2 ⟨x, hov.1 hx⟩ hx
  · exact wY.junk x hx

theorem pointOver_unique (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (e : ClosedEmbedding F FY)
    {w : LocalSeminorm Λ K} {wY1 wY2 : LocalSeminorm Λ KY} (h1 : wY1.R ∈ FY.X) (h2 : wY2.R ∈ FY.X)
    (o1 : e.PointOver wY1 w) (o2 : e.PointOver wY2 w) : wY1 = wY2 := by
  have hR : wY1.R = wY2.R := image_injOn hB hFN e h1 h2 o1.1 o2.1 (o1.2.1.symm.trans o2.2.1)
  refine point_ext hR (funext fun x => ?_)
  by_cases hx : x ∈ wY1.R
  · have hx2 : x ∈ wY2.R := hR ▸ hx
    rw [o1.2.2 ⟨x, o1.1 hx⟩ hx, o2.2.2 ⟨x, o2.1 hx2⟩ hx2]
  · have hx2 : x ∉ wY2.R := hR ▸ hx
    rw [wY1.junk x hx, wY2.junk x hx2]

theorem center_iff_center_image (e : ClosedEmbedding F FY) {wY : LocalSeminorm Λ KY} {w : LocalSeminorm Λ K} (hov : e.PointOver wY w) (hX : wY.R ∈ FY.X)
    {RY' : Subalgebra Λ KY} (h' : RY' ≤ wY.R) (hl' : IsLocalSubalgebra RY') : wY.IsCentredAt RY' ↔ w.IsCentredAt (imageSubalgebra e RY') := by
  have := liftSeminorm_isCentredAt_iff e hov.1 (isLocalSubalgebra_of_mem FY.var hX) hov.2.1.symm h' hl'
  rwa [← eq_liftPoint e hov hX] at this

theorem idealNorm_image_eq (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (e : ClosedEmbedding F FY)
    {J : IdealSheaf Λ KY} (hJ : IsCoherentIdeal FY.X J) {wY : LocalSeminorm Λ KY} {w : LocalSeminorm Λ K}
    (hov : e.PointOver wY w) (hX : wY.R ∈ FY.X) (hc : ∃ RY0 ∈ FY.X, wY.IsCentredAt RY0) :
    idealNorm FY.X J wY = idealNorm F.X (imageIdeal e J) w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨RY', hRY'X, c, f, hf, rfl⟩
    have h' : RY' ≤ wY.R := c.1
    have hfR := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal FY.var hJ hRY'X hf
    refine ⟨imageSubalgebra e RY', (e.pts _).2 ⟨RY', hRY'X, h'.trans hov.1, rfl⟩,
      (center_iff_center_image e hov hX h' (isLocalSubalgebra_of_mem FY.var hRY'X)).1 c, e.ρ ⟨f, hov.1 (h' hfR)⟩,
      ⟨RY', hRY'X, h'.trans hov.1, rfl, ⟨f, hov.1 (h' hfR)⟩, hf, rfl⟩, ?_⟩
    exact hov.2.2 ⟨f, hov.1 (h' hfR)⟩ (h' hfR)
  · rintro ⟨R, hRX, c, g, ⟨RY, hRYX, hle, himg, x, hx, rfl⟩, rfl⟩
    obtain ⟨RY0, hRY0, c0⟩ := hc
    have h0 : RY0 ≤ wY.R := c0.1
    have c0' := (center_iff_center_image e hov hX h0 (isLocalSubalgebra_of_mem FY.var hRY0)).1 c0
    have hR0 : imageSubalgebra e RY0 ∈ F.X := (e.pts _).2 ⟨RY0, hRY0, h0.trans hov.1, rfl⟩
    have hRR := eq_of_isCentredAt F.var hRX hR0 c c0'
    have hRY : RY = RY0 := image_injOn hB hFN e hRYX hRY0 hle (h0.trans hov.1) (himg.trans hRR)
    subst hRY
    have hxR := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal FY.var hJ hRYX hx
    exact ⟨RY, hRYX, c0, x, hx, (hov.2.2 x (h0 hxR)).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
