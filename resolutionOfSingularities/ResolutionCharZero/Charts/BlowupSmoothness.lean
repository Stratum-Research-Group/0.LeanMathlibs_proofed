import Mathlib
import Foliation.Compat.Blowups.BlowupIsoOffCenter
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Charts.BlowupChart
import ResolutionCharZero.Charts.BlowupChartRules
import ResolutionCharZero.Coordinates.ChartGeom
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Resolution.AffineSpaceInputs
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {Z : X.IdealSheafData}
  {E : List X.IdealSheafData}

theorem hasSNCWith_exceptionalIdeal (hZ : HasSNCWith p Z E) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z) :
    HasSNCWith (π ≫ p) (Desingularization.Blowup.exceptionalIdeal π Z) [] := by
  rw [hasSNCWith_iff]
  intro x hx
  rw [Desingularization.Blowup.exceptionalIdeal_eq_comap] at hx
  have hy : π.base x ∈ Z.support := by
    simp only [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := hZ.exists_chart hy
  have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
  obtain ⟨s, hs, hxs⟩ := exists_mem_stdBlowupChart π c S hπ hZU x hxU
  refine ⟨(stdBlowupChart π c S hπ hZU s hs).domain, hxs, m,
    (stdBlowupChart π c S hπ hZU s hs).chart, fun _ => none, {s}, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact BlowupChart.restrictIdeal_exceptionalIdeal
      (stdBlowupChart π c S hπ hZU s hs) Z hs hZU

theorem isSmoothDivisor_exceptionalIdeal (hZ : HasSNCWith p Z E) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z) :
    IsSmoothDivisor (π ≫ p) (Desingularization.Blowup.exceptionalIdeal π Z) := by
  have hsmooth : Smooth ((Desingularization.Blowup.exceptionalIdeal π Z).subschemeι ≫ (π ≫ p)) :=
    smooth_subschemeι_comp_of_hasSNCWith (Desingularization.Blowup.exceptionalIdeal π Z) []
      (hasSNCWith_exceptionalIdeal hZ hπ)
  have hcart : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Desingularization.Blowup.exceptionalIdeal π Z) := by
    rw [Desingularization.Blowup.exceptionalIdeal_eq_comap]
    exact hπ.1
  exact (isSmoothDivisor_iff (π ≫ p) (Desingularization.Blowup.exceptionalIdeal π Z)).mpr ⟨hcart, hsmooth⟩

private theorem smooth_ι_comp_of_etaleChart {Y : Scheme.{u}} {K : Type u}
    [Field K] {q : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (c : EtaleChart q V n) :
    Smooth (V.ι ≫ q) := by
  have := c.isEtale
  have hsm : Smooth c.map := inferInstance
  have hsa : Smooth (affineSpaceStruct K n) := affineSpaceIsSmooth K n
  rw [← c.comp_struct]
  infer_instance

theorem smooth_comp_of_isBlowup [Smooth p] (hZ : HasSNCWith p Z E) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z) :
    Smooth (π ≫ p) := by
  have key : ∀ x : ↥X₁, ∃ V : X₁.Opens, x ∈ V ∧ Smooth (V.ι ≫ (π ≫ p)) := by
    intro x
    by_cases hxs : π.base x ∈ Z.support
    · obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := hZ.exists_chart hxs
      have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
      obtain ⟨s, hs, hxB⟩ := exists_mem_stdBlowupChart π c S hπ hZU x hxU
      exact ⟨(stdBlowupChart π c S hπ hZU s hs).domain, hxB,
        smooth_ι_comp_of_etaleChart (stdBlowupChart π c S hπ hZU s hs).chart⟩
    · refine ⟨π ⁻¹ᵁ Z.support.compl, hxs, ?_⟩
      have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
        Desingularization.Blowup.blowupIsIsoOffCenter X X₁ π Z hπ
      have h1 : (π ⁻¹ᵁ Z.support.compl).ι ≫ (π ≫ p) =
          AlgebraicGeometry.morphismRestrict π Z.support.compl ≫
            (Scheme.Opens.ι Z.support.compl ≫ p) := by
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      rw [h1]
      infer_instance
  choose U hU hsm using key
  have hUtop : iSup U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact smooth_of_iSup_eq_top (π ≫ p) U hUtop hsm

theorem isSmoothDivisor_exceptionalIdeal_nil
    (hZ : HasSNCWith p Z ([] : List X.IdealSheafData)) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z) :
    IsSmoothDivisor (π ≫ p) (Desingularization.Blowup.exceptionalIdeal π Z) :=
  isSmoothDivisor_exceptionalIdeal hZ hπ

theorem smooth_comp_of_isBlowup_nil [Smooth p]
    (hZ : HasSNCWith p Z ([] : List X.IdealSheafData)) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z) :
    Smooth (π ≫ p) :=
  smooth_comp_of_isBlowup hZ hπ

end Hironaka
