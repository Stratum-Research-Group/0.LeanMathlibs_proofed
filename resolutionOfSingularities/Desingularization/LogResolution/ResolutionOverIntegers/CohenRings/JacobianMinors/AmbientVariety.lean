import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.NormalAffineChartBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace AmbientProjectiveLift
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsRegularLocalRing Λ] {N : ℕ} {K : Type u} [Field K]
  [Algebra Λ K] [FaithfulSMul Λ K] {s : Fin (N + 1) → K}

theorem algebraMap_mem_projectiveChart_zero (p : AffinePolynomialRing Λ N) : algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) p ∈ projectiveChart (k := Λ) (homogeneousCoordinates Λ N) 0 :=
  (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact div_mem_projectiveChart _ 0 _) :
    Algebra.adjoin Λ (Set.range (chartZeroCoordinates (Λ := Λ) (N := N))) ≤ projectiveChart (k := Λ) (homogeneousCoordinates Λ N) 0) (algebraMap_mem_adjoin_chartZeroCoordinates p)

theorem localizationAtKernel_mem_spec_projectiveChart_zero (hs : ∀ a, s a ≠ 0) : localizationAtKernel s ∈ spec (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) 0) := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  refine (hB.spec_iff).2 ⟨fun x hx => ?_, (mapsOntoByResidue_projectiveChart hs 0).1, fun x hx => ?_⟩
  · by_cases h : residue s x = 0
    · right
      refine (residue_ne_zero_iff s (Subalgebra.sub_mem _ (Subalgebra.one_mem _) hx)).1 ?_
      rw [residue_sub s (Subalgebra.one_mem _) hx, residue_one, h, sub_zero]; exact one_ne_zero
    · exact Or.inl ((residue_ne_zero_iff s hx).1 h)
  · obtain ⟨a, b, hb, rfl⟩ := hx
    have hbη : algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) b ∈ localizationAtKernel s := ⟨b, 1, by simp, by simp⟩
    have hrb : residue s (algebraMap (AffinePolynomialRing Λ N) (PolynomialFractionField Λ N) b) = evalDehomogenized s b := by
      rw [residue_eq_div s (a := b) (b := 1) (by simp) (by simp)]; simp
    exact ⟨_, algebraMap_mem_projectiveChart_zero a, _, algebraMap_mem_projectiveChart_zero b, (residue_ne_zero_iff s hbη).1 (by rw [hrb]; exact hb), rfl⟩

variable (F : EquivariantBoundaryVariety Λ K 0)

theorem top_mem_space : (⊤ : Subalgebra Λ K) ∈ F.X :=
  (varietyProperties_of_gradingProperties (k := Λ) (chartAxioms_of_isNoetherianRing Λ) (gradingProperties_of_chartAxioms (k := Λ) (chartAxioms_of_isNoetherianRing Λ))).top F.var

theorem isFractionField_projectiveChart_zero (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace F.X (projectiveClosure (k := Λ) s)) :
    IsFractionField (projectiveChart (k := Λ) s 0) := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  have h := hXo.1 (top_mem_space F)
  simp only [projectiveClosure, Set.mem_iUnion] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨-, -, hfr⟩ := (hB.spec_iff).1 hc
  refine isFractionField_projectiveChart_of_isFractionField hs (b := c) (fun x => ?_) 0
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x trivial
  exact ⟨a, ha, b, hb, hbU.2.1, rfl⟩

theorem exists_mem_localizationAtKernel_residue_eq (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace F.X (projectiveClosure (k := Λ) s)) (z : K) :
    ∃ x ∈ localizationAtKernel (Λ := Λ) s, residue s x = z := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := isFractionField_projectiveChart_zero F hs hXo z
  have hI := mapsOntoByResidue_projectiveChart (Λ := Λ) hs 0
  obtain ⟨x, hx, rfl⟩ := hI.2.2 a ha
  obtain ⟨y, hy, rfl⟩ := hI.2.2 b hb
  exact ⟨x / y, (residue_div s (hI.1 hx) (hI.1 hy) hb0).1, (residue_div s (hI.1 hx) (hI.1 hy) hb0).2⟩

theorem residueImage_localizationAtKernel_eq_top (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace F.X (projectiveClosure (k := Λ) s)) :
    residueImage s (localizationAtKernel (Λ := Λ) (N := N) s) = ⊤ := by
  refine eq_top_iff.2 (fun z _ => ?_)
  obtain ⟨x, hx, rfl⟩ := exists_mem_localizationAtKernel_residue_eq F hs hXo z
  exact (mem_residueImage s).2 ⟨x, hx, hx, rfl⟩

theorem localizationAtKernel_mem_projectiveLiftSpace (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace F.X (projectiveClosure (k := Λ) s)) : localizationAtKernel s ∈ projectiveLiftSpace s F.X :=
  ⟨spec_projectiveChart_subset _ 0 (localizationAtKernel_mem_spec_projectiveChart_zero hs), fun _ => by rw [residueImage_localizationAtKernel_eq_top F hs hXo]; exact top_mem_space F⟩

theorem isOpenSubspace_projectiveLiftSpace (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace F.X (projectiveClosure (k := Λ) s)) :
    IsOpenSubspace (projectiveLiftSpace s F.X) (projectiveClosure (k := Λ) (homogeneousCoordinates Λ N)) := by
  refine ⟨fun R hR => hR.1, fun R hR => ?_⟩
  obtain ⟨A, -, hA, hRA, hAY, -⟩ := exists_isNormalAffineChart_isGeneratedOn_liftedBoundaryIdeal (chartAxioms_of_isNoetherianRing Λ) hs hXo F.idl hR
  exact ⟨A, hA, hRA, hAY⟩

theorem isNormalVariety_projectiveLiftSpace (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace F.X (projectiveClosure (k := Λ) s)) : IsNormalVariety (projectiveLiftSpace s F.X) :=
  (varietyProperties_of_gradingProperties (k := Λ) (chartAxioms_of_isNoetherianRing Λ) (gradingProperties_of_chartAxioms (k := Λ) (chartAxioms_of_isNoetherianRing Λ))).openVar (PolynomialFractionField Λ N) (projectiveLiftSpace s F.X) _ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts.isNormalVariety_projectiveClosure
    (isOpenSubspace_projectiveLiftSpace F hs hXo) ⟨_, localizationAtKernel_mem_projectiveLiftSpace F hs hXo⟩

theorem isCoherentIdeal_liftedBoundaryIdeal (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace F.X (projectiveClosure (k := Λ) s)) :
    IsCoherentIdeal (projectiveLiftSpace s F.X) (liftedBoundaryIdeal s F.π) := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hG := gradingProperties_of_chartAxioms (k := Λ) hB
  refine (idealSheafProperties_of_varietyProperties (k := Λ) hB hG (varietyProperties_of_gradingProperties (k := Λ) hB hG)).loc (fun R hR => ?_)
  obtain ⟨A, S, hA, hRA, -, hgen, hf⟩ := exists_isNormalAffineChart_isGeneratedOn_liftedBoundaryIdeal hB hs hXo F.idl hR
  exact ⟨A, S, hA, hRA, hgen, hf⟩

theorem natCast_residueChar_mem_liftedBoundaryIdeal {R : Subalgebra Λ (PolynomialFractionField Λ N)} (hR : R ∈ projectiveLiftSpace s F.X) :
    ((F.p : ℕ) : PolynomialFractionField Λ N) ∈ liftedBoundaryIdeal s F.π R := by
  by_cases h : R ≤ localizationAtKernel s
  · rw [liftedBoundaryIdeal_of_le s h]
    have e : ((F.p : ℕ) : PolynomialFractionField Λ N) = algebraMap Λ (PolynomialFractionField Λ N) (F.p : Λ) := by rw [map_natCast]
    refine ⟨R.natCast_mem _, (localizationAtKernel s).natCast_mem _, ?_⟩
    rw [e, residue_algebraMap, map_natCast]
    exact F.pπ _ (hR.2 h)
  · rw [liftedBoundaryIdeal_of_not_le s h]; exact R.natCast_mem _

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogRegularFrames in
noncomputable def ambientVariety (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace F.X (projectiveClosure (k := Λ) s)) : EquivariantBoundaryVariety Λ (PolynomialFractionField Λ N) 0 :=
  EquivariantBoundaryVariety.mk (projectiveLiftSpace s F.X) trivialGrading (liftedBoundaryIdeal s F.π) (isNormalVariety_projectiveLiftSpace F hs hXo)
    (fun R hR => by
      obtain ⟨A, -, hA, hRA, hAY, -⟩ := exists_isNormalAffineChart_isGeneratedOn_liftedBoundaryIdeal (chartAxioms_of_isNoetherianRing Λ) hs hXo F.idl hR
      exact ⟨A, hA, trivialGrading_isHomogeneous A, hRA, hAY⟩)
    (isCoherentIdeal_liftedBoundaryIdeal F hs hXo)
    (fun A hA _ hsub => by
      obtain ⟨S0, -, hSA, -, hJ⟩ := isCoherentIdeal_liftedBoundaryIdeal F hs hXo A hA hsub
      exact ⟨S0, hSA, fun _ _ => ⟨0, Submodule.mem_top⟩, hJ⟩)
    (fun R hR h1 => by
      have hP := hR.1
      simp only [projectiveClosure, Set.mem_iUnion] at hP
      obtain ⟨c, hc⟩ := hP
      haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts.isRegularLocalRing_of_mem_spec_projChart hc
      exact isLogRegular_of_one_mem _ R h1)
    F.p F.p_prime F.p_nonunit (fun R hR => natCast_residueChar_mem_liftedBoundaryIdeal F hR)
    (fun R hR => by
      obtain ⟨A, S, hA, hRA, hAY, hgen, -⟩ := exists_isNormalAffineChart_isGeneratedOn_liftedBoundaryIdeal (chartAxioms_of_isNoetherianRing Λ) hs hXo F.idl hR
      exact ⟨A, hA, trivialGrading_isHomogeneous A, hRA, hAY, S, hgen.1, fun _ _ => Submodule.mem_top, hgen.2⟩)

end AmbientProjectiveLift
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
