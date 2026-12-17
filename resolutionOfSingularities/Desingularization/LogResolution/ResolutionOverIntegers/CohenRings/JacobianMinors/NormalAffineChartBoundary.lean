import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ProjectiveClosureNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace AmbientProjectiveLift
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.AmbientProjectiveLift

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsRegularLocalRing Λ] {N : ℕ} {K : Type u} [Field K]
  [Algebra Λ K] [FaithfulSMul Λ K] {s : Fin (N + 1) → K}

theorem exists_isNormalAffineChart_not_le_localizationAtKernel (hB : ChartAxioms Λ) (hs : ∀ a, s a ≠ 0) {R : Subalgebra Λ (PolynomialFractionField Λ N)} {c : Fin (N + 1)}
    (hRc : R ∈ spec (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) c)) (hRη : ¬ R ≤ localizationAtKernel s) :
    ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧
      (∀ R' ∈ spec A, R' ∈ projectiveClosure (k := Λ) (homogeneousCoordinates Λ N) ∧ ¬ R' ≤ localizationAtKernel s) ∧ (1 : PolynomialFractionField Λ N) ∈ A := by
  have hImg := mapsOntoByResidue_projectiveChart (Λ := Λ) hs c
  obtain ⟨g, hg, hg0, hgU⟩ := exists_residue_eq_zero_isUnitIn s hB hImg.1 hRc hRη
  have hgne : g ≠ 0 := hgU.2.1
  obtain ⟨hch, hspec⟩ := hB.away_chart (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts.isChart_projChart c) hg hgne
  refine ⟨away _ g, hch, by rw [hspec]; exact ⟨hRc, hgU⟩, fun R' hR' => ?_, Subalgebra.one_mem _⟩
  rw [hspec] at hR'
  obtain ⟨hR'c, hR'U⟩ := hR'
  refine ⟨spec_projectiveChart_subset _ c hR'c, fun hle => ?_⟩
  exact ((residue_ne_zero_iff s (hImg.1 hg)).2 ⟨hImg.1 hg, hgne, hle hR'U.2.2⟩) hg0

theorem exists_isNormalAffineChart_isGeneratedOn_liftedBoundaryIdeal (hB : ChartAxioms Λ) (hs : ∀ a, s a ≠ 0) {X : PointSpace Λ K}
    (hXo : IsOpenSubspace X (projectiveClosure (k := Λ) s)) {π : IdealSheaf Λ K} (hπ : IsCoherentIdeal X π) {R : Subalgebra Λ (PolynomialFractionField Λ N)}
    (hR : R ∈ projectiveLiftSpace s X) :
    ∃ A S, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ projectiveLiftSpace s X ∧ IsGeneratedOn A (liftedBoundaryIdeal s π) S ∧ ∃ f ∈ S, f ≠ 0 := by
  obtain ⟨hRP, hRX⟩ := hR
  simp only [projectiveClosure, Set.mem_iUnion] at hRP
  obtain ⟨c, hRc⟩ := hRP
  have hImg := mapsOntoByResidue_projectiveChart (Λ := Λ) hs c
  by_cases hRη : R ≤ localizationAtKernel s
  swap
  · obtain ⟨A, hch, hRA, hoff, h1⟩ := exists_isNormalAffineChart_not_le_localizationAtKernel hB hs hRc hRη
    refine ⟨A, {1}, hch, hRA, fun R' hR' => ⟨(hoff R' hR').1, fun h => absurd h (hoff R' hR').2⟩,
      ⟨Set.singleton_subset_iff.2 h1, fun R' hR' => ?_⟩, 1, rfl, one_ne_zero⟩
    rw [liftedBoundaryIdeal_of_not_le s (hoff R' hR').2]
    exact (spanIn_eq_of_isUnitIn (Set.singleton_subset_iff.2 R'.one_mem) rfl (isUnitIn_one R')).symm
  have hR'c := residueImage_mem_spec s hB hImg hRc hRη
  obtain ⟨f, hf, hfU, S, -, ⟨g, hgS, hg0⟩, hSsub, hgen⟩ := exists_away_neighborhood_of_isOpenSubspace hB hs hXo hπ (hRX hRη) hR'c
  obtain ⟨ft, hft, rfl⟩ := hImg.2.2 f hf
  have hf0 : residue s ft ≠ 0 := hfU.2.1
  have hft0 : ft ≠ 0 := fun h => hf0 (by rw [h, residue_zero])
  obtain ⟨hch, hspec⟩ := hB.away_chart (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ProjectiveSpaceCharts.isChart_projChart c) hft hft0
  have hIA := mapsOntoByResidue_away hB hImg hft hf0
  have hRA : R ∈ spec (away (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) c) ft) := by
    rw [hspec]
    exact ⟨hRc, (isUnitIn_residueImage_iff s hRη ((hB.spec_iff).1 hRc).1 (((hB.spec_iff).1 hRc).2.1 hft)).2 hfU⟩
  obtain ⟨gt, hgt, hgte⟩ := hIA.2.2 g (hSsub hgS)
  set Sg : Set (PolynomialFractionField Λ N) := {x | x ∈ away (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) c) ft ∧ (residue s x ∈ S ∨ residue s x = 0)} with hSg
  refine ⟨away (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) c) ft,
    Sg, hch, hRA, ?_,
    ⟨fun x hx => hx.1, fun R'' hR'' => ?_⟩, gt, ⟨hgt, Or.inl (hgte ▸ hgS)⟩,
    fun h => hg0 (by rw [← hgte, h, residue_zero])⟩
  · intro R'' hR''
    have hR''c : R'' ∈ spec (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) c) := by rw [hspec] at hR''; exact hR''.1
    exact ⟨spec_projectiveChart_subset _ c hR''c, fun hle => (hgen _ (residueImage_mem_spec s hB hIA hR'' hle)).1⟩
  obtain ⟨-, hAR'', hfr''⟩ := (hB.spec_iff).1 hR''
  by_cases hη'' : R'' ≤ localizationAtKernel s
  swap
  · rw [liftedBoundaryIdeal_of_not_le s hη'']
    obtain ⟨g', hg', hg'0, hg'U⟩ := exists_residue_eq_zero_isUnitIn s hB hIA.1 hR'' hη''
    exact (spanIn_eq_of_isUnitIn (S := Sg) (fun x hx => hAR'' hx.1) (show g' ∈ Sg from ⟨hg', Or.inr hg'0⟩) hg'U).symm
  have hResidueMemSpec := residueImage_mem_spec s hB hIA hR'' hη''
  obtain ⟨-, hπ3⟩ := hgen _ hResidueMemSpec
  rw [liftedBoundaryIdeal_of_le s hη'']
  ext x
  constructor
  · rintro ⟨hx, hxη, hxπ⟩
    rw [hπ3] at hxπ
    have key : ∀ z ∈ spanIn (residueImage s R'') S, ∃ y ∈ spanIn R'' Sg, y ∈ R'' ∧ y ∈ localizationAtKernel s ∧ residue s y = z := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => ∃ y ∈ spanIn R'' Sg, y ∈ R'' ∧ y ∈ localizationAtKernel s ∧ residue s y = z) ?_ ?_ ?_ ?_ hz
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := hIA.2.2 z (hSsub hz)
        exact ⟨y, Submodule.subset_span (show y ∈ Sg from ⟨hy, Or.inl hz⟩), hAR'' hy, hIA.1 hy, rfl⟩
      · exact ⟨0, Submodule.zero_mem _, R''.zero_mem, Subalgebra.zero_mem _, residue_zero s⟩
      · rintro z w - - ⟨y1, h1, h1R, h1η, rfl⟩ ⟨y2, h2, h2R, h2η, rfl⟩
        exact ⟨y1 + y2, Submodule.add_mem _ h1 h2, R''.add_mem h1R h2R, Subalgebra.add_mem _ h1η h2η,
          residue_add s h1η h2η⟩
      · rintro r z - ⟨y, hy, hyR, hyη, rfl⟩
        obtain ⟨t, htR, htη, hte⟩ := (mem_residueImage s).1 r.2
        refine ⟨t * y, ?_, R''.mul_mem htR hyR, Subalgebra.mul_mem _ htη hyη, ?_⟩
        · have : t * y = (⟨t, htR⟩ : R'') • y := by rw [Algebra.smul_def]; rfl
          rw [this]; exact Submodule.smul_mem _ _ hy
        · rw [residue_mul s htη hyη, hte, Algebra.smul_def]; rfl
    obtain ⟨y, hy, hyR, hyη, hye⟩ := key _ hxπ
    have hker : x - y ∈ spanIn R'' Sg := by
      obtain ⟨a, ha, b, hb, hbU, he⟩ := hfr'' (x - y) (R''.sub_mem hx hyR)
      have hb0 := hbU.2.1
      have ha0 : residue s a = 0 := by
        have e : a = (x - y) * b := by rw [he]; field_simp
        rw [e, residue_mul s (Subalgebra.sub_mem _ hxη hyη) (hIA.1 hb), residue_sub s hxη hyη, hye, sub_self, zero_mul]
      have : x - y = (⟨b⁻¹, hbU.2.2⟩ : R'') • a := by
        rw [Algebra.smul_def, he]; show a / b = b⁻¹ * a; rw [div_eq_inv_mul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (show a ∈ Sg from ⟨ha, Or.inr ha0⟩))
    have : x = y + (x - y) := by ring
    rw [this]; exact Submodule.add_mem _ hy hker
  · intro hx
    refine Submodule.span_induction (p := fun x _ => x ∈ R'' ∧ x ∈ localizationAtKernel s ∧ residue s x ∈ π (residueImage s R''))
      ?_ ?_ ?_ ?_ hx
    · rintro y ⟨hyA, hy⟩
      refine ⟨hAR'' hyA, hIA.1 hyA, ?_⟩
      rw [hπ3]
      rcases hy with hy | hy
      · exact Submodule.subset_span hy
      · rw [hy]; exact Submodule.zero_mem _
    · refine ⟨R''.zero_mem, Subalgebra.zero_mem _, ?_⟩
      rw [residue_zero, hπ3]; exact Submodule.zero_mem _
    · rintro y z - - ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
      refine ⟨R''.add_mem h1 h4, Subalgebra.add_mem _ h2 h5, ?_⟩
      rw [residue_add s h2 h5]; rw [hπ3] at h3 h6 ⊢; exact Submodule.add_mem _ h3 h6
    · rintro r y - ⟨h1, h2, h3⟩
      have hrη : (r : PolynomialFractionField Λ N) ∈ localizationAtKernel s := hη'' r.2
      rw [Algebra.smul_def]
      refine ⟨R''.mul_mem r.2 h1, Subalgebra.mul_mem _ hrη h2, ?_⟩
      rw [show (algebraMap R'' (PolynomialFractionField Λ N) r) = (r : PolynomialFractionField Λ N) from rfl, residue_mul s hrη h2]
      rw [hπ3] at h3 ⊢
      have : residue s (r : PolynomialFractionField Λ N) * residue s y = (⟨residue s (r : PolynomialFractionField Λ N), (mem_residueImage s).2 ⟨(r : PolynomialFractionField Λ N), r.2, hrη, rfl⟩⟩ : residueImage s R'') • residue s y := by
        rw [Algebra.smul_def]; rfl
      rw [this]; exact Submodule.smul_mem _ _ h3

end AmbientProjectiveLift
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
