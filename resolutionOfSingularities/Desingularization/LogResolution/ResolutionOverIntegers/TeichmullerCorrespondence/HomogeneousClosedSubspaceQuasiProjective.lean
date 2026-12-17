import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ClosedSubspaceImageCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToClosedSubspace
universe u

namespace PassesToClosedSubspace
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {η' : Subalgebra k K} (ρ' : η' →ₐ[k] K') (Q : QuasiProjectiveSections F)

theorem subset_iUnion_spec_normalization_imageChart (hB : ChartAxioms k) (hV : VarietyProperties k) (X' : PointSpace k K') (hX'v : IsNormalVariety X')
    (hX' : X' ⊆ {R' | ∃ R ∈ F.X, R ≤ η' ∧ R' = specializationImage η' ρ' R}) :
    X' ⊆ ⋃ i : ChartIndex η' Q, spec (normalization (imageChart ρ' Q i)) := by
  intro R' hR'
  obtain ⟨A', hA', hR'A', -⟩ := hV.pt hX'v hR'
  obtain ⟨hloc', hnorm', -⟩ := hB.pt ⟨A', hA', hR'A'⟩
  obtain ⟨R, hR, hRη, rfl⟩ := hX' hR'
  obtain ⟨m, hm⟩ := Q.cover R hR
  let m' : ChartIndex η' Q := ⟨m, fun l => hRη (hm l)⟩
  have hRm : R ∈ spec (affineChart Q m) := by rw [(affineChart_isNormalAffineChart_isHomogeneous_spec Q m).2.2]; exact ⟨hR, hm⟩
  obtain ⟨-, hAR, hfr⟩ := (hB.spec_iff).1 hRm
  have hBR : imageChart ρ' Q m' ≤ specializationImage η' ρ' R := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := (mem_specializationImage ρ').1 hx
    exact (mem_specializationImage ρ').2 ⟨y, hAR hy, rfl⟩
  have hle : normalization (imageChart ρ' Q m') ≤ specializationImage η' ρ' R :=
    Algebra.adjoin_le fun x hx => hnorm' x (isIntegral_of_le hBR hx)
  refine Set.mem_iUnion.2 ⟨m', (hB.spec_iff).2 ⟨hloc', hle, fun x hx => ?_⟩⟩
  obtain ⟨y, hy, rfl⟩ := (mem_specializationImage ρ').1 hx
  obtain ⟨a, ha, b, hb, hbU, hyab⟩ := hfr y hy
  let ya : η' := ⟨a, hRη (hAR ha)⟩
  let yb : η' := ⟨b, hRη (hAR hb)⟩
  let ybi : η' := ⟨b⁻¹, hRη hbU.2.2⟩
  have h1 : ρ' yb * ρ' ybi = 1 := by
    rw [← map_mul, ← map_one ρ']; congr 1; apply Subtype.ext; show b * b⁻¹ = 1; exact mul_inv_cancel₀ hbU.2.1
  have hb0 : ρ' yb ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨ρ' ya, le_normalization _ ((mem_specializationImage ρ').2 ⟨ya, ha, rfl⟩), ρ' yb,
    le_normalization _ ((mem_specializationImage ρ').2 ⟨yb, hb, rfl⟩),
    ⟨(mem_specializationImage ρ').2 ⟨yb, hAR hb, rfl⟩, hb0, ?_⟩, ?_⟩
  · rw [inv_eq_of_mul_eq_one_right h1]; exact (mem_specializationImage ρ').2 ⟨ybi, hbU.2.2, rfl⟩
  · rw [eq_div_iff hb0, ← map_mul]; congr 1; apply Subtype.ext
    show (y : K) * b = a
    rw [hyab, div_mul_cancel₀ _ hbU.2.1]

end PassesToClosedSubspace

theorem passesToHomogeneousClosedSubspace_of_normalizationInvariant (k : Type u) [CommRing k] (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hId : IdealSheafProperties k)
    (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) : PassesToHomogeneousClosedSubspace k := by
  intro K _ _ _ j F η' K' _ _ _ ρ' F' hQ hη _ hsurj hker hX' hpc
  obtain ⟨Q⟩ := hQ
  have : Finite (ChartIndex η' Q) := Subtype.finite
  obtain ⟨i₀, hi₀⟩ := Q.cover η' hη
  let i0 : ChartIndex η' Q := ⟨i₀, hi₀⟩
  have : Nonempty (ChartIndex η' Q) := ⟨i0⟩
  have ht0 := sectionRatio_ne_zero ρ' Q hker i0
  have hBt := sectionRatio_div_mem_imageChart ρ' Q hker hB i0
  have hBx := exists_pow_sectionRatio_mul_mem_imageChart ρ' Q hker hB i0
  have hBfr := isFractionField_imageChart ρ' Q hker hB hη hsurj
  have hBfg : ∀ i : ChartIndex η' Q, (imageChart ρ' Q i).FG := fun i =>
    fg_specializationImage ρ' (affineChart_le Q hB hη i) (affineChart_isNormalAffineChart_isHomogeneous_spec Q i.1).1.1
  have hBinv := isHomogeneous_imageChart ρ' Q hB hG hη F'.G hpc
  have htH := isHomogeneous_sectionRatio ρ' Q F'.G hpc i0
  have hW := isNormalVariety_iUnion_spec_normalization (sectionRatio ρ' Q i0) (imageChart ρ' Q) hB hV hNF ht0 hBfg hBfr hBt hBx
  have hGW := isCoveredByHomogeneousCharts_iUnion_spec_normalization (imageChart ρ' Q) hNF hNI F'.G hBfg hBfr hBinv
  have hq := isQuasiProjectiveOn_iUnion_spec_normalization (sectionRatio ρ' Q i0) (imageChart ρ' Q) hB hNF hNI F'.G ht0 htH hBfg hBfr hBinv hBt hBx
  have hsub := PassesToClosedSubspace.subset_iUnion_spec_normalization_imageChart ρ' Q hB hV F'.X F'.var hX'
  have hopen : IsOpenSubspace F'.X (⋃ i : ChartIndex η' Q, spec (normalization (imageChart ρ' Q i))) :=
    ⟨hsub, fun R hR => hV.pt F'.var hR⟩
  have hne : F'.X.Nonempty := ⟨⊤, hV.top F'.var⟩
  exact nonempty_quasiProjectiveSections_of_isQuasiProjectiveOn F' (isQuasiProjectiveOn_of_isOpenSubspace hB hV hId hW hGW hq hopen F'.inv hne) hne

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
