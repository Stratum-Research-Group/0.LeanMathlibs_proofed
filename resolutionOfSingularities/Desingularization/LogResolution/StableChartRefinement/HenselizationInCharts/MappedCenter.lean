import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TransportedTaylorMap
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace TransportedTaylorExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.ExpansionCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

def axisRingComap (A : PowerSeriesFlow L) : Subalgebra k L := A.Sg.comap L.val

def mappedFlowSubalgebra (A : PowerSeriesFlow L) : Subalgebra k Ω := (axisRingComap A).map Q

theorem inv_mem_axisRing (A : PowerSeriesFlow L) {x : Ω} (hx : x ∈ A.Sg) (h1 : ‖x‖ = 1) : x⁻¹ ∈ A.Sg := by
  obtain ⟨κg, B, _, hS⟩ := A.Sg_aff
  have hx' : x ∈ centerLocalization (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hx'
  have hg1 : normValuation Ω g = 1 := by
    have hx1 : ‖g / h‖ = 1 := h1
    rw [norm_div, normValuation_eq_one_iff.1 hh1, div_one] at hx1; exact normValuation_eq_one_iff.2 hx1
  have : (g / h)⁻¹ ∈ centerLocalization (normValuation Ω) B := ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩
  rw [← hS] at this; exact this

theorem norm_apply_eq_one_of_mem_axisRing (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {h : L} (hS : (h : Ω) ∈ A.Sg)
    (h1 : ‖(h : Ω)‖ = 1) : ‖Q h‖ = 1 := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have hi : ((h⁻¹ : L) : Ω) ∈ A.Sg := by simpa using inv_mem_axisRing A hS h1
  have a1 := hQ h hS
  have a2 := hQ h⁻¹ hi
  rw [map_inv₀, norm_inv] at a2
  have hpos : 0 < ‖Q h‖ := norm_pos_iff.2 (by simpa using hh0)
  have : 1 ≤ ‖Q h‖ := by rwa [inv_le_one₀ hpos] at a2
  linarith

theorem centerSubalgebra_map_eq_mappedCenter (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) (BL : Subalgebra k L)
    (hB : (A.Sg : Set Ω) = centerLocalization (normValuation Ω) (BL.map L.val)) : centerSubalgebra (normValuation Ω) (BL.map Q) = centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) := by
  have hBS : BL ≤ axisRingComap A := fun x hx => by
    show (x : Ω) ∈ A.Sg
    have : (x : Ω) ∈ centerLocalization (normValuation Ω) (BL.map L.val) := ExpansionCoefficients.le_centerSubalgebra _ ⟨x, hx, rfl⟩
    rw [← hB] at this; exact this
  refine (centerSubalgebra_eq_of_le (Subalgebra.map_mono hBS) ?_).symm
  rintro _ ⟨s, hs, rfl⟩
  have hs' : (s : Ω) ∈ centerLocalization (normValuation Ω) (BL.map L.val) := by rw [← hB]; exact hs
  obtain ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, h1, hsd⟩ := hs'
  have hsgh : s = g / h := Subtype.ext (by simpa using hsd)
  have hQh : ‖Q h‖ = 1 := norm_apply_eq_one_of_mem_axisRing Q A hQ (hBS hh) (normValuation_eq_one_iff.1 h1)
  exact ⟨Q g, ⟨g, hg, rfl⟩, Q h, ⟨h, hh, rfl⟩, normValuation_eq_one_iff.2 hQh, by rw [hsgh, map_div₀]; rfl⟩

theorem map_comap_val {B : Subalgebra k Ω} (hB : ∀ x ∈ B, x ∈ L) : (B.comap L.val).map L.val = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hB x hx⟩, hx, rfl⟩

def mappedGround (κ : Subfield Ω) : Subfield Ω := (κ.comap (L.val : L →+* Ω)).map (Q : L →+* Ω)

theorem frobenius_finite_mappedGround {κ : Subfield Ω} (hκ : ∀ c ∈ κ, c ∈ L)
    (h : ∃ _ : ExpChar κ (ringExpChar Ω), (frobenius κ (ringExpChar Ω)).Finite) :
    ∃ _ : ExpChar (mappedGround Q κ) (ringExpChar Ω), (frobenius (mappedGround Q κ) (ringExpChar Ω)).Finite := by
  obtain ⟨_, hf⟩ := h
  let i : κ →+* L := (κ.subtype).codRestrict L.toSubring fun c => hκ c c.2
  let φ : κ →+* mappedGround Q κ := ((Q : L →+* Ω).comp i).codRestrict _ fun c => ⟨i c, c.2, rfl⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨_, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  have hE : ExpChar (mappedGround Q κ) (ringExpChar Ω) := expChar_of_injective_ringHom φ.injective _
  refine ⟨hE, RingHom.Finite.of_comp_finite (f := φ) ?_⟩
  have e : (frobenius (mappedGround Q κ) (ringExpChar Ω)).comp φ = φ.comp (frobenius κ (ringExpChar Ω)) := by
    ext1 x; simp [frobenius_def]
  rw [e]
  exact (RingHom.Finite.of_surjective φ hφ).comp hf

theorem isAffineModel_map (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {κ : Subfield Ω} {B : Subalgebra k Ω}
    (hB : IsAffineModel κ (normValuation Ω) L B) (hS : (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B) :
    IsAffineModel (mappedGround Q κ) (normValuation Ω) Q.fieldRange ((B.comap L.val).map Q) := by
  classical
  have hBL : ∀ x ∈ B, x ∈ L := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  have hBSg : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have : x ∈ centerLocalization (normValuation Ω) B := ExpansionCoefficients.le_centerSubalgebra B hx
    rw [← hS] at this; exact this
  obtain ⟨S, hSe⟩ := hB.exists_finset_eq_adjoin_union
  have hSubsetB : ∀ x ∈ S, x ∈ B := fun x hx => hSe ▸ Algebra.subset_adjoin (Or.inr hx)
  refine ⟨⟨?_, frobenius_finite_mappedGround Q (fun c hc => hBL c (hB.ground_subset c hc)) hB.1.2.1,
    S.attach.image fun x => Q ⟨x.1, hBL _ (hSubsetB _ x.2)⟩, ?_⟩, ?_, fun f => ⟨?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hB.ground_subset _ hy, rfl⟩
  · let T : Set L := L.val ⁻¹' ((κ : Set Ω) ∪ ↑S)
    have hT : L.val '' T = (κ : Set Ω) ∪ ↑S := Set.image_preimage_eq_of_subset (by
      rintro x hx; exact ⟨⟨x, hBL x (hSe ▸ Algebra.subset_adjoin hx)⟩, rfl⟩)
    have h1 : B.comap L.val = Algebra.adjoin k T := by
      apply Subalgebra.map_injective (f := L.val) Subtype.val_injective
      rw [map_comap_val hBL, AlgHom.map_adjoin, hT, ← hSe]
    rw [h1, AlgHom.map_adjoin]
    congr 1
    ext z
    constructor
    · rintro ⟨y, hy | hy, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))
    · rintro (⟨y, hy, rfl⟩ | hz)
      · exact ⟨y, Or.inl hy, rfl⟩
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        exact ⟨_, Or.inr x.2, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩; exact normValuation_le_one_iff.2 (hQ y (hBSg _ hy))
  · rintro ⟨f, rfl⟩
    obtain ⟨g, hg, h, hh, hf⟩ := (hB.2.2 f).1 f.2
    refine ⟨Q ⟨g, hBL g hg⟩, ⟨⟨g, hBL g hg⟩, hg, rfl⟩, Q ⟨h, hBL h hh⟩, ⟨⟨h, hBL h hh⟩, hh, rfl⟩, ?_⟩
    have hfe : f = ⟨g, hBL g hg⟩ / ⟨h, hBL h hh⟩ := Subtype.ext (by rw [hf]; rfl)
    rw [hfe]; exact map_div₀ Q _ _
  · rintro ⟨_, ⟨g, -, rfl⟩, _, ⟨h, -, rfl⟩, rfl⟩
    exact ⟨g / h, map_div₀ Q _ _⟩

theorem coe_centerSubalgebra_mappedCenter_eq_centerLocalization (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {κ : Subfield Ω} {B : Subalgebra k Ω}
    (hB : IsAffineModel κ (normValuation Ω) L B) (hS : (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B) :
    ((centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) : Subalgebra k Ω) : Set Ω) = centerLocalization (normValuation Ω) ((B.comap L.val).map Q) := by
  have hBL : ∀ x ∈ B, x ∈ L := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  rw [← centerSubalgebra_map_eq_mappedCenter Q A hQ (B.comap L.val) (by rw [map_comap_val hBL]; exact hS)]; rfl

theorem expansionCoeff_mem_centerSubalgebra_mappedCenter (A : PowerSeriesFlow L) (y : Q.fieldRange) (hy : (y : Ω) ∈ mappedFlowSubalgebra Q A) (e : ℕ) :
    expansionCoeff (transportedTaylor Q A.τ) e y ∈ centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) := by
  obtain ⟨s, hs, hsy⟩ := hy
  have : y = equivFieldRange Q s := Subtype.ext hsy.symm
  rw [this, expansionCoeff_transportedTaylor]
  exact ExpansionCoefficients.le_centerSubalgebra _ ⟨_, A.Sg_co s e hs, rfl⟩

theorem mappedCenter_subset_fieldRange (A : PowerSeriesFlow L) : (mappedFlowSubalgebra Q A : Set Ω) ⊆ Q.fieldRange := by
  rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩

end TransportedTaylorExpansion
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
