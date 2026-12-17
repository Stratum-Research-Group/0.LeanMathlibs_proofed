import Foliation.Curves.Local.Uniformization.FiniteCoordinateModels

universe u

namespace Foliation.Curves.Local.Uniformization

open Statement.RankOne

section Segre

attribute [local instance] Classical.propDecidable

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

noncomputable def segreCoords (Xc G : Finset F) : Finset F :=
  (Xc ×ˢ G.powerset).image (fun p => p.1 * ∏ g ∈ p.2, g)

theorem mem_segreCoords {Xc G : Finset F} {z : F} :
    z ∈ segreCoords Xc G ↔ ∃ x ∈ Xc, ∃ A ⊆ G, z = x * ∏ g ∈ A, g := by
  simp only [segreCoords, Finset.mem_image, Finset.mem_product, Finset.mem_powerset, Prod.exists]
  constructor
  · rintro ⟨x, A, ⟨hx, hA⟩, rfl⟩; exact ⟨x, hx, A, hA, rfl⟩
  · rintro ⟨x, hx, A, hA, rfl⟩; exact ⟨x, A, ⟨hx, hA⟩, rfl⟩

theorem finset_prod_ne_zero_of_subset {G A : Finset F} (hG : ∀ g ∈ G, g ≠ 0) (hA : A ⊆ G) : ∏ g ∈ A, g ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun g hg => hG g (hA hg)

theorem segreCoords_ratios {Xc G : Finset F} (hG : ∀ g ∈ G, g ≠ 0) {x1 : F} (hx1 : x1 ∈ Xc)
    (hx10 : x1 ≠ 0) {A : Finset F} (hA : A ⊆ G) :
    (∀ x ∈ Xc, ∃ z ∈ segreCoords Xc G, z / (x1 * ∏ g ∈ A, g) = x / x1) ∧
    (∀ g ∈ G, g ∉ A → ∃ z ∈ segreCoords Xc G, z / (x1 * ∏ g ∈ A, g) = g) ∧
    (∀ g ∈ A, ∃ z ∈ segreCoords Xc G, z / (x1 * ∏ g ∈ A, g) = g⁻¹) := by
  have hP := finset_prod_ne_zero_of_subset hG hA
  refine ⟨fun x hx => ⟨x * ∏ g ∈ A, g, mem_segreCoords.2 ⟨x, hx, A, hA, rfl⟩, ?_⟩,
    fun g hg hgA => ⟨x1 * ∏ g ∈ insert g A, g,
      mem_segreCoords.2 ⟨x1, hx1, insert g A, Finset.insert_subset hg hA, rfl⟩, ?_⟩,
    fun g hgA => ⟨x1 * ∏ g ∈ A.erase g, g,
      mem_segreCoords.2 ⟨x1, hx1, A.erase g, (Finset.erase_subset _ _).trans hA, rfl⟩, ?_⟩⟩
  · field_simp
  · rw [Finset.prod_insert hgA]; field_simp
  · have hg0 : g ≠ 0 := hG g (hA hgA)
    have e := Finset.mul_prod_erase A (fun g => g) hgA
    rw [← e]
    have hE : ∏ g ∈ A.erase g, g ≠ 0 := finset_prod_ne_zero_of_subset hG ((Finset.erase_subset _ _).trans hA)
    field_simp

theorem affinePieceOfSet_segreCoords_le {Xc G : Finset F} (hG : ∀ g ∈ G, g ≠ 0) {x1 : F} (hx1 : x1 ∈ Xc)
    (hx10 : x1 ≠ 0) {A : Finset F} (hA : A ⊆ G) {V : Subring F}
    (hmin : ∀ z ∈ segreCoords Xc G, z / (x1 * ∏ g ∈ A, g) ∈ V) {R : Subalgebra k F}
    (hX : ∀ x ∈ Xc, x / x1 ∈ R) (hin : ∀ g ∈ G, g ∈ V → g ∈ R)
    (hinv : ∀ g ∈ G, g⁻¹ ∈ V → g⁻¹ ∈ R) :
    affinePieceOfSet k (segreCoords Xc G : Set F) (x1 * ∏ g ∈ A, g) ≤ R := by
  obtain ⟨-, h2, h3⟩ := segreCoords_ratios hG hx1 hx10 hA
  have hinA : ∀ g ∈ G, g ∉ A → g ∈ R := fun g hg hgA => by
    obtain ⟨z, hz, e⟩ := h2 g hg hgA
    exact hin g hg (e ▸ hmin z hz)
  have hinvA : ∀ g ∈ A, g⁻¹ ∈ R := fun g hgA => by
    obtain ⟨z, hz, e⟩ := h3 g hgA
    exact hinv g (hA hgA) (e ▸ hmin z hz)
  refine Algebra.adjoin_le ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, B, hB, rfl⟩ := mem_segreCoords.1 (Finset.mem_coe.1 hz)
  have hPA := finset_prod_ne_zero_of_subset hG hA
  have e1 : ∏ g ∈ B, g = (∏ g ∈ B \ A, g) * ∏ g ∈ B ∩ A, g := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  have e2 : ∏ g ∈ A, g = (∏ g ∈ A \ B, g) * ∏ g ∈ B ∩ A, g := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter A B),
      Finset.sdiff_union_inter]
  have hC : ∏ g ∈ B ∩ A, g ≠ 0 := finset_prod_ne_zero_of_subset hG (Finset.inter_subset_left.trans hB)
  have hD : ∏ g ∈ A \ B, g ≠ 0 := finset_prod_ne_zero_of_subset hG (Finset.sdiff_subset.trans hA)
  have e : (x * ∏ g ∈ B, g) / (x1 * ∏ g ∈ A, g) =
      (x / x1) * (∏ g ∈ B \ A, g) * ∏ g ∈ A \ B, g⁻¹ := by
    rw [Finset.prod_inv_distrib, e1, e2]
    field_simp
  show (x * ∏ g ∈ B, g) / (x1 * ∏ g ∈ A, g) ∈ R
  rw [e]
  refine R.mul_mem (R.mul_mem (hX x hx) (R.prod_mem fun g hg => ?_)) (R.prod_mem fun g hg => ?_)
  · obtain ⟨hgB, hgA⟩ := Finset.mem_sdiff.1 hg
    exact hinA g (hB hgB) hgA
  · exact hinvA g (Finset.mem_sdiff.1 hg).1

theorem segreCoords_centre_mem {Xc G : Finset F} (hG : ∀ g ∈ G, g ≠ 0) {x1 : F} (hx1 : x1 ∈ Xc)
    (hx10 : x1 ≠ 0) {A : Finset F} (hA : A ⊆ G) {V : Subring F}
    (hmin : ∀ z ∈ segreCoords Xc G, z / (x1 * ∏ g ∈ A, g) ∈ V) {g : F} (hg : g ∈ G) :
    (g ∈ V → g ∈ locAtUnits (affinePieceOfSet k (segreCoords Xc G : Set F) (x1 * ∏ g ∈ A, g)) V) ∧
    (g⁻¹ ∈ V → g⁻¹ ∈ locAtUnits (affinePieceOfSet k (segreCoords Xc G : Set F) (x1 * ∏ g ∈ A, g)) V) := by
  obtain ⟨-, h2, h3⟩ := segreCoords_ratios hG hx1 hx10 hA
  set P := affinePieceOfSet k (segreCoords Xc G : Set F) (x1 * ∏ g ∈ A, g)
  have hg0 : g ≠ 0 := hG g hg
  by_cases hgA : g ∈ A
  · obtain ⟨z, hz, e⟩ := h3 g hgA
    have hP : g⁻¹ ∈ P := e ▸ div_mem_affinePieceOfSet (Finset.mem_coe.2 hz)
    have hV : g⁻¹ ∈ V := e ▸ hmin z hz
    refine ⟨fun hgV => ⟨1, P.one_mem, g⁻¹, hP, ⟨inv_ne_zero hg0, hV, by rwa [inv_inv]⟩,
      by rw [one_div, inv_inv]⟩, fun _ => le_locAtUnits P V hP⟩
  · obtain ⟨z, hz, e⟩ := h2 g hg hgA
    have hP : g ∈ P := e ▸ div_mem_affinePieceOfSet (Finset.mem_coe.2 hz)
    have hV : g ∈ V := e ▸ hmin z hz
    exact ⟨fun _ => le_locAtUnits P V hP,
      fun hgV => ⟨1, P.one_mem, g, hP, ⟨hg0, hV, hgV⟩, by rw [one_div]⟩⟩

theorem segreCoords_centre_restrict {Xc G : Finset F} (hG : ∀ g ∈ G, g ≠ 0) {x1 : F} (hx1 : x1 ∈ Xc)
    (hx10 : x1 ≠ 0) {A : Finset F} (hA : A ⊆ G) {V : Subring F}
    (hmin : ∀ z ∈ segreCoords Xc G, z / (x1 * ∏ g ∈ A, g) ∈ V) :
    ∀ x ∈ Xc, x / x1 ∈ V ∧ x / x1 ∈ affinePieceOfSet k (segreCoords Xc G : Set F) (x1 * ∏ g ∈ A, g) := by
  intro x hx
  obtain ⟨z, hz, e⟩ := (segreCoords_ratios hG hx1 hx10 hA).1 x hx
  exact ⟨e ▸ hmin z hz, e ▸ div_mem_affinePieceOfSet (Finset.mem_coe.2 hz)⟩

theorem affinePieceOfSet_le_segreCoords {Xc G : Finset F} (hG : ∀ g ∈ G, g ≠ 0) {x1 : F} (hx1 : x1 ∈ Xc)
    (hx10 : x1 ≠ 0) {A : Finset F} (hA : A ⊆ G) :
    affinePieceOfSet k (Xc : Set F) x1 ≤ affinePieceOfSet k (segreCoords Xc G : Set F) (x1 * ∏ g ∈ A, g) := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, e⟩ := (segreCoords_ratios hG hx1 hx10 hA).1 x (Finset.mem_coe.1 hx)
  show x / x1 ∈ affinePieceOfSet k (segreCoords Xc G : Set F) (x1 * ∏ g ∈ A, g)
  rw [← e]; exact div_mem_affinePieceOfSet (Finset.mem_coe.2 hz)

theorem segreCoords_map_mem {Xc G : Finset F} (σ : F ≃ₐ[k] F) (hX : ∀ x ∈ Xc, σ x = x)
    (hGσ : ∀ g ∈ G, σ g ∈ G) {z : F} (hz : z ∈ segreCoords Xc G) : σ z ∈ segreCoords Xc G := by
  obtain ⟨x, hx, A, hA, rfl⟩ := mem_segreCoords.1 hz
  refine mem_segreCoords.2 ⟨x, hx, A.image σ, fun g hg => ?_, ?_⟩
  · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg; exact hGσ g' (hA hg')
  · rw [map_mul, hX x hx, map_prod, Finset.prod_image (fun a _ b _ h => σ.injective h)]

end Segre

section Package

variable {k F : Type u} [Field k] [CharZero k] [Field F] [Algebra k F]

theorem exists_normal_galoisStable_model (Y₀ : Finset F) (Γ : Finset (F ≃ₐ[k] F)) (h1 : 1 ∈ Γ)
    (hmul : ∀ σ ∈ Γ, ∀ τ ∈ Γ, σ * τ ∈ Γ) (hstab : ∀ σ ∈ Γ, ∀ y ∈ Y₀, σ y ∈ Y₀)
    (hne : ∃ y ∈ Y₀, y ≠ 0)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    (hfrac : ∀ y0 ∈ Y₀, y0 ≠ 0 → ∀ f : F, ∃ d ∈ affinePieceOfSet k (Y₀ : Set F) y0, d ≠ 0 ∧
      IsIntegral (affinePieceOfSet k (Y₀ : Set F) y0) (d * f)) :
    ∃ Y : Finset F, IsProjectiveModel k (coordsWithZero Y) ∧ IsNormalModel k (coordsWithZero Y) ∧
      (∀ σ ∈ Γ, ∀ y ∈ Y, σ y ∈ Y) ∧
      ∀ V : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ V) → ∀ y0 ∈ Y₀, y0 ≠ 0 →
        (∀ z ∈ Y₀, z / y0 ∈ V) → ∃ y ∈ Y, y ≠ 0 ∧ (∀ z ∈ Y, z / y ∈ V) ∧
          ∀ x, x ∈ affinePieceOfSet k (Y : Set F) y ↔ IsIntegral (affinePieceOfSet k (Y₀ : Set F) y0) x := by
  obtain ⟨Y, h, hst, hpow, hpiece⟩ := exists_galoisStable_normalisation Y₀ Γ h1 hmul hstab hfg hfrac
  have hfr : ∀ y0 ∈ Y₀, y0 ≠ 0 → ∀ f : F, ∃ a ∈ affinePieceOfSet k (Y : Set F) (y0 ^ h),
      ∃ b ∈ affinePieceOfSet k (Y : Set F) (y0 ^ h), b ≠ 0 ∧ f = a / b := by
    intro y0 hy0 h0 f
    obtain ⟨d, hd, hd0, hdf⟩ := hfrac y0 hy0 h0 f
    refine ⟨d * f, (hpiece y0 hy0 h0 _).2 hdf, d, (hpiece y0 hy0 h0 _).2
      (isIntegral_algebraMap (x := (⟨d, hd⟩ : affinePieceOfSet k (Y₀ : Set F) y0))), hd0, ?_⟩
    rw [mul_div_cancel_left₀ _ hd0]
  have hcentre : ∀ V : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ V) → ∀ y0 ∈ Y₀,
      y0 ≠ 0 → (∀ z ∈ Y₀, z / y0 ∈ V) → ∃ y ∈ Y, y ≠ 0 ∧ (∀ z ∈ Y, z / y ∈ V) ∧
        ∀ x, x ∈ affinePieceOfSet k (Y : Set F) y ↔ IsIntegral (affinePieceOfSet k (Y₀ : Set F) y0) x := by
    intro V hk y0 hy0 h0 hmin
    refine ⟨y0 ^ h, hpow y0 hy0 h0, pow_ne_zero _ h0, fun z hz => ?_, hpiece y0 hy0 h0⟩
    refine mem_valuationSubring_of_isIntegral V (A := affinePieceOfSet k (Y₀ : Set F) y0) ?_
      ((hpiece y0 hy0 h0 _).1 (div_mem_affinePieceOfSet (Finset.mem_coe.2 hz)))
    intro a ha
    exact mem_of_mem_adjoin_of_subset hk (by rintro _ ⟨w, hw, rfl⟩; exact hmin w (Finset.mem_coe.1 hw)) ha
  obtain ⟨y0, hy0, h0⟩ := hne
  refine ⟨Y, isProjectiveModel_coordsWithZero (hpow y0 hy0 h0) (pow_ne_zero _ h0) (hfr y0 hy0 h0), ?_,
    hst, hcentre⟩
  refine isNormalModel_coordsWithZero (fun V hk => ?_)
  obtain ⟨y1, hy1, h1', hmin⟩ := exists_centre_coord V ⟨y0, hy0, h0⟩
  obtain ⟨y, hy, hy0', hminY, hpc⟩ := hcentre V hk y1 hy1 h1' hmin
  refine ⟨y, hy, hy0', hminY, fun x hx => ?_, ?_⟩
  · rw [hpc]
    exact isIntegral_trans_subalgebra (fun b hb => (hpc b).1 hb) hx
  · intro f
    obtain ⟨d, hd, hd0, hdf⟩ := hfrac y1 hy1 h1' f
    refine ⟨d * f, (hpc _).2 hdf, d, (hpc _).2
      (isIntegral_algebraMap (x := (⟨d, hd⟩ : affinePieceOfSet k (Y₀ : Set F) y1))), hd0, ?_⟩
    rw [mul_div_cancel_left₀ _ hd0]

end Package

end Foliation.Curves.Local.Uniformization
