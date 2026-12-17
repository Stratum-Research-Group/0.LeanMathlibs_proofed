import Foliation.Curves.GaloisCharts.ResolutionLocalRingsClauses
import Foliation.Curves.GaloisCharts.HomogeneousPrimeAvoidance
import Foliation.Compat.Blowups.AffineBlowupUniversal
import Foliation.Compat.Blowups.BlowupExistence
import Foliation.Compat.Blowups.BlowupOpenCover
import Foliation.Compat.Blowups.BlowupBasic
import Foliation.Compat.Blowups.AffineBlowupCartier

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

theorem finiteSetsInAffineOpen_proj {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] : FiniteSetsInAffineOpen (Proj 𝒜) := by
  intro S
  obtain ⟨n, hn, f, hf, hfS⟩ := projSpec_exists_homogeneous_avoid 𝒜 (show Finset (ProjectiveSpectrum 𝒜) from S)
  exact ⟨Proj.basicOpen 𝒜 f, Proj.isAffineOpen_basicOpen 𝒜 f hf hn, fun x hx => hfS x hx⟩

theorem finiteSetsInAffineOpen_of_iso {Y Z : Scheme.{u}} (e : Y ≅ Z) (hZ : FiniteSetsInAffineOpen Z) : FiniteSetsInAffineOpen Y := by
  classical
  intro S
  obtain ⟨V, hV, hSV⟩ := hZ (S.image fun y => e.hom y)
  exact ⟨e.hom ⁻¹ᵁ V, hV.preimage_of_isIso e.hom, fun y hy => hSV _ (Finset.mem_image_of_mem _ hy)⟩

theorem finiteSetsInAffineOpen_affineBlowup {R : Type u} [CommRing R] (J : Ideal R) :
    FiniteSetsInAffineOpen (Desingularization.Blowup.affineBlowup J) := by
  unfold Desingularization.Blowup.affineBlowup
  exact finiteSetsInAffineOpen_proj (Desingularization.Blowup.reesGrading J)

theorem exists_ideal_specIdealSheaf_eq (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ J : Ideal R, Desingularization.Blowup.specIdealSheaf J = I := by
  refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩), ?_⟩
  have h := (Scheme.IdealSheafData.equivOfIsAffine
      (X := Spec (CommRingCat.of R))).symm_apply_apply I
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h
  rw [Desingularization.Blowup.specIdealSheaf_eq_ofIdealTop, Ideal.map_map, ← CommRingCat.hom_comp,
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  exact h

theorem finiteSetsInAffineOpen_of_isBlowup_spec {R : Type u} [CommRing R] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of R)} {K : (Spec (CommRingCat.of R)).IdealSheafData}
    (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf p K) : FiniteSetsInAffineOpen Y := by
  obtain ⟨J, rfl⟩ := exists_ideal_specIdealSheaf_eq R K
  obtain ⟨e, -⟩ := h.exists_iso (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec J)
  exact finiteSetsInAffineOpen_of_iso e (finiteSetsInAffineOpen_affineBlowup J)

theorem blowupPreservesFiniteSetsInAffine : BlowupPreservesFiniteSetsInAffine.{u} := by
  intro X X' π I _ hπ hX S
  classical
  obtain ⟨U, hU, hSU⟩ := hX (S.image fun x => π x)
  have hY : FiniteSetsInAffineOpen (π ⁻¹ᵁ U).toScheme :=
    finiteSetsInAffineOpen_of_isBlowup_spec (R := Γ(X, U)) ((hπ.restrict U).comp_iso_hom hU.isoSpec)
  have hSV : ∀ x ∈ S, x ∈ π ⁻¹ᵁ U := fun x hx => hSU _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨W, hW, hSW⟩ := hY (S.subtype (· ∈ π ⁻¹ᵁ U))
  refine ⟨(π ⁻¹ᵁ U).ι ''ᵁ W, hW.image_of_isOpenImmersion (π ⁻¹ᵁ U).ι, fun x hx => ?_⟩
  have hxW := hSW ⟨x, hSV x hx⟩ (Finset.mem_subtype.2 hx)
  show x ∈ (π ⁻¹ᵁ U).ι '' (W : Set (π ⁻¹ᵁ U).toScheme)
  exact ⟨⟨x, hSV x hx⟩, hxW, rfl⟩

end Foliation.Curves.GaloisCharts
