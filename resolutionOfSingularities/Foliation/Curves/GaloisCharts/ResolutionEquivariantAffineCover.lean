import Foliation.Curves.GaloisCharts.BlowupSeqFiniteSetsInAffine
import Foliation.Curves.GaloisCharts.ResolutionAffineOpenRing

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

theorem isAffineOpen_inf_of_isSeparated {X : Scheme.{u}} {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [IsSeparated s]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) :=
  (isAffineHom_diagonal_iff (f := s)).mp inferInstance ⊤ (isAffineOpen_top _) U (fun _ _ => trivial) V
    (fun _ _ => trivial) hU hV

theorem isAffineOpen_iInf_of_isSeparated {X : Scheme.{u}} {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [IsSeparated s]
    {ι : Type u} [Finite ι] [Nonempty ι] {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) :
    IsAffineOpen (⨅ i, U i) :=
  InfClosed.iInf_mem_of_nonempty (s := Set.ofPred IsAffineOpen) (fun _ h _ h' => isAffineOpen_inf_of_isSeparated s h h') hU

theorem isLocalRingOfPiece_iff_mem_spec {k K : Type u} [Field k] [Field K] [Algebra k K] (A O : Subalgebra k K) :
    IsLocalRingOfPiece k A O ↔ O ∈ Desingularization.LogRegularModels.spec A := by
  constructor
  · rintro ⟨P, hP, hO⟩
    exact ⟨P, hP, SetLike.coe_injective (hO.trans (GlobalStep.localizationSet_eq_localizationAt hP))⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, hP, (GlobalStep.localizationSet_eq_localizationAt hP).symm⟩

end Foliation.Curves.GaloisCharts

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

theorem modelOnOwnFunctionField_pt_mem_spec_of_eq {k L : Type u} [Field k] [Field L] [Algebra k L] {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S]
    (M : FunctionFieldModel S k L) (V : S → S.Opens) (hVa : ∀ z, IsAffineOpen (V z)) (hgen : ∀ z, genericPoint S ∈ V z)
    (z i y : S) (hz : z = i) (hy : y ∈ V i) : M.stalkSubalgebra y ∈ Desingularization.LogRegularModels.spec (AffineCharts.chartSubalgebra M (V z) (hgen z)) := by
  subst hz
  exact AffineCharts.stalkSubalgebra_mem_spec_chartSubalgebra M (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) (hVa z) y hy

theorem resolutionEquivariantSmoothAffineCover : ResolutionEquivariantSmoothAffineCover.{u} := by
  intro R hG k L _ _ _ _ Dd hD hF hI H hHfin hHD
  haveI := ruleResolutionSeq_isIntegral_top R k Dd hD hG.1
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  haveI : Fintype H := Fintype.ofFinite H
  set M := resolutionTopModel R hG.1 k Dd hD hF with hM
  haveI : IsSeparated M.s := M.sep
  have hτex : ∀ σ : H, ∃ τ : (ruleResolutionSeq R k Dd hD).top ≅ (ruleResolutionSeq R k Dd hD).top,
      τ.hom ≫ (ruleResolutionSeq R k Dd hD).topMap = (ruleResolutionSeq R k Dd hD).topMap ≫ specRestrictAlgEquiv Dd (σ : L ≃ₐ[k] L) (hHD σ σ.2) :=
    fun σ => exists_resolutionTop_lift_of_algEquiv R k Dd hD hG.2.1 σ (hHD σ σ.2)
  choose τ hτ using hτex
  have hpt : ∀ (σ : H) y, (M.stalkSubalgebra ((τ σ).hom y)).map (σ : L ≃ₐ[k] L).toAlgHom = M.stalkSubalgebra y :=
    fun σ y => resolutionTopModel_pt_lift_map R hG.1 k Dd hD hF σ (hHD σ σ.2) (τ σ) (hτ σ) y
  have hcomp : ∀ (σ ρ : H) y, (τ σ).hom ((τ ρ).hom y) = (τ (ρ * σ)).hom y := by
    intro σ ρ y
    apply stalkSubalgebra_injective M
    apply Subalgebra.map_injective (f := ((ρ * σ : H) : L ≃ₐ[k] L).toAlgHom) ((((ρ * σ : H) : L ≃ₐ[k] L)).injective)
    rw [hpt (ρ * σ) y]
    have e : ((ρ * σ : H) : L ≃ₐ[k] L).toAlgHom =
        (ρ : L ≃ₐ[k] L).toAlgHom.comp (σ : L ≃ₐ[k] L).toAlgHom := by
      ext x; rfl
    rw [e, ← Subalgebra.map_map, hpt σ, hpt ρ]
  haveI : IsNoetherianRing Dd := by
    haveI : Algebra.FiniteType k Dd := (Subalgebra.fg_iff_finiteType Dd).1 hD
    exact Algebra.FiniteType.isNoetherianRing k Dd
  have hFA := blowupSeq_finiteSetsInAffineOpen_top (ruleResolutionSeq R k Dd hD)
  have hV : ∀ y : (ruleResolutionSeq R k Dd hD).top, ∃ V : (ruleResolutionSeq R k Dd hD).top.Opens, IsAffineOpen V ∧ y ∈ V ∧
      ∀ ρ : H, (τ ρ).hom ⁻¹ᵁ V = V := by
    intro y
    classical
    obtain ⟨U, hU, hSU⟩ := hFA (Finset.univ.image fun σ : H => (τ σ).hom y)
    have hmem : ∀ z, z ∈ (⨅ σ : H, (τ σ).hom ⁻¹ᵁ U) ↔ ∀ σ : H, (τ σ).hom z ∈ U := by
      intro z
      rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
      rfl
    refine ⟨⨅ σ : H, (τ σ).hom ⁻¹ᵁ U, isAffineOpen_iInf_of_isSeparated M.s (fun σ => hU.preimage (τ σ).hom), ?_, ?_⟩
    · rw [hmem]
      intro σ
      exact hSU _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
    · intro ρ
      ext z
      show (τ ρ).hom z ∈ (⨅ σ : H, (τ σ).hom ⁻¹ᵁ U) ↔ z ∈ (⨅ σ : H, (τ σ).hom ⁻¹ᵁ U)
      rw [hmem, hmem]
      constructor
      · intro h σ
        have e := hcomp (ρ⁻¹ * σ) ρ z
        rw [mul_inv_cancel_left] at e
        rw [← e]
        exact h _
      · intro h σ
        rw [hcomp]
        exact h _
  choose V hVa hyV hVτ using hV
  have hgen : ∀ y, genericPoint (ruleResolutionSeq R k Dd hD).top ∈ V y := fun y => AffineCharts.genericPoint_mem (hyV y)
  haveI : CompactSpace (ruleResolutionSeq R k Dd hD).top := by
    haveI := M.qc
    exact QuasiCompact.compactSpace_of_compactSpace M.s
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => ((V y : (ruleResolutionSeq R k Dd hD).top.Opens) : Set (ruleResolutionSeq R k Dd hD).top))
    (fun y => (V y).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hyV y⟩)
  let pts : Fin t.card → (ruleResolutionSeq R k Dd hD).top := fun q => (t.equivFin.symm q : (ruleResolutionSeq R k Dd hD).top)
  refine ⟨t.card, fun q => AffineCharts.chartSubalgebra M (V (pts q)) (hgen (pts q)), fun q => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact base_le_modelOpenRing R hG.1 k Dd hD hF _ _
  · exact AffineCharts.fg_chartSubalgebra M (hVa _) _
  · exact modelOpenRing_smooth R hG.1 k Dd hD hF _ _ (hVa _)
  · intro σ hσ
    let σH : H := ⟨σ, hσ⟩
    apply le_antisymm
    · exact modelOpenRing_map_le_of_lift R hG.1 k Dd hD hF (V (pts q)) (hgen (pts q)) σ (hHD σ hσ) (τ σH) (hτ σH) (hVτ (pts q) σH)
    · have h1 := modelOpenRing_map_le_of_lift R hG.1 k Dd hD hF (V (pts q)) (hgen (pts q)) ((σH⁻¹ : H) : L ≃ₐ[k] L) (hHD _ (σH⁻¹).2)
        (τ σH⁻¹) (hτ σH⁻¹) (hVτ (pts q) σH⁻¹)
      have h2 := Subalgebra.map_mono (f := σ.toAlgHom) h1
      rw [Subalgebra.map_map] at h2
      have e : σ.toAlgHom.comp ((σH⁻¹ : H) : L ≃ₐ[k] L).toAlgHom = AlgHom.id k L := by
        ext x
        show σ ((σ⁻¹ : L ≃ₐ[k] L) x) = x
        exact σ.apply_symm_apply x
      rw [e, Subalgebra.map_id] at h2
      exact h2
  · exact modelOpenRing_derivation_stable R hG.1 k Dd hD hF _ _ hG hI (hVa _)
  · intro O
    rw [mem_resolutionLocalRings_iff R hG.1 k Dd hD hF O]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
      refine ⟨t.equivFin ⟨i, hi⟩, ?_⟩
      rw [isLocalRingOfPiece_iff_mem_spec]
      exact modelOnOwnFunctionField_pt_mem_spec_of_eq M V hVa hgen _ i y (by simp [pts]) hyi
    · rintro ⟨q, hq⟩
      rw [isLocalRingOfPiece_iff_mem_spec] at hq
      obtain ⟨x, -, rfl⟩ := AffineCharts.exists_eq_stalkSubalgebra_of_mem_spec M (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) (hVa _) _ O hq
      exact ⟨x, rfl⟩

end Foliation.Curves.GaloisCharts
