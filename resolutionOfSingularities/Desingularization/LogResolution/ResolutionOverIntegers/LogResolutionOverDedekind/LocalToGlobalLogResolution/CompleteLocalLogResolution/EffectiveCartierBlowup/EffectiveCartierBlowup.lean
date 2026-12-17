import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.LocallyPrincipalIdeals
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace TraceAndResidualIdeal

theorem exists_local_isLocallyGeneratedByNonZeroDivisor_comap {X : Scheme.{u}} [IsNoetherian X] [IsIntegral X] (T : Set X) (hT : IsClosed T)
    (U : X.affineOpens) (hU : ¬ (U.1 : Set X) ⊆ T) (J : X.IdealSheafData) (hJ : ∀ x, x ∉ T → IsInvertibleAt J x) :
    ∃ b : X.IdealSheafData, (b.support : Set X) ⊆ T ∧
      ∀ (W : Scheme.{u}) [IsIntegral W] (ρ : W ⟶ U.1.toScheme),
        (∀ V : U.1.toScheme.Opens, (V : Set U.1.toScheme).Nonempty → ((ρ ⁻¹ᵁ V : W.Opens) : Set W).Nonempty) →
        Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((b.comap U.1.ι).comap ρ) →
          Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((J.comap U.1.ι).comap ρ) := by
  classical
  obtain ⟨x0, hx0U, hx0T⟩ := Set.not_subset.mp hU
  have : Nonempty U.1 := ⟨⟨x0, hx0U⟩⟩
  have : IsAffine U.1.toScheme := U.2
  have : IsNoetherianRing Γ(U.1.toScheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  have hinv : ∀ y : U.1.toScheme, U.1.ι.base y ∉ T → IsInvertibleAt (J.comap U.1.ι) y :=
    fun y hy => isInvertibleAt_comap U.1.ι J y (hJ _ hy)
  have hJJne : (J.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ ≠ ⊥ := by
    intro h0
    let y0 : U.1.toScheme := ⟨x0, hx0U⟩
    have hy0 : U.1.ι.base y0 ∉ T := hx0T
    have h1 := hinv y0 hy0
    unfold IsInvertibleAt IsInvertibleIdeal at h1
    obtain ⟨f, hf, he⟩ := h1
    rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkVanishingIdeal.stalkIdeal_eq_map_germ (J.comap U.1.ι) y0 ⟨⊤, isAffineOpen_top _⟩ trivial, h0,
      Ideal.map_bot] at he
    exact nonZeroDivisors.ne_zero hf (Ideal.span_singleton_eq_bot.mp he.symm)
  obtain ⟨g, hgJ, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJJne
  refine ⟨(ofIdealTop (traceIdeal ((J.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩) g)).map U.1.ι, ?_, ?_⟩
  · refine support_map_subset U.1 _ T hT fun y hy => ?_
    obtain ⟨s, hs, hsy⟩ := exists_mem_traceIdeal_mem_basicOpen (J.comap U.1.ι) g hgJ y (hinv y hy)
    exact not_mem_support_ofIdealTop_of_mem_basicOpen _ s hs y hsy
  · intro W _ ρ hpre hb
    rw [Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.comap_map_eq_of_flat_of_mono] at hb
    have hJ'eq : J.comap U.1.ι = ofIdealTop ((J.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩) := by
      have h := (equivOfIsAffine (X := U.1.toScheme)).symm_apply_apply (J.comap U.1.ι)
      rw [equivOfIsAffine_apply, equivOfIsAffine_symm_apply] at h
      exact h.symm
    have key : J.comap U.1.ι * ofIdealTop (residualIdeal ((J.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩) g) =
        ofIdealTop (Ideal.span {g}) * ofIdealTop (traceIdeal ((J.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩) g) := by
      have key' : ∀ (L : U.1.toScheme.IdealSheafData) (JJ : Ideal Γ(U.1.toScheme, ⊤)), L = ofIdealTop JJ →
          L * ofIdealTop (residualIdeal JJ g) = ofIdealTop (Ideal.span {g}) * ofIdealTop (traceIdeal JJ g) := by
        rintro L JJ rfl
        rw [← ofIdealTop_mul, ← ofIdealTop_mul, mul_residualIdeal_eq]
      exact key' _ _ hJ'eq
    have hG : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (ofIdealTop (Ideal.span {g}) : U.1.toScheme.IdealSheafData) :=
      fun _ => ⟨(⟨⊤, isAffineOpen_top U.1.toScheme⟩ : U.1.toScheme.affineOpens), g, trivial,
        mem_nonZeroDivisors_of_ne_zero hg0, ofIdealTop_ideal_top _⟩
    have hG' := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupPreimage.isLocallyGeneratedByNonZeroDivisor_comap _ hG ρ hpre
    have h2 := isLocallyGeneratedByNonZeroDivisor_mul hG' hb
    rw [← comap_mul, ← key, comap_mul, mul_comm] at h2
    exact isLocallyGeneratedByNonZeroDivisor_right_of_mul h2

end TraceAndResidualIdeal

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.TraceAndResidualIdeal in
theorem existsBlowupIsEffectiveCartier : ExistsBlowupIsEffectiveCartier.{u} := by
  intro X _ _ T hT hTne c I hI
  classical
  have hex : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 := fun x => by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨V, hV⟩, hxV⟩
  choose U hxU using hex
  have hnd : ∀ x, ¬ ((U x).1 : Set X) ⊆ T := by
    intro x hsub
    apply hTne
    have hd : Dense ((U x).1 : Set X) := (U x).1.isOpen.dense ⟨x, hxU x⟩
    have h1 : closure ((U x).1 : Set X) ⊆ T := closure_minimal hsub hT
    rw [hd.closure_eq] at h1
    exact Set.eq_univ_of_univ_subset h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x).1 : Set X)) (fun x => (U x).1.isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  choose b hbT hbE using fun (x : X) (j : Fin c) => exists_local_isLocallyGeneratedByNonZeroDivisor_comap T hT (U x) (hnd x) (I j) (hI j)
  let a : X.IdealSheafData := ∏ x ∈ t, ∏ j, b x j
  have hsupp : (a.support : Set X) ⊆ T :=
    support_prod_subset t _ T fun x _ => support_prod_subset Finset.univ _ T fun j _ => hbT x j
  have hne : (a.support : Set X) ≠ Set.univ := fun h => hTne (Set.univ_subset_iff.mp (h ▸ hsupp))
  have hbl : Desingularization.Blowup.IsBlowupAlongIdealSheaf (Desingularization.Blowup.blowup.proj a) a := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj a
  refine ⟨a, Desingularization.Blowup.blowup a, Desingularization.Blowup.blowup.proj a, hbl, hsupp, fun j => ?_⟩
  set ρ := Desingularization.Blowup.blowup.proj a with hρ
  have : IsIntegral (Desingularization.Blowup.blowup a) := (Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X _ ρ a hbl hne).1
  have hA : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap ρ) := hbl.1
  simp only [a, comap_finset_prod] at hA
  have hbx : ∀ x ∈ t, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((b x j).comap ρ) := fun x hx =>
    isLocallyGeneratedByNonZeroDivisor_of_prod_of_mem Finset.univ _ (isLocallyGeneratedByNonZeroDivisor_of_prod_of_mem t _ hA hx) (Finset.mem_univ j)
  have e1 : ∀ (x : X) (K : X.IdealSheafData),
      (K.comap ρ).comap (ρ ⁻¹ᵁ (U x).1).ι = (K.comap (U x).1.ι).comap (ρ ∣_ (U x).1) := by
    intro x K
    rw [← comap_comp, ← comap_comp, morphismRestrict_ι]
  refine Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.of_isOpenImmersion_cover ((I j).comap ρ)
    (fun x : t => (ρ ⁻¹ᵁ (U x.1).1).toScheme) (fun x => (ρ ⁻¹ᵁ (U x.1).1).ι) (fun w => ?_) (fun x => ?_)
  · obtain ⟨x, hx, hwx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (ρ.base w)))
    exact ⟨⟨x, hx⟩, by rw [Scheme.Opens.range_ι]; exact hwx⟩
  · obtain ⟨x, hx⟩ := x
    have : Nonempty (U x).1 := ⟨⟨x, hxU x⟩⟩
    have : Nonempty (ρ ⁻¹ᵁ (U x).1) :=
      (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupPreimage.preimage_nonempty_of_isBlowupAlongIdealSheaf ρ a hbl hne (U x).1 ⟨x, hxU x⟩).to_subtype
    have hne' : ((a.comap (U x).1.ι).support : Set (U x).1.toScheme) ≠ Set.univ := by
      intro h
      obtain ⟨x1, hx1U, hx1T⟩ := Set.not_subset.mp (hnd x)
      have h1 : (⟨x1, hx1U⟩ : (U x).1.toScheme) ∈ ((a.comap (U x).1.ι).support : Set (U x).1.toScheme) := by
        rw [h]; trivial
      exact hx1T (hsupp (mem_support_comap.mp h1))
    have hpre := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupPreimage.preimage_nonempty_of_isBlowupAlongIdealSheaf (ρ ∣_ (U x).1) (a.comap (U x).1.ι)
      (hbl.restrict (U x).1) hne'
    show Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (((I j).comap ρ).comap (ρ ⁻¹ᵁ (U x).1).ι)
    rw [e1]
    refine hbE x j _ (ρ ∣_ (U x).1) hpre ?_
    rw [← e1]
    exact Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion (hbx x hx) _

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
