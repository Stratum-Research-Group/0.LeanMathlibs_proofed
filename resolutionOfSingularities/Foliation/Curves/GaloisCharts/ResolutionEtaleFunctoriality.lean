import Foliation.Curves.GaloisCharts.ResolutionPullbackLocalRings

open AlgebraicGeometry CategoryTheory Limits

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels GaloisCharts Desingularization.SemistableReduction.SchemeModels Compat.Regularity

theorem resolutionLocalRingsEtaleCompatible : ResolutionLocalRingsEtaleCompatible.{u} := by
  intro R hR k L L' _ _ _ _ _ _ _ _ Dd hD Dd' hD' hF hF' φ hφ het
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  haveI := locallyOfFiniteType_specStructureMap k Dd' hD'
  haveI := ruleResolutionSeq_isIntegral_top R k Dd hD hR.1
  haveI := ruleResolutionSeq_isIntegral_top R k Dd' hD' hR.1
  let ψ : Spec (.of Dd') ⟶ Spec (.of Dd) := Spec.map (CommRingCat.ofHom φ.toRingHom)
  haveI hψet : Etale ψ := (HasRingHomProperty.Spec_iff (P := @Etale)).2 het
  have hψc : ψ ≫ specStructureMap k Dd = specStructureMap k Dd' := by
    simp only [ψ, specStructureMap, ← Spec.map_comp]
    congr 1
    ext c
    exact congrArg Subtype.val (φ.commutes c)
  have hpb : Hironaka.IsPullbackSeq ψ (ruleResolutionSeq R k Dd' hD') (ruleResolutionSeq R k Dd hD) :=
    hR.2.1 k _ _ (specStructureMap k Dd) (specStructureMap k Dd') ψ 0 hψc
  obtain ⟨E, hE⟩ := exists_pullbackSeq_top_iso_pullback ψ _ _ hpb
  let q : (ruleResolutionSeq R k Dd' hD').top ⟶ (ruleResolutionSeq R k Dd hD).top := E.hom ≫ pullback.snd ψ (ruleResolutionSeq R k Dd hD).topMap
  haveI : Flat q := inferInstance
  have hq : q ≫ (ruleResolutionSeq R k Dd hD).topMap = (ruleResolutionSeq R k Dd' hD').topMap ≫ ψ := by
    simp only [q, Category.assoc, ← pullback.condition, ← hE]
  let M := resolutionTopModel R hR.1 k Dd hD hF
  let M' := resolutionTopModel R hR.1 k Dd' hD' hF'
  have hgen := flat_map_genericPoint q
  have hsp : q (genericPoint _) ⤳ genericPoint _ := by rw [hgen]
  have hff : ∀ t, M'.φ (q.stalkMap _ ((ruleResolutionSeq R k Dd hD).top.presheaf.stalkSpecializes hsp t)) =
      algebraMap L L' (M.φ t) := by
    have := functionFieldTop_ringHom_ext R hR.1 k Dd hD
      (M'.φ.comp ((q.stalkMap (genericPoint _)).hom.comp ((ruleResolutionSeq R k Dd hD).top.presheaf.stalkSpecializes hsp).hom))
      ((algebraMap L L').comp M.φ) ?_
    · intro t
      exact congrArg (fun g => g t) this
    · intro d
      simp only [RingHom.comp_apply]
      rw [functionField_map_germ]
      have e1 : ∀ x, q.appTop ((ruleResolutionSeq R k Dd hD).topMap.appTop x) =
          (ruleResolutionSeq R k Dd' hD').topMap.appTop (ψ.appTop x) := by
        intro x
        exact congrArg (fun g : (ruleResolutionSeq R k Dd' hD').top ⟶ Spec (.of Dd) => g.appTop x) hq
      have e2 : ψ.appTop ((Scheme.ΓSpecIso (.of Dd)).inv d) = (Scheme.ΓSpecIso (.of Dd')).inv (φ d) :=
        (congrArg (fun g => g.hom d) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom))).symm
      rw [e1, e2]
      exact (functionFieldTopToField_germ R hR.1 k Dd' hD' hF' (φ d)).trans ((hφ d).trans
        (congrArg (algebraMap L L') (functionFieldTopToField_germ R hR.1 k Dd hD hF d).symm))
  have core' : ∀ (y' : (ruleResolutionSeq R k Dd' hD').top) (x : L),
      algebraMap L L' x ∈ (M'.stalkSubalgebra y' : Set L') ↔ x ∈ (M.stalkSubalgebra (q y') : Set L) :=
    fun y' x => modelOnOwnFunctionField_mem_pt_iff_of_flat M M' q y' (modelOnOwnFunctionField_ev_compat_of_functionField M M' q hsp hff y') x
  refine ⟨?_, ?_⟩
  · intro O' hO'
    obtain ⟨y', rfl⟩ := (mem_resolutionLocalRings_iff R hR.1 k Dd' hD' hF' O').1 hO'
    refine (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF _).2 ⟨q y', ?_⟩
    ext x
    exact core' y' x
  · intro O hO Q hQ hQO
    obtain ⟨y, rfl⟩ := (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF O).1 hO
    have hcentre : ∀ a : Dd, a ∈ ((ruleResolutionSeq R k Dd hD).topMap y).asIdeal ↔ IsNonunitIn (M.stalkSubalgebra y : Set L) (a : L) := by
      intro a
      set p := (ruleResolutionSeq R k Dd hD).topMap y
      haveI := p.isPrime
      letI : Algebra Dd ((Spec (.of Dd)).presheaf.stalk p) := StructureSheaf.stalkAlgebra Dd p
      haveI : IsLocalization.AtPrime ((Spec (.of Dd)).presheaf.stalk p) p.asIdeal :=
        StructureSheaf.IsLocalization.to_stalk Dd p
      have hg : SeparatedModels.stalkToField M y ((ruleResolutionSeq R k Dd hD).topMap.stalkMap y (algebraMap Dd _ a)) = (a : L) :=
        resolutionTopModel_ev_germ_base R hR.1 k Dd hD hF y a trivial
      have h3 := modelOnOwnFunctionField_isUnit_stalk_iff M y ((ruleResolutionSeq R k Dd hD).topMap.stalkMap y (algebraMap Dd _ a))
      rw [hg] at h3
      have h4 : IsUnit ((ruleResolutionSeq R k Dd hD).topMap.stalkMap y (algebraMap Dd _ a)) ↔ IsUnit (algebraMap Dd _ a) :=
        isUnit_map_iff _ _
      have h5 : IsUnit (algebraMap Dd ((Spec (.of Dd)).presheaf.stalk p) a) ↔ a ∈ p.asIdeal.primeCompl :=
        IsLocalization.AtPrime.isUnit_to_map_iff _ _ a
      have h6 : a ∈ p.asIdeal.primeCompl ↔ a ∉ p.asIdeal := Iff.rfl
      rw [← h4, h3] at h5
      rw [h6] at h5
      exact ⟨fun h => Classical.byContradiction fun hn => h5.1 hn h,
        fun h => Classical.byContradiction fun hn => h5.2 hn h⟩
    have hpt : ψ (⟨Q, hQ⟩ : PrimeSpectrum Dd') = (ruleResolutionSeq R k Dd hD).topMap y := by
      apply PrimeSpectrum.ext
      change Q.comap φ.toRingHom = _
      ext a
      rw [Ideal.mem_comap, hcentre]
      exact hQO a
    obtain ⟨z, -, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := ψ) (g := (ruleResolutionSeq R k Dd hD).topMap)
      (⟨Q, hQ⟩ : PrimeSpectrum Dd') y hpt
    have hqz : q (E.inv z) = y := by
      have : (E.inv ≫ q) z = y := by simp only [q, Iso.inv_hom_id_assoc]; exact hz2
      simpa using this
    refine ⟨M'.stalkSubalgebra (E.inv z), (mem_resolutionLocalRings_iff R hR.1 k Dd' hD' hF' _).2 ⟨_, rfl⟩, ?_⟩
    ext x
    have := core' (E.inv z) x
    rw [hqz] at this
    exact this

end Foliation.Curves.GaloisCharts
