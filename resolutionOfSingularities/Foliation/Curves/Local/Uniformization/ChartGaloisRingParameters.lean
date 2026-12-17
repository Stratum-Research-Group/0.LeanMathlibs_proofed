import Foliation.Curves.Local.Uniformization.LocalUniformizationInputs
import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

theorem forallChartGaloisRingParamsGenerate : ForallChartGaloisRingParamsGenerate.{u} := by
  intro k Ω _ _ _ _ K F T K₀ _ _ ι D₀ ν₀ c G D γ Φ₀ h5 hL
  have hL' := hL
  obtain ⟨hreg, hlocR, hFF, hm⟩ := hL'
  let _ := (chartGaloisRingToRing c).toAlgebra
  obtain ⟨hOL, hH, -, -, -, hregR, -, hspan, hdimR, -⟩ :=
    (h5.chartRingsRegularHenselisation T h5.descentConditions.isTower c h5.descentConditions.isChart).2 T.numBlocks le_rfl
  obtain ⟨-, ζ, -, -, -, hu⟩ := chartGaloisAct_on_params h5.isStandardFramedSetup h5.valueGroupAndRankBounds h5.chartRingsRegularHenselisation h5.descentConditions (AlgEquiv.refl)
  let uS : T.Index → chartGaloisRing c := fun p => ⟨⟨c.normalizedCoord p, (hu p).1⟩, uParam_mem_ring c p p.1.isLt⟩
  refine ⟨uS, fun p => rfl, ?_, ?_⟩
  · have hmaxR : maximalIdeal (c.stageRing T.numBlocks) = Ideal.span {s' : c.stageRing T.numBlocks | (∃ i, (s' : Ω) = c.monomial i) ∨
        ∃ p : T.Index, p.1.val < T.numBlocks ∧ (s' : Ω) = c.normalizedCoord p} := by
      ext s
      exact (mem_maximalIdeal_iff_norm_lt_one hH.1 s).trans (hspan s)
    have hset : (chartGaloisRingToRing c) '' (Set.range (chartParamInRing c) ∪ Set.range uS) = {s' : c.stageRing T.numBlocks | (∃ i, (s' : Ω) = c.monomial i) ∨
        ∃ p : T.Index, p.1.val < T.numBlocks ∧ (s' : Ω) = c.normalizedCoord p} := by
      ext s'
      constructor
      · rintro ⟨s, (⟨i, rfl⟩ | ⟨p, rfl⟩), rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨p, p.1.isLt, rfl⟩
      · rintro (⟨i, hi⟩ | ⟨p, -, hp⟩)
        · exact ⟨chartParamInRing c i, Or.inl ⟨i, rfl⟩, Subtype.ext hi.symm⟩
        · exact ⟨uS p, Or.inr ⟨p, rfl⟩, Subtype.ext hp.symm⟩
    have halg : algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks) = chartGaloisRingToRing c := rfl
    calc maximalIdeal (chartGaloisRing c)
        = ((maximalIdeal (chartGaloisRing c)).map (algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks))).comap
            (algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks)) := (Ideal.comap_map_eq_self_of_faithfullyFlat _).symm
      _ = ((Ideal.span (Set.range (chartParamInRing c) ∪ Set.range uS)).map (algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks))).comap
            (algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks)) := by
          rw [halg, hm, hmaxR, Ideal.map_span, hset]
      _ = Ideal.span (Set.range (chartParamInRing c) ∪ Set.range uS) := Ideal.comap_map_eq_self_of_faithfullyFlat _
  · have hlh : IsLocalHom (algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks)) := ⟨fun s hs => by
      have h1 : ‖((chartGaloisRingToRing c s : c.stageRing T.numBlocks) : Ω)‖ = 1 := (isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hH.1 _).1 hs
      have hs0 : ((s : chartGaloisField c) : Ω) ≠ 0 := fun h0 => by
        rw [show ((chartGaloisRingToRing c s : c.stageRing T.numBlocks) : Ω) = ((s : chartGaloisField c) : Ω) from rfl, h0, norm_zero] at h1
        exact zero_ne_one h1
      have hinv : ((s : chartGaloisField c)⁻¹ : chartGaloisField c) ∈ chartGaloisRing c := by
        show (((s : chartGaloisField c)⁻¹ : chartGaloisField c) : Ω) ∈ c.stageRing T.numBlocks
        rw [IntermediateField.coe_inv]
        exact hH.1.2 _ s.2.out h1
      refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
      show (s : chartGaloisField c) * (s : chartGaloisField c)⁻¹ = 1
      exact mul_inv_cancel₀ fun h0 => hs0 (by rw [h0]; rfl)⟩
    have hm' : (maximalIdeal (chartGaloisRing c)).map (algebraMap (chartGaloisRing c) (c.stageRing T.numBlocks)) =
        maximalIdeal (c.stageRing T.numBlocks) := hm
    have hbij := cotangentBaseChangeMap_bijective (S := chartGaloisRing c) (R := c.stageRing T.numBlocks) hm'
    have hfr : Module.finrank (ResidueField (c.stageRing T.numBlocks)) (CotangentSpace (c.stageRing T.numBlocks)) =
        Module.finrank (ResidueField (chartGaloisRing c)) (CotangentSpace (chartGaloisRing c)) := by
      rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, Module.finrank_baseChange]
    have hS := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := chartGaloisRing c)).1 hreg
    have hR := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := c.stageRing T.numBlocks)).1 hregR
    have hcard : Fintype.card {p : T.Index // p.1.val < T.numBlocks} = Fintype.card T.Index :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun p => p.1.isLt)
    rw [← hS, ← hfr, hR, hdimR, hcard]
    rfl

end Foliation.Curves.Local.Uniformization
