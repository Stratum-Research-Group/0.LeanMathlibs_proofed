import Desingularization.KummerCovers.ToricChart

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TensorProduct

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem special_link : ToricChartsOverClosedPointOfLocalCharts.{u} := by
  intro hLC hTL hNG O _ _ _ h0 X f hf B hB J W π hπ m O' _ _ _ _ ϖ ϖ' hm hϖ hϖ' he hfin hmono v hv
  set w := pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) (fromAwayNormalization f π O' ϖ' v) with hwdef
  have hw : (π ≫ f) w = closedPoint O := by
    have h1 : (π ≫ f) w = Spec.map (CommRingCat.ofHom (algebraMap O O'))
        (pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) (fromAwayNormalization f π O' ϖ' v)) := by
      rw [hwdef, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    have h2 : pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) (fromAwayNormalization f π O' ϖ' v) =
        closedPoint O' := by
      rw [← hv, Scheme.Hom.comp_apply]
    rw [h1, h2]
    have : Algebra.IsIntegral O O' := Algebra.IsIntegral.of_finite O O'
    apply PrimeSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (maximalIdeal O'))
  obtain ⟨U, hwU, r, s, d, a', u, x, y, v', hCD⟩ := hLC O h0 X f hf B hB J W π hπ ϖ hϖ m hm w hw (hmono w hw)
  letI : Algebra O Γ(W, U.1) := (sectionOver (π ≫ f) U.1).toAlgebra
  obtain ⟨C, _, _, _, _, hCfin, hCint, n, k, s', nr, q₀, hq, ψ, hsharp, hψet, hψc⟩ :=
    hTL O h0 O' ϖ ϖ' m hm hϖ hϖ' he hfin Γ(W, U.1) r s d a' u x y v' hCD
  obtain ⟨Vo, e, hmem, hcomp, -⟩ := hNG O X W f π O' ϖ' U C hCfin hCint
  refine ⟨Vo, n, k, s', nr, q₀, hq, ϖ', e.hom ≫ Spec.map (CommRingCat.ofHom ψ), (hmem v).2 hwU, hsharp, hϖ',
    ?_, ?_⟩
  · have : Etale (Spec.map (CommRingCat.ofHom ψ)) := (HasRingHomProperty.Spec_iff (P := @Etale)).2 hψet
    infer_instance
  · rw [Category.assoc, ← Spec.map_comp, ← hcomp]
    congr 2
    ext t
    exact congrArg (fun φ => φ t) hψc

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
