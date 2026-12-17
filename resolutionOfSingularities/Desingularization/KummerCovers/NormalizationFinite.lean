import Desingularization.KummerCovers.ToricChart

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TensorProduct

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

set_option backward.isDefEq.respectTransparency.types false in
theorem finite_link : KummerNormalizationIsFiniteOfCharts.{u} := by
  intro hLC hTL hNG hG O _ _ _ h0 X f hf B hB J W π hπ m O' _ _ _ _ ϖ ϖ' hm hϖ hϖ' he hfin hmono
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsFinite)
  intro y
  by_cases hy : Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O' y = closedPoint O'
  · set w := pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) y with hwdef
    have hw : (π ≫ f) w = closedPoint O := by
      have h1 : (π ≫ f) w = Spec.map (CommRingCat.ofHom (algebraMap O O'))
          (pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) y) := by
        rw [hwdef, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      rw [h1]
      change Spec.map (CommRingCat.ofHom (algebraMap O O')) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O' y) = _
      rw [hy]
      have : Algebra.IsIntegral O O' := Algebra.IsIntegral.of_finite O O'
      apply PrimeSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (maximalIdeal O'))
    obtain ⟨U, hwU, r, s, d, a', u, x, y', v', hCD⟩ := hLC O h0 X f hf B hB J W π hπ ϖ hϖ m hm w hw (hmono w hw)
    letI : Algebra O Γ(W, U.1) := (sectionOver (π ≫ f) U.1).toAlgebra
    obtain ⟨C, _, _, _, _, hCfin, hCint, -⟩ :=
      hTL O h0 O' ϖ ϖ' m hm hϖ hϖ' he hfin Γ(W, U.1) r s d a' u x y' v' hCD
    obtain ⟨-, -, -, -, hF⟩ := hNG O X W f π O' ϖ' U C hCfin hCint
    exact ⟨_, hwU, hF⟩
  · have := (hG O h0 X f hf B hB J W π hπ m O' ϖ ϖ' hm hϖ hϖ' he hfin).1
    exact ⟨specialFiberCompl (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O'), hy, inferInstance⟩

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
