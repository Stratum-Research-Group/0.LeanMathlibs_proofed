import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistable
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open IsLocalRing

section
variable {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [Algebra A B] [Algebra.Etale A B]
  (𝔭 : Ideal A) [𝔭.IsPrime] (𝔮 : Ideal B) [𝔮.IsPrime] [𝔮.LiesOver 𝔭]

omit [IsNoetherianRing A] in
private theorem map_maximalIdeal_localRingHom_eq_of_unramified :
    (maximalIdeal (Localization.AtPrime 𝔭)).map
      (Localization.localRingHom 𝔭 𝔮 (algebraMap A B) Ideal.LiesOver.over) = maximalIdeal (Localization.AtPrime 𝔮) := by
  let _ := Localization.AtPrime.algebraOfLiesOver 𝔭 𝔮
  have h0 : Algebra.FormallyUnramified B (Localization.AtPrime 𝔮) := .of_isLocalization 𝔮.primeCompl
  have h1 : Algebra.IsUnramifiedAt A 𝔮 := Algebra.FormallyUnramified.comp A B _
  have h := ((Algebra.isUnramifiedAt_iff_map_eq A 𝔭 𝔮).mp h1).2
  rw [← h, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
  congr 1
  ext a
  rw [RingHom.comp_apply, Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply]

private theorem ringKrullDim_localization_le_of_flat :
    ringKrullDim (Localization.AtPrime 𝔭) ≤ ringKrullDim (Localization.AtPrime 𝔮) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭, IsLocalization.AtPrime.ringKrullDim_eq_height 𝔮,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown 𝔭 𝔮]
  exact WithBot.coe_le_coe.mpr le_self_add

private theorem isRegularSemistableLocalRing_localization_of_etale (ϖ : A)
    (h : IsRegularSemistableLocalRing (Localization.AtPrime 𝔭) (algebraMap A (Localization.AtPrime 𝔭) ϖ)) :
    IsRegularSemistableLocalRing (Localization.AtPrime 𝔮) (algebraMap B (Localization.AtPrime 𝔮) (algebraMap A B ϖ)) := by
  obtain ⟨hreg, hss⟩ := h
  have hB : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have hBq : IsNoetherianRing (Localization.AtPrime 𝔮) := IsLocalization.isNoetherianRing 𝔮.primeCompl _ hB
  have hAp : IsNoetherianRing (Localization.AtPrime 𝔭) := IsLocalization.isNoetherianRing 𝔭.primeCompl _ inferInstance
  obtain ⟨ψ, hψd⟩ : ∃ ψ, ψ = Localization.localRingHom 𝔭 𝔮 (algebraMap A B) Ideal.LiesOver.over := ⟨_, rfl⟩
  have hmax : (maximalIdeal (Localization.AtPrime 𝔭)).map ψ = maximalIdeal (Localization.AtPrime 𝔮) :=
    hψd ▸ map_maximalIdeal_localRingHom_eq_of_unramified 𝔭 𝔮
  have hle := ringKrullDim_localization_le_of_flat 𝔭 𝔮
  have hfg : Submodule.FG (maximalIdeal (Localization.AtPrime 𝔭)) := IsNoetherian.noetherian _
  have hsp : (maximalIdeal (Localization.AtPrime 𝔮)).spanFinrank ≤
      (maximalIdeal (Localization.AtPrime 𝔭)).spanFinrank := by
    have e0 : Ideal.span (maximalIdeal (Localization.AtPrime 𝔭)).generators = maximalIdeal (Localization.AtPrime 𝔭) :=
      Submodule.span_generators _
    have e : maximalIdeal (Localization.AtPrime 𝔮) =
        Ideal.span (ψ '' (maximalIdeal (Localization.AtPrime 𝔭)).generators) := by
      rw [← Ideal.map_span, e0, hmax]
    rw [e, ← Submodule.FG.generators_ncard hfg]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite ((Submodule.FG.finite_generators hfg).image _)).trans
      (Set.ncard_image_le (Submodule.FG.finite_generators hfg))
  have hdimA : (((maximalIdeal (Localization.AtPrime 𝔭)).spanFinrank : ℕ) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime 𝔭) := hreg.spanFinrank_maximalIdeal
  have hsp' : (((maximalIdeal (Localization.AtPrime 𝔮)).spanFinrank : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime 𝔭) := by
    rw [← hdimA]
    exact_mod_cast hsp
  have hregB : IsRegularLocalRing (Localization.AtPrime 𝔮) :=
    .of_spanFinrank_maximalIdeal_le _ (hsp'.trans hle)
  have hdim : ringKrullDim (Localization.AtPrime 𝔮) = ringKrullDim (Localization.AtPrime 𝔭) :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans hsp') hle
  refine ⟨hregB, fun hnu => ?_⟩
  have hψ : ψ (algebraMap A _ ϖ) = algebraMap B _ (algebraMap A B ϖ) := by
    rw [hψd, Localization.localRingHom_to_map]
  obtain ⟨m, z, I, e, hI, hz, hm, hϖ⟩ := hss (fun hu => hnu (hψ ▸ hu.map ψ))
  refine ⟨m, ψ ∘ z, I, Units.map (ψ : _ →* _) e, hI, fun x => ?_, hdim.trans hm, ?_⟩
  · have e1 : Ideal.span (Set.range z) = maximalIdeal (Localization.AtPrime 𝔭) := by
      ext x
      rw [hz x, mem_maximalIdeal, mem_nonunits_iff]
    rw [Set.range_comp, ← Ideal.map_span, e1, hmax, mem_maximalIdeal, mem_nonunits_iff]
  · rw [← hψ, hϖ, map_mul, map_prod]
    rfl

end

theorem regularSemistableOfEtale : RegularSemistableOfEtale.{u} := by
  intro A B _ _ _ φ hφ 𝔮 _ ϖ h
  let _ : Algebra A B := φ.toAlgebra
  have : Algebra.Etale A B := hφ
  have : 𝔮.LiesOver (𝔮.comap φ) := ⟨rfl⟩
  exact isRegularSemistableLocalRing_localization_of_etale (𝔮.comap φ) 𝔮 ϖ h

end Desingularization.SemistableReduction.LevelIdeals
