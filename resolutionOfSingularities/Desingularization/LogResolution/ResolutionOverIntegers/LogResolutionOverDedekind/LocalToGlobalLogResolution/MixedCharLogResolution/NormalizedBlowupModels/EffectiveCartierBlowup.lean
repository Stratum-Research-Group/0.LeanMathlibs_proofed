import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.SeparatingBlowupPropositions
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIso
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.BlowupProperBirational
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.LocallyPrincipalIdeals
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace LocallyPrincipalBlowupIdeal

theorem ideal_ne_bot_of_ne_bot {X : Scheme.{u}} [IsIntegral X] {Q : X.IdealSheafData} (hQ : Q ≠ ⊥) (W : X.affineOpens) (x : X)
    (hx : x ∈ W.1) : Q.ideal W ≠ ⊥ := by
  intro h
  apply Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BlowupBirational.support_ne_univ_of_ne_bot hQ
  have hsub : (W.1 : Set X) ⊆ (Q.support : Set X) := by
    intro y hy
    refine (Scheme.IdealSheafData.mem_support_iff_of_mem (U := W) hy).2 ?_
    rw [h, Scheme.mem_zeroLocus_iff]
    intro f hf
    have hf0 : f = 0 := hf
    rw [hf0, Scheme.basicOpen_zero]
    exact fun h => h
  have hd : Dense (W.1 : Set X) := W.1.isOpen.dense ⟨x, hx⟩
  exact Set.eq_univ_of_univ_subset (hd.closure_eq ▸ closure_minimal hsub Q.support.isClosed)

theorem exists_affineOpen_ideal_eq_span_of_isPrincipal {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {Q : X.IdealSheafData} (hQ : Q ≠ ⊥)
    (x : X) (hp : (stalkIdeal Q x).IsPrincipal) :
    ∃ (V : X.affineOpens) (g : Γ(X, V.1)), x ∈ V.1 ∧ g ∈ nonZeroDivisors Γ(X, V.1) ∧ Q.ideal V = Ideal.span {g} := by
  obtain ⟨U, hxU⟩ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StalkIdealGerm.exists_affineOpen_mem X x
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have := IsAffineOpen.isLocalization_stalk U.2 ⟨x, hxU⟩
  have hmap : ∀ I : Ideal Γ(X, U.1), I.map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) =
      I.map (X.presheaf.germ U.1 x hxU).hom := fun I => rfl
  set P := (IsAffineOpen.primeIdealOf U.2 ⟨x, hxU⟩).asIdeal
  obtain ⟨s, hs⟩ := hp.principal
  rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StalkIdealGerm.stalkIdeal_eq_map_germ Q U x hxU, ← hmap] at hs
  have hs' : (Q.ideal U).map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) = Ideal.span {s} := hs
  have hsm : s ∈ (Q.ideal U).map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) := by
    rw [hs']; exact Ideal.mem_span_singleton_self s
  obtain ⟨⟨⟨a, ha⟩, m⟩, ham⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl (X.presheaf.stalk x)).1 hsm
  simp only at ham
  have hum : IsUnit (algebraMap Γ(X, U.1) (X.presheaf.stalk x) m) := IsLocalization.map_units _ m
  have hle : (Q.ideal U).map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) ≤
      Ideal.span {algebraMap Γ(X, U.1) (X.presheaf.stalk x) a} := by
    rw [hs', ← ham, Ideal.span_singleton_mul_right_unit hum]
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨g, hgM, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.TraceAndResidualIdeal.exists_mul_mem_span_of_map_le_span (O := X.presheaf.stalk x) P.primeCompl (Q.ideal U)
    a hle (IsNoetherian.noetherian _)
  have hxg : x ∈ X.basicOpen g := by
    rw [Scheme.mem_basicOpen X g x hxU]
    exact IsLocalization.map_units (X.presheaf.stalk x) (⟨g, hgM⟩ : P.primeCompl)
  have hu : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom g) := X.toRingedSpace.isUnit_res_basicOpen g
  set ρ := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom with hρ
  have hid : Q.ideal (X.affineBasicOpen g) = Ideal.span {ρ a} := by
    refine (Q.map_ideal_basicOpen U g).symm.trans ?_
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
      have := Ideal.mem_map_of_mem ρ (hg c hc)
      rwa [Ideal.map_span, Set.image_singleton] at this
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem ρ ha
  have : Nonempty (X.affineBasicOpen g).1 := ⟨⟨x, hxg⟩⟩
  refine ⟨X.affineBasicOpen g, ρ a, hxg, mem_nonZeroDivisors_of_ne_zero ?_, hid⟩
  intro h0
  apply ideal_ne_bot_of_ne_bot hQ (X.affineBasicOpen g) x hxg
  rw [hid, h0]
  exact Ideal.span_singleton_eq_bot.2 rfl

end LocallyPrincipalBlowupIdeal

theorem existsBlowupIsEffectiveCartier : ExistsBlowupIsEffectiveCartier.{u} := by
  intro X _ _ Q hQ
  have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf (Desingularization.Blowup.blowup.proj Q) Q := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj Q
  have hprop : IsProper (Desingularization.Blowup.blowup.proj Q) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  refine ⟨Desingularization.Blowup.blowup Q, Desingularization.Blowup.blowup.proj Q,
    (Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X _ _ Q hb (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BlowupBirational.support_ne_univ_of_ne_bot hQ)).1, hb,
    Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb, Desingularization.Blowup.quasiCompact_of_isBlowupAlongIdealSheaf hb, inferInstance, hb.1, ?_⟩
  intro U hU
  exact (hb.restrict U).isIso_of_isLocallyGeneratedByNonZeroDivisor
    (Desingularization.LogResolution.LocallyPrincipalBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_forall_mem U.ι fun x => LocallyPrincipalBlowupIdeal.exists_affineOpen_ideal_eq_span_of_isPrincipal hQ _ (hU _ x.2))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
