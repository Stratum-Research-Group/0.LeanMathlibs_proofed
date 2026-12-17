import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.IsoLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase

variable {Y N : Scheme.{u}} (q : N ⟶ Y)

theorem idealSectionsComeFromBase_top_of_isIso [IsAffineHom q] (V : Y.affineOpens) (W : Y.Opens) (hW : IsIso (q ∣_ W))
    (hV : V.1 ≤ W) : IdealSectionsComeFromBase q ⊤ V := by
  intro y _
  have := isIso_app_of_le q W V.1 hV
  obtain ⟨x, hx⟩ := (asIso (q.app V.1)).commRingCatIsoToRingEquiv.surjective y
  exact ⟨x, hx⟩

theorem exists_mul_mem_range_of_not_nonIsoLocusIdeal_le [IsAffineHom q] (U : Y.affineOpens) :
    ∀ p : Ideal Γ(Y, U.1), p.IsPrime → ¬ (nonIsoLocusIdeal q).ideal U ≤ p → ∀ b : Γ(N, q ⁻¹ᵁ U.1),
      ∃ t ∉ p, ∃ a, (q.app U.1).hom t * b = (q.app U.1).hom a := by
  intro p hp hIp b
  let y : PrimeSpectrum Γ(Y, U.1) := ⟨p, hp⟩
  have hx : U.2.fromSpec y ∈ U.1 := by
    have h0 : U.2.fromSpec y ∈ Set.range U.2.fromSpec := Set.mem_range_self y
    rw [U.2.range_fromSpec] at h0
    exact h0
  have hxI : U.2.fromSpec y ∉ (nonIsoLocusIdeal q).support := by
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hx, Scheme.mem_zeroLocus_iff]
    obtain ⟨f, hfI, hfp⟩ := Set.not_subset.1 hIp
    intro h
    apply h f hfI
    show y ∈ U.2.fromSpec ⁻¹ᵁ Y.basicOpen f
    rw [U.2.fromSpec_preimage_basicOpen]
    exact hfp
  have hiso : U.2.fromSpec y ∈ isoLocus q := by
    by_contra h
    apply hxI
    rw [← SetLike.mem_coe, coe_support_nonIsoLocusIdeal]
    exact h
  obtain ⟨W, hxW, hW⟩ := hiso
  obtain ⟨f, hfW, hxf⟩ := U.2.exists_basicOpen_le (V := W) ⟨_, hxW⟩ hx
  have hfp : f ∉ p := by
    have h1 : y ∈ U.2.fromSpec ⁻¹ᵁ Y.basicOpen f := hxf
    rw [U.2.fromSpec_preimage_basicOpen] at h1
    exact h1
  have hV : IdealSectionsComeFromBase q ⊤ (Y.affineBasicOpen f) := idealSectionsComeFromBase_top_of_isIso q _ W hW hfW
  obtain ⟨m, x, hx'⟩ := exists_pow_mul_eq_app_of_idealSectionsComeFromBase q ⊤ U (Y.affineBasicOpen f) hV f 1
    (Scheme.basicOpen_of_isUnit _ isUnit_one).symm b (by simp)
  exact ⟨f ^ m, fun h => hfp (hp.mem_of_pow_mem m h), x, hx'.symm⟩

theorem exists_idealSectionsComeFromBase_pow_ge [IsFinite q] [IsNoetherian Y] (U : Y.affineOpens) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, IdealSectionsComeFromBase q (((nonIsoLocusIdeal q).comap q) ^ s) U := by
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨s₀, hs₀⟩ := exists_pow_map_subset_range_of_finite (q.app U.1).hom (q.finite_app U.1 U.2) ((nonIsoLocusIdeal q).ideal U)
    (exists_mul_mem_range_of_not_nonIsoLocusIdeal_le q U)
  refine ⟨s₀, fun s hs y hy => ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, ideal_comap_preimage_eq_map] at hy
  exact hs₀ y (Ideal.pow_le_pow_right hs hy)

theorem exists_pow_forall_idealSectionsComeFromBase [IsFinite q] [IsNoetherian Y] :
    ∃ s : ℕ, ∀ U : Y.affineOpens, IdealSectionsComeFromBase q (((nonIsoLocusIdeal q).comap q) ^ s) U := by
  choose s₀ hs₀ using fun U : Y.affineOpens => exists_idealSectionsComeFromBase_pow_ge q U
  have hcov : ∀ x : Y, ∃ U : Y.affineOpens, x ∈ U.1 := fun x => by
    have : x ∈ (⨆ U : Y.affineOpens, U.1) := by rw [iSup_affineOpens_eq_top Y]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 this
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : Y.affineOpens => (U.1 : Set Y))
    (fun U => U.1.isOpen) (fun x _ => Set.mem_iUnion.2 (hcov x))
  refine ⟨t.sup s₀, fun U => idealSectionsComeFromBase_of_local q _ U fun x _ => ?_⟩
  obtain ⟨V, hVt, hxV⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact ⟨V, hxV, hs₀ V _ (Finset.le_sup hVt)⟩

theorem app_injective_of_isReduced [IsReduced Y] (V : Y.Opens) (hVd : Dense (V : Set Y)) (hV : IsIso (q ∣_ V))
    (U : Y.Opens) : Function.Injective (q.app U).hom := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  apply eq_zero_of_basicOpen_eq_bot
  by_contra hne
  have hne' : (Y.basicOpen b : Set Y).Nonempty := by
    by_contra h
    exact hne (TopologicalSpace.Opens.ext (by simpa using Set.not_nonempty_iff_eq_empty.1 h))
  obtain ⟨y, hyb, hyV⟩ := hVd.inter_open_nonempty _ (Y.basicOpen b).2 hne'
  obtain ⟨x, hx⟩ := (q ∣_ V).surjective ⟨y, hyV⟩
  have hxy : q.base x.1 = y := by rw [← morphismRestrict_base_coe, hx]
  have hst : IsIso (q.stalkMap x.1) := BlowupCompIsBlowup.isIso_stalkMap_of_restrict q V x.1 x.2
  have hyU : y ∈ U := Y.basicOpen_le b hyb
  have hu : IsUnit (Y.presheaf.germ U y hyU b) := (Y.mem_basicOpen b y hyU).1 hyb
  subst hxy
  have h0 : q.stalkMap x.1 (Y.presheaf.germ U (q.base x.1) hyU b) = 0 := by
    rw [Scheme.Hom.germ_stalkMap_apply, hb, map_zero]
  have hinj := (ConcreteCategory.bijective_of_isIso (q.stalkMap x.1)).1
  have hz : Y.presheaf.germ U (q.base x.1) hyU b = 0 :=
    hinj (h0.trans (map_zero (q.stalkMap x.1).hom).symm)
  rw [hz] at hu
  exact not_isUnit_zero hu

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization
