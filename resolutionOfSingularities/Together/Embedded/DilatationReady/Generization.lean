import Mathlib
import Desingularization.Statements
import Together.Embedded.PLeaves.IdealAt

open AlgebraicGeometry CategoryTheory Desingularization

universe u

namespace Together.Embedded

theorem DilatationReady.stalkMap_germ_appLE {M M₂ : Scheme.{u}} (π : M₂ ⟶ M) (U : M.Opens)
    (V : M₂.Opens) (hVU : V ≤ π ⁻¹ᵁ U) (w : M₂) (hw : w ∈ V) (a : Γ(M, U)) :
    π.stalkMap w (M.presheaf.germ U (π w) (hVU hw) a) =
      M₂.presheaf.germ V w hw (π.appLE U V hVU a) := by
  have h1 := Scheme.Hom.germ_stalkMap_apply π U w (hVU hw) a
  have h2 : M₂.presheaf.germ V w hw (π.appLE U V hVU a) =
      M₂.presheaf.germ (π ⁻¹ᵁ U) w (hVU hw) (π.app U a) := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  exact h1.trans h2.symm

theorem DilatationReady.regular_and_dim_le {M M₂ : Scheme.{u}} (π : M₂ ⟶ M)
    (Z : TopologicalSpace.Closeds M)
    (hiso : IsIso (π ∣_ (⟨(Z : Set M)ᶜ, Z.2.isOpen_compl⟩ : M.Opens))) (hreg : IsRegular M) (w : M₂)
    (s : M₂.presheaf.stalk w)
    (hs : idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) w = Ideal.span {s})
    (p : Ideal (M₂.presheaf.stalk w)) [p.IsPrime] (hsp : s ∉ p)
    (P : Ideal (M.presheaf.stalk (π w))) [P.IsPrime] (hP : P ≤ p.comap (π.stalkMap w).hom) :
    IsRegularLocalRing (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime P) ≤ ringKrullDim (Localization.AtPrime p) := by
  classical
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ :=
    M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π w)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, hVU'⟩ :=
    M₂.isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ π ⁻¹ᵁ U from hwU) (π ⁻¹ᵁ U).isOpen
  have hVU : V ≤ π ⁻¹ᵁ U := hVU'
  letI iw : Algebra Γ(M₂, V) (M₂.presheaf.stalk w) := M₂.presheaf.algebra_section_stalk ⟨w, hwV⟩
  haveI hlocw := hV.isLocalization_stalk ⟨w, hwV⟩
  let p' : Ideal Γ(M₂, V) := p.comap (algebraMap Γ(M₂, V) (M₂.presheaf.stalk w))
  haveI : p'.IsPrime := Ideal.comap_isPrime _ _
  let y : PrimeSpectrum Γ(M₂, V) := ⟨p', inferInstance⟩
  have hξV : hV.fromSpec y ∈ V := hV.range_fromSpec.subset ⟨y, rfl⟩

  set σ := (Scheme.IdealSheafData.vanishingIdeal Z).comap π with hσdef
  have hσ : idealAt σ w = (σ.ideal ⟨V, hV⟩).map (algebraMap Γ(M₂, V) (M₂.presheaf.stalk w)) :=
    idealAt_eq_map_germ σ ⟨V, hV⟩ w hwV
  have hexists : ∃ a ∈ σ.ideal ⟨V, hV⟩, a ∉ p' := by
    by_contra h
    push Not at h
    apply hsp
    have hsmem : s ∈ idealAt σ w := hs ▸ Ideal.mem_span_singleton_self s
    rw [hσ] at hsmem
    exact (Ideal.map_le_iff_le_comap.mpr h) hsmem
  obtain ⟨a, haσ, hap⟩ := hexists
  have hξnot : hV.fromSpec y ∉ (σ.support : Set M₂) := by
    rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hξV]
    intro hz
    refine (Scheme.mem_zeroLocus_iff _ _ _).mp hz a haσ ?_
    have hy : y ∈ PrimeSpectrum.basicOpen a := hap
    rw [← hV.fromSpec_preimage_basicOpen] at hy
    exact hy
  have hπξ : π (hV.fromSpec y) ∉ (Z : Set M) := by
    intro hz
    apply hξnot
    rw [hσdef, Scheme.IdealSheafData.support_comap]
    show π (hV.fromSpec y) ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set M)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hz

  have hstalkiso : IsIso (π.stalkMap (hV.fromSpec y)) := by
    let W : M.Opens := ⟨(Z : Set M)ᶜ, Z.2.isOpen_compl⟩
    have hξW : hV.fromSpec y ∈ π ⁻¹ᵁ W := hπξ
    haveI := hiso
    have h1 : (MorphismProperty.isomorphisms CommRingCat) ((π ∣_ W).stalkMap ⟨_, hξW⟩) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
    exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
      (morphismRestrictStalkMap π W ⟨_, hξW⟩)).mp h1

  letI iξ : Algebra Γ(M₂, V) (M₂.presheaf.stalk (hV.fromSpec y)) :=
    M₂.presheaf.algebra_section_stalk ⟨_, hξV⟩
  haveI hlocξ : IsLocalization.AtPrime (M₂.presheaf.stalk (hV.fromSpec y)) p' :=
    hV.isLocalization_stalk' y hξV
  haveI hlocp : IsLocalization.AtPrime (Localization.AtPrime p) p' :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (hV.primeIdealOf ⟨w, hwV⟩).asIdeal.primeCompl (Localization.AtPrime p) p
  let e1 : Localization.AtPrime p ≃+* M₂.presheaf.stalk (hV.fromSpec y) :=
    (IsLocalization.algEquiv p'.primeCompl (Localization.AtPrime p)
      (M₂.presheaf.stalk (hV.fromSpec y))).toRingEquiv
  let e2 : M.presheaf.stalk (π (hV.fromSpec y)) ≃+* M₂.presheaf.stalk (hV.fromSpec y) :=
    (asIso (π.stalkMap (hV.fromSpec y))).commRingCatIsoToRingEquiv
  haveI := hreg (π (hV.fromSpec y))
  refine ⟨IsRegularLocalRing.of_ringEquiv (e2.trans e1.symm), ?_⟩

  have hπξU : π (hV.fromSpec y) ∈ U := hVU hξV
  letI iU : Algebra Γ(M, U) (M.presheaf.stalk (π (hV.fromSpec y))) :=
    M.presheaf.algebra_section_stalk ⟨_, hπξU⟩
  haveI hlocπξ := hU.isLocalization_stalk ⟨_, hπξU⟩
  letI iUw : Algebra Γ(M, U) (M.presheaf.stalk (π w)) := M.presheaf.algebra_section_stalk ⟨_, hwU⟩
  haveI hlocπw := hU.isLocalization_stalk ⟨_, hwU⟩
  rw [← ringKrullDim_eq_of_ringEquiv (e2.trans e1.symm),
    IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf ⟨_, hπξU⟩).asIdeal
      (M.presheaf.stalk (π (hV.fromSpec y))),
    IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P),
    ← IsLocalization.height_under (hU.primeIdealOf ⟨_, hwU⟩).asIdeal.primeCompl P]
  have hprime : (hU.primeIdealOf ⟨_, hπξU⟩).asIdeal = p'.comap (π.appLE U V hVU).hom := by
    rw [← IsAffineOpen.comap_primeIdealOf_appLE (f := π) U hU V hV hVU hξV]
    have hV' : IsAffineOpen V := hV
    have hyeq : hV.primeIdealOf ⟨_, hξV⟩ = y :=
      hV'.fromSpec.isOpenEmbedding.injective (hV'.fromSpec_primeIdealOf ⟨_, hξV⟩)
    rw [hyeq]
    rfl
  rw [hprime]
  have hle : P.under Γ(M, U) ≤ p'.comap (π.appLE U V hVU).hom := by
    intro b hb
    have hb' := hP hb
    show (algebraMap Γ(M₂, V) (M₂.presheaf.stalk w)) (π.appLE U V hVU b) ∈ p
    have h3 : (π.stalkMap w).hom (algebraMap Γ(M, U) (M.presheaf.stalk (π w)) b) =
        (algebraMap Γ(M₂, V) (M₂.presheaf.stalk w)) (π.appLE U V hVU b) :=
      DilatationReady.stalkMap_germ_appLE π U V hVU w hwV b
    rw [← h3]
    exact hb'
  exact_mod_cast Ideal.height_mono hle

end Together.Embedded
