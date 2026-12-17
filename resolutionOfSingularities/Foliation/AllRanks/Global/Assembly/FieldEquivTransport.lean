import Foliation.AllRanks.Global.Assembly.TopLayerStatements
import Foliation.AllRanks.Global.Assembly.TangentTransferFromStalk
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts CompleteModels Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.AllRanks.Local.GoodLocus

universe u

namespace Foliation.AllRanks.Global.Assembly

section Basic

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')

def subalgebraTransport (R : Subalgebra k K) : Subalgebra k K' := R.map e.toAlgHom

theorem mem_subalgebraTransport {R : Subalgebra k K} {z : K'} : z ∈ subalgebraTransport e R ↔ e.symm z ∈ R := by
  unfold subalgebraTransport
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨_, h, by simp⟩

theorem coe_subalgebraTransport (R : Subalgebra k K) : (subalgebraTransport e R : Set K') = e '' R := by
  ext z
  rw [SetLike.mem_coe, mem_subalgebraTransport]
  constructor
  · intro h
    exact ⟨_, h, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

theorem subalgebraTransport_symm_subalgebraTransport (R : Subalgebra k K) : subalgebraTransport e.symm (subalgebraTransport e R) = R := by
  ext z
  simp [mem_subalgebraTransport]

theorem subalgebraTransport_subalgebraTransport_symm (R : Subalgebra k K') : subalgebraTransport e (subalgebraTransport e.symm R) = R := by
  ext z
  simp [mem_subalgebraTransport]

theorem algEquiv_symm_image_image (S : Set K) : e.symm '' (e '' S) = S := by
  rw [Set.image_image]
  simp

theorem algEquiv_image_symm_image (S : Set K') : e '' (e.symm '' S) = S := by
  rw [Set.image_image]
  simp

noncomputable def subalgebraTransportEquiv (R : Subalgebra k K) : R ≃ₐ[k] subalgebraTransport e R :=
  Subalgebra.equivMapOfInjective R e.toAlgHom e.injective

theorem subalgebraTransportEquiv_apply_coe (R : Subalgebra k K) (a : R) : ((subalgebraTransportEquiv e R a : subalgebraTransport e R) : K') = e a := rfl

theorem subalgebraTransportEquiv_symm_apply_coe (R : Subalgebra k K) (b : subalgebraTransport e R) : (((subalgebraTransportEquiv e R).symm b : R) : K) = e.symm b := by
  have h := subalgebraTransportEquiv_apply_coe e R ((subalgebraTransportEquiv e R).symm b)
  rw [AlgEquiv.apply_symm_apply] at h
  rw [h, AlgEquiv.symm_apply_apply]

def idealSheafTransport (π : IdealSheaf k K) : IdealSheaf k K' := fun R' => e '' π (subalgebraTransport e.symm R')

theorem idealSheafTransport_symm_idealSheafTransport (π : IdealSheaf k K) : idealSheafTransport e.symm (idealSheafTransport e π) = π := by
  funext R
  simp only [idealSheafTransport, AlgEquiv.symm_symm, subalgebraTransport_symm_subalgebraTransport]
  exact algEquiv_symm_image_image e _

theorem one_mem_idealSheafTransport_iff (π : IdealSheaf k K) (R : Subalgebra k K) : (1 : K') ∈ idealSheafTransport e π (subalgebraTransport e R) ↔ (1 : K) ∈ π R := by
  simp only [idealSheafTransport, subalgebraTransport_symm_subalgebraTransport]
  constructor
  · rintro ⟨z, hz, h1⟩
    have : z = 1 := e.injective (by rw [h1, map_one])
    rwa [this] at hz
  · intro h
    exact ⟨1, h, map_one e⟩

theorem isNonunitIn_algEquiv_image_iff (S : Set K) (z : K) : IsNonunitIn (e '' S) (e z) ↔ IsNonunitIn S z := by
  unfold IsNonunitIn
  rw [← map_inv₀, e.injective.mem_set_image, map_eq_zero_iff _ e.injective]

theorem ringDominates_algEquiv_image_iff (S T : Set K) : RingDominates (e '' S) (e '' T) ↔ RingDominates S T := by
  unfold RingDominates
  rw [Set.image_subset_image_iff e.injective]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z hz => ?_⟩
    have := h2 (e z) ⟨z, hz, rfl⟩
    rwa [isNonunitIn_algEquiv_image_iff, isNonunitIn_algEquiv_image_iff] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [isNonunitIn_algEquiv_image_iff, isNonunitIn_algEquiv_image_iff]
    exact h2 z hz

theorem algEquiv_image_locSet_comap (A : Subalgebra k K) (A' : Subalgebra k K') (ρ : A ≃ₐ[k] A')
    (hρ : ∀ a, (ρ a : K') = e a) (P' : Ideal A') :
    e '' localizationSet k A (P'.comap (ρ : A →+* A')) = localizationSet k A' P' := by
  have hρs : ∀ b, ((ρ.symm b : A) : K) = e.symm b := by
    intro b
    have h := hρ (ρ.symm b)
    rw [AlgEquiv.apply_symm_apply] at h
    rw [h]
    simp
  ext z
  constructor
  · rintro ⟨_, ⟨a, b, hb, rfl⟩, rfl⟩
    refine ⟨ρ a, ρ b, hb, ?_⟩
    rw [map_div₀, hρ, hρ]
  · rintro ⟨a', b', hb', rfl⟩
    refine ⟨(ρ.symm a' : K) / (ρ.symm b' : K), ⟨ρ.symm a', ρ.symm b', ?_, rfl⟩, ?_⟩
    · show ρ (ρ.symm b') ∉ P'
      rwa [AlgEquiv.apply_symm_apply]
    · rw [map_div₀, hρs, hρs]
      simp

theorem exists_prime_algEquiv_image_locSet (A : Subalgebra k K) (A' : Subalgebra k K') (hA : subalgebraTransport e A = A') (P : Ideal A)
    (hP : P.IsPrime) : ∃ P' : Ideal A', P'.IsPrime ∧ e '' localizationSet k A P = localizationSet k A' P' := by
  subst hA
  refine ⟨P.comap ((subalgebraTransportEquiv e A).symm : subalgebraTransport e A →+* A), Ideal.comap_isPrime _ _, ?_⟩
  have h := algEquiv_image_locSet_comap e A (subalgebraTransport e A) (subalgebraTransportEquiv e A) (subalgebraTransportEquiv_apply_coe e A) (P.comap ((subalgebraTransportEquiv e A).symm : subalgebraTransport e A →+* A))
  rw [Ideal.comap_comap] at h
  have h2 : ((subalgebraTransportEquiv e A).symm : subalgebraTransport e A →+* A).comp (subalgebraTransportEquiv e A : A →+* subalgebraTransport e A) = RingHom.id A := by
    ext a
    simp
  rw [h2, Ideal.comap_id] at h
  exact h

theorem isLocalRingOfModel_subalgebraTransport_iff {s : ℕ} (AX : Fin s → Subalgebra k K) (R : Subalgebra k K) :
    IsLocalRingOfModel k (fun j => subalgebraTransport e (AX j)) (subalgebraTransport e R) ↔ IsLocalRingOfModel k AX R := by
  constructor
  · rintro ⟨j, P', hP', hR'⟩
    obtain ⟨P, hP, h⟩ := exists_prime_algEquiv_image_locSet e.symm (subalgebraTransport e (AX j)) (AX j) (subalgebraTransport_symm_subalgebraTransport e _) P' hP'
    refine ⟨j, P, hP, ?_⟩
    rw [← h, ← hR', coe_subalgebraTransport, algEquiv_symm_image_image]
  · rintro ⟨j, P, hP, hR⟩
    obtain ⟨P', hP', h⟩ := exists_prime_algEquiv_image_locSet e (AX j) (subalgebraTransport e (AX j)) rfl P hP
    exact ⟨j, P', hP', by rw [coe_subalgebraTransport, hR, h]⟩

theorem isLocalRingOfModel_subalgebraTransport_iff_symm {s : ℕ} (AX : Fin s → Subalgebra k K) (R' : Subalgebra k K') :
    IsLocalRingOfModel k (fun j => subalgebraTransport e (AX j)) R' ↔ IsLocalRingOfModel k AX (subalgebraTransport e.symm R') := by
  conv_lhs => rw [← subalgebraTransport_subalgebraTransport_symm e R']
  exact isLocalRingOfModel_subalgebraTransport_iff e AX _

theorem isValuationRingOver_comap_algEquiv (V : ValuationSubring K') (hV : IsValuationRingOver k V) :
    IsValuationRingOver k (V.comap (e : K →+* K')) := by
  intro c
  show e (algebraMap k K c) ∈ V
  rw [AlgEquiv.commutes]
  exact hV c

theorem algEquiv_image_valuationSubring_comap (V : ValuationSubring K') : e '' ((V.comap (e : K →+* K') : ValuationSubring K) : Set K) =
    (V : Set K') := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨e.symm z, by show e (e.symm z) ∈ V; simpa using hz, by simp⟩

theorem isCompleteModel_subalgebraTransport {s : ℕ} (AX : Fin s → Subalgebra k K) (h : IsCompleteModel k AX) :
    IsCompleteModel k (fun j => subalgebraTransport e (AX j)) := by
  obtain ⟨⟨hs, hfg⟩, hsep, hcpl⟩ := h
  refine ⟨⟨hs, fun j => ⟨(hfg j).1.map _, fun x => ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, hx⟩ := (hfg j).2 (e.symm x)
    refine ⟨e a, (mem_subalgebraTransport e).2 (by simpa using ha), e b, (mem_subalgebraTransport e).2 (by simpa using hb),
      by simpa using hb0, ?_⟩
    rw [← map_div₀, ← hx]
    simp
  · intro V hV R₁ R₂ h₁ h₂ hd₁ hd₂
    have hV' := isValuationRingOver_comap_algEquiv e V hV
    have e₁ := (isLocalRingOfModel_subalgebraTransport_iff_symm e AX R₁).1 h₁
    have e₂ := (isLocalRingOfModel_subalgebraTransport_iff_symm e AX R₂).1 h₂
    have hd : ∀ R : Subalgebra k K', RingDominates (R : Set K') (V : Set K') →
        RingDominates ((subalgebraTransport e.symm R : Subalgebra k K) : Set K) ((V.comap (e : K →+* K') : ValuationSubring K) : Set K) := by
      intro R hR
      rw [← ringDominates_algEquiv_image_iff e, algEquiv_image_valuationSubring_comap, ← coe_subalgebraTransport, subalgebraTransport_subalgebraTransport_symm]
      exact hR
    have := hsep _ hV' _ _ e₁ e₂ (hd _ hd₁) (hd _ hd₂)
    rw [← subalgebraTransport_subalgebraTransport_symm e R₁, ← subalgebraTransport_subalgebraTransport_symm e R₂, this]
  · intro V hV
    obtain ⟨R, hR, hd⟩ := hcpl _ (isValuationRingOver_comap_algEquiv e V hV)
    refine ⟨subalgebraTransport e R, (isLocalRingOfModel_subalgebraTransport_iff e AX R).2 hR, ?_⟩
    rw [coe_subalgebraTransport, ← algEquiv_image_valuationSubring_comap e V, ringDominates_algEquiv_image_iff]
    exact hd

theorem modelDominates_subalgebraTransport {s t : ℕ} (A : Fin s → Subalgebra k K) (AX : Fin t → Subalgebra k K)
    (h : ModelDominates k A AX) : ModelDominates k (fun j => subalgebraTransport e (A j)) (fun j => subalgebraTransport e (AX j)) := by
  intro R' hR'
  obtain ⟨R, hR, hd⟩ := h _ ((isLocalRingOfModel_subalgebraTransport_iff_symm e A R').1 hR')
  refine ⟨subalgebraTransport e R, (isLocalRingOfModel_subalgebraTransport_iff e AX R).2 hR, ?_⟩
  rw [coe_subalgebraTransport, ← subalgebraTransport_subalgebraTransport_symm e R', coe_subalgebraTransport (R := subalgebraTransport e.symm R'), ringDominates_algEquiv_image_iff]
  exact hd

theorem isSmoothModel_subalgebraTransport {s : ℕ} (AX : Fin s → Subalgebra k K) (h : IsSmoothModel k AX) :
    IsSmoothModel k (fun j => subalgebraTransport e (AX j)) := by
  intro R' hR'
  have hR := h _ ((isLocalRingOfModel_subalgebraTransport_iff_symm e AX R').1 hR')
  have e1 := (subalgebraTransportEquiv e (subalgebraTransport e.symm R')).toRingEquiv.trans (Subalgebra.equivOfEq _ _ (subalgebraTransport_subalgebraTransport_symm e R')).toRingEquiv
  exact IsRegularLocalRing.of_ringEquiv e1

theorem isIsoOffVanishingLocus_subalgebraTransport (π : IdealSheaf k K) {s t : ℕ} (A2 : Fin s → Subalgebra k K) (AX : Fin t → Subalgebra k K)
    (h : IsIsoOffVanishingLocus π A2 AX) :
    IsIsoOffVanishingLocus (idealSheafTransport e π) (fun j => subalgebraTransport e (A2 j)) (fun j => subalgebraTransport e (AX j)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun O hO h1O => ?_, fun O' O hO' hO h1O hd => ?_⟩
  · have h1' : (1 : K) ∈ π (subalgebraTransport e.symm O) := by
      rw [← one_mem_idealSheafTransport_iff e π, subalgebraTransport_subalgebraTransport_symm]
      exact h1O
    have := h1 _ ((isLocalRingOfModel_subalgebraTransport_iff_symm e AX O).1 hO) h1'
    rw [isLocalRingOfModel_subalgebraTransport_iff_symm]
    exact this
  · have hO0 := (isLocalRingOfModel_subalgebraTransport_iff_symm e AX O).1 hO
    have hO0' := (isLocalRingOfModel_subalgebraTransport_iff_symm e A2 O').1 hO'
    have h1' : (1 : K) ∈ π (subalgebraTransport e.symm O) := by
      rw [← one_mem_idealSheafTransport_iff e π, subalgebraTransport_subalgebraTransport_symm]
      exact h1O
    have hd' : RingDominates ((subalgebraTransport e.symm O : Subalgebra k K) : Set K) ((subalgebraTransport e.symm O' : Subalgebra k K) : Set K) := by
      rw [← ringDominates_algEquiv_image_iff e, ← coe_subalgebraTransport, ← coe_subalgebraTransport, subalgebraTransport_subalgebraTransport_symm, subalgebraTransport_subalgebraTransport_symm]
      exact hd
    have := h2 _ _ hO0' hO0 h1' hd'
    rw [← subalgebraTransport_subalgebraTransport_symm e O', this, subalgebraTransport_subalgebraTransport_symm]

end Basic

section Fol

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')

noncomputable def derivationConjSemilinear : Derivation k K K →ₛₗ[(e.toRingEquiv : K →+* K')] Derivation k K' K' where
  toFun := Local.GoodLocus.conjDerivation e
  map_add' := conjDerivation_add e
  map_smul' := conjDerivation_smul e

noncomputable def foliationTransport (F : Submodule K (Derivation k K K)) : Submodule K' (Derivation k K' K') :=
  F.map (derivationConjSemilinear e)

theorem conjDerivation_mem_foliationTransport {F : Submodule K (Derivation k K K)} {D : Derivation k K K} (hD : D ∈ F) :
    Local.GoodLocus.conjDerivation e D ∈ foliationTransport e F :=
  ⟨D, hD, rfl⟩

theorem mem_foliationTransport {F : Submodule K (Derivation k K K)} {D' : Derivation k K' K'} :
    D' ∈ foliationTransport e F ↔ ∃ D ∈ F, Local.GoodLocus.conjDerivation e D = D' :=
  Submodule.mem_map

theorem conjDerivation_lie (D D' : Derivation k K K) : Local.GoodLocus.conjDerivation e ⁅D, D'⁆ = ⁅Local.GoodLocus.conjDerivation e D, Local.GoodLocus.conjDerivation e D'⁆ := by
  ext a
  simp [Derivation.commutator_apply, Local.GoodLocus.conjDerivation_apply]

theorem foliationTransport_lie_mem (F : Submodule K (Derivation k K K)) (hF : ∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) :
    ∀ D ∈ foliationTransport e F, ∀ D' ∈ foliationTransport e F, ⁅D, D'⁆ ∈ foliationTransport e F := by
  rintro _ ⟨D, hD, rfl⟩ _ ⟨D', hD', rfl⟩
  show ⁅Local.GoodLocus.conjDerivation e D, Local.GoodLocus.conjDerivation e D'⁆ ∈ foliationTransport e F
  rw [← conjDerivation_lie]
  exact conjDerivation_mem_foliationTransport e (hF D hD D' hD')

theorem finrank_foliationTransport (F : Submodule K (Derivation k K K)) :
    Module.finrank K' (foliationTransport e F) = Module.finrank K F := by
  let j : F ≃+ foliationTransport e F :=
    { toFun := fun D => ⟨Local.GoodLocus.conjDerivation e D.1, conjDerivation_mem_foliationTransport e D.2⟩
      invFun := fun D' => ⟨Local.GoodLocus.conjDerivation e.symm D'.1, by
        obtain ⟨D, hD, h⟩ := (mem_foliationTransport e).1 D'.2
        rw [← h, conjDerivation_symm_conjDerivation]
        exact hD⟩
      left_inv := fun D => Subtype.ext (conjDerivation_symm_conjDerivation e D.1)
      right_inv := fun D' => Subtype.ext (by
        have := conjDerivation_symm_conjDerivation e.symm D'.1
        simpa using this)
      map_add' := fun D D' => Subtype.ext (conjDerivation_add e _ _) }
  have h := rank_eq_of_equiv_equiv (R := K) (R' := K') (M := F) (M₁ := foliationTransport e F) e j e.bijective
    (fun r m => Subtype.ext (conjDerivation_smul e r m.1))
  unfold Module.finrank
  rw [h]

theorem ggAtK_foliationTransport (F : Submodule K (Derivation k K K)) (R : Subalgebra k K) (h : IsFreeStronglyGoodAtSubring F R) :
    IsFreeStronglyGoodAtSubring (foliationTransport e F) (subalgebraTransport e R) := by
  obtain ⟨hloc, hfr, hfi, hsg⟩ := h
  let φ := subalgebraTransportEquiv e R
  haveI : IsLocalRing (subalgebraTransport e R) := IsLocalRing.of_surjective' (φ : R →+* subalgebraTransport e R) φ.surjective
  have h1 : ∀ δ ∈ foliationTangentSubmodule F R, Local.GoodLocus.conjDerivation φ δ ∈ foliationTangentSubmodule (foliationTransport e F) (subalgebraTransport e R) := by
    rintro δ ⟨D, hD, hδ⟩
    refine ⟨Local.GoodLocus.conjDerivation e D, conjDerivation_mem_foliationTransport e hD, fun a => ?_⟩
    obtain ⟨b, rfl⟩ := φ.surjective a
    rw [conjDerivation_apply_map, subalgebraTransportEquiv_apply_coe, subalgebraTransportEquiv_apply_coe, hδ b, conjDerivation_apply_map]
  have h2 : ∀ δ' ∈ foliationTangentSubmodule (foliationTransport e F) (subalgebraTransport e R), Local.GoodLocus.conjDerivation φ.symm δ' ∈ foliationTangentSubmodule F R := by
    rintro δ' ⟨D', hD', hδ'⟩
    obtain ⟨D, hD, rfl⟩ := (mem_foliationTransport e).1 hD'
    refine ⟨D, hD, fun b => ?_⟩
    rw [Local.GoodLocus.conjDerivation_apply, AlgEquiv.symm_symm, subalgebraTransportEquiv_symm_apply_coe, hδ' (φ b), subalgebraTransportEquiv_apply_coe, conjDerivation_apply_map,
      AlgEquiv.symm_apply_apply]
  exact ⟨inferInstance, (free_finite_of_conjDerivation φ h1 h2).1 hfr, (free_finite_of_conjDerivation φ h1 h2).2 hfi,
    isStronglyGood_of_conjDerivation φ h1 h2 hsg⟩

theorem isChart_subalgebraTransport (A : Subalgebra k K) (h : IsAffineChart A) : IsAffineChart (subalgebraTransport e A) := by
  obtain ⟨hfg, hfr, hic⟩ := h
  refine ⟨hfg.map _, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, hx⟩ := hfr (e.symm x)
    refine ⟨e a, (mem_subalgebraTransport e).2 (by simpa using ha), e b, (mem_subalgebraTransport e).2 (by simpa using hb),
      by simpa using hb0, ?_⟩
    rw [← map_div₀, ← hx]
    simp
  · have hx' : _root_.IsIntegral A (e.symm x) := by
      refine IsIntegral.map_of_comp_eq (((subalgebraTransportEquiv e A).symm : subalgebraTransport e A ≃ₐ[k] A) : subalgebraTransport e A →+* A)
        (e.symm : K' →+* K) ?_ hx
      ext b
      show ((((subalgebraTransportEquiv e A).symm b : A)) : K) = e.symm (b : K')
      exact subalgebraTransportEquiv_symm_apply_coe e A b
    exact (mem_subalgebraTransport e).2 (hic _ hx')

theorem mem_spec_iff_exists_prime_locSet (A R : Subalgebra k K) :
    R ∈ spec A ↔ ∃ P : Ideal A, P.IsPrime ∧ (R : Set K) = localizationSet k A P := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (localizationSet_eq_localizationAt hp).symm⟩
  · rintro ⟨P, hP, h⟩
    exact ⟨P, hP, SetLike.coe_injective (h.trans (localizationSet_eq_localizationAt hP))⟩

theorem subalgebraTransport_mem_spec_iff (A R : Subalgebra k K) : subalgebraTransport e R ∈ spec (subalgebraTransport e A) ↔ R ∈ spec A := by
  rw [mem_spec_iff_exists_prime_locSet, mem_spec_iff_exists_prime_locSet]
  constructor
  · rintro ⟨P', hP', hR'⟩
    obtain ⟨P, hP, h⟩ := exists_prime_algEquiv_image_locSet e.symm (subalgebraTransport e A) A (subalgebraTransport_symm_subalgebraTransport e _) P' hP'
    refine ⟨P, hP, ?_⟩
    rw [← h, ← hR', coe_subalgebraTransport, algEquiv_symm_image_image]
  · rintro ⟨P, hP, hR⟩
    obtain ⟨P', hP', h⟩ := exists_prime_algEquiv_image_locSet e A (subalgebraTransport e A) rfl P hP
    exact ⟨P', hP', by rw [coe_subalgebraTransport, hR, h]⟩

theorem algEquiv_image_spanIn (R : Subalgebra k K) (S : Set K) : e '' spanIn R S = spanIn (subalgebraTransport e R) (e '' S) := by
  have hsm : ∀ (r : R) (x : K), e (r • x) = (subalgebraTransportEquiv e R r) • e x := by
    intro r x
    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul, subalgebraTransportEquiv_apply_coe]
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    change z ∈ Submodule.span R S at hz
    change e z ∈ Submodule.span (subalgebraTransport e R) (e '' S)
    induction hz using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [hsm]; exact Submodule.smul_mem _ _ hx
  · intro hz
    change z ∈ Submodule.span (subalgebraTransport e R) (e '' S) at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, Submodule.subset_span hy, rfl⟩
    | zero => exact ⟨0, zero_mem (Submodule.span R S), map_zero e⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, map_add e a b⟩
    | smul r x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨(subalgebraTransportEquiv e R).symm r • a, Submodule.smul_mem _ _ ha, ?_⟩
      rw [hsm, AlgEquiv.apply_symm_apply]

theorem isCoherentIdeal_idealSheafTransport {s : ℕ} (AX : Fin s → Subalgebra k K) (π : IdealSheaf k K) (h : IsCoherentIdeal (spaceOfAffineCharts AX) π) :
    IsCoherentIdeal (spaceOfAffineCharts (fun j => subalgebraTransport e (AX j))) (idealSheafTransport e π) := by
  intro A' hA' hsub
  have hA : IsAffineChart (subalgebraTransport e.symm A') := isChart_subalgebraTransport e.symm A' hA'
  have hsubA : spec (subalgebraTransport e.symm A') ⊆ spaceOfAffineCharts AX := by
    intro R hR
    have h1 : subalgebraTransport e R ∈ spec A' := by
      rw [← subalgebraTransport_subalgebraTransport_symm e A']
      exact (subalgebraTransport_mem_spec_iff e (subalgebraTransport e.symm A') R).2 hR
    exact (isLocalRingOfModel_subalgebraTransport_iff e AX R).1 (hsub h1)
  obtain ⟨S, hSf, hSA, ⟨f, hfS, hf0⟩, hJ⟩ := h _ hA hsubA
  refine ⟨e '' S, hSf.image _, ?_, ⟨e f, ⟨f, hfS, rfl⟩, by simpa using hf0⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have := (mem_subalgebraTransport e.symm).1 (hSA hx)
    simpa using this
  · intro R' hR'
    have hR : subalgebraTransport e.symm R' ∈ spec (subalgebraTransport e.symm A') := (subalgebraTransport_mem_spec_iff e.symm A' R').2 hR'
    show e '' π (subalgebraTransport e.symm R') = spanIn R' (e '' S)
    rw [hJ _ hR, algEquiv_image_spanIn, subalgebraTransport_subalgebraTransport_symm]

theorem ggAtK_foliationTransport_of_one_mem_idealSheafTransport {s : ℕ} (AX : Fin s → Subalgebra k K) (π : IdealSheaf k K) (F : Submodule K (Derivation k K K))
    (h : ∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) :
    ∀ R' ∈ spaceOfAffineCharts (fun j => subalgebraTransport e (AX j)), (1 : K') ∈ idealSheafTransport e π R' → IsFreeStronglyGoodAtSubring (foliationTransport e F) R' := by
  intro R' hR' h1
  rw [← subalgebraTransport_subalgebraTransport_symm e R'] at h1 ⊢
  rw [one_mem_idealSheafTransport_iff] at h1
  exact ggAtK_foliationTransport e F _ (h _ ((isLocalRingOfModel_subalgebraTransport_iff_symm e AX R').1 hR') h1)

variable {L : Type u} [Field L] [Algebra k L]

theorem derivationBaseChangeSpan_comp_algEquiv (κ' : K' →+* L) (F : Submodule K (Derivation k K K)) :
    derivationBaseChangeSpan (κ'.comp (e : K →+* K')) F = derivationBaseChangeSpan κ' (foliationTransport e F) := by
  unfold derivationBaseChangeSpan
  congr 1
  ext Dt
  constructor
  · rintro ⟨D, hD, h⟩
    refine ⟨Local.GoodLocus.conjDerivation e D, conjDerivation_mem_foliationTransport e hD, fun a' => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective a'
    rw [conjDerivation_apply_map]
    exact h a
  · rintro ⟨D', hD', h⟩
    obtain ⟨D, hD, rfl⟩ := (mem_foliationTransport e).1 hD'
    refine ⟨D, hD, fun a => ?_⟩
    have := h (e a)
    rw [conjDerivation_apply_map] at this
    exact this

theorem logFoliationOnChart_comp_algEquiv {B : Type u} [CommRing B] [Algebra k B] [Algebra B L] (κ' : K' →+* L)
    (F : Submodule K (Derivation k K K)) {r : ℕ} (x : Fin r → B) :
    logFoliationOnChart (κ'.comp (e : K →+* K')) F x = logFoliationOnChart κ' (foliationTransport e F) x := by
  unfold logFoliationOnChart
  congr 1
  ext θ
  show (∃ η ∈ derivationBaseChangeSpan _ F, _) ↔ (∃ η ∈ derivationBaseChangeSpan _ (foliationTransport e F), _)
  rw [derivationBaseChangeSpan_comp_algEquiv]

end Fol

end Foliation.AllRanks.Global.Assembly
