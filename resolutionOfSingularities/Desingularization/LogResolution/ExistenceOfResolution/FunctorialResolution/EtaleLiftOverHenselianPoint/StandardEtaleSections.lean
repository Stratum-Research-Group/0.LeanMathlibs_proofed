import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.HenselianSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.StandardEtaleSections
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.StandardEtaleSections
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.exists_standardEtale_section {L C K : Type u} [CommRing L] [CommRing C] [Field K] [Algebra L C] [Algebra.IsStandardEtale L C]
    (π₀ : L →+* K) (hloc : ∀ a, π₀ a ≠ 0 → IsUnit a)
    (hroot : ∀ f : L[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0)
    (β : C →+* K) (hβ : β.comp (algebraMap L C) = π₀) :
    ∃ σ : C →ₐ[L] L, π₀.comp σ.toRingHom = β := by
  have : Nontrivial L := π₀.domain_nontrivial
  let P : StandardEtalePresentation L C := Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  have hx := P.hasMap
  let Q : Ideal C := RingHom.ker β
  have : Q.IsPrime := RingHom.ker_isPrime β
  have hf0 : aeval P.x P.f ∈ Q := by rw [hx.1]; exact Q.zero_mem
  obtain ⟨r, hr, hxr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_root_sub_algebraMap_mem hroot Q P.x _ P.f P.monic_f rfl hf0
  have hβx : β P.x = π₀ r := by
    have h := (RingHom.mem_ker).1 hxr
    rw [map_sub, sub_eq_zero] at h
    rw [h, ← RingHom.comp_apply, hβ]
  have hev : ∀ q : L[X], β (aeval P.x q) = π₀ (q.eval r) := by
    intro q
    rw [aeval_def, Polynomial.hom_eval₂, hβ, hβx, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]
  have hg : IsUnit (P.g.eval r) := by
    apply hloc
    rw [← hev]
    exact (hx.2.map β).ne_zero
  have hmap : P.P.HasMap r := ⟨by simpa [aeval_def] using hr, by simpa [aeval_def] using hg⟩
  let σ : C →ₐ[L] L := (P.P.lift r hmap).comp P.equivRing.toAlgHom
  refine ⟨σ, ?_⟩
  let _ : Algebra L K := π₀.toAlgebra
  have hcomm : ∀ a, β (algebraMap L C a) = π₀ a := fun a => by rw [← hβ]; rfl
  let β' : C →ₐ[L] K := { β with commutes' := hcomm }
  let γ' : C →ₐ[L] K := (Algebra.ofId L K).comp σ
  have hσx : σ P.x = r := by
    show P.P.lift r hmap (P.equivRing P.x) = r
    rw [StandardEtalePresentation.equivRing_x, StandardEtalePair.lift_X]
  have he : γ' = β' := P.hom_ext (by
    show π₀ (σ P.x) = β P.x
    rw [hσx, hβx])
  ext c
  exact congrArg (fun φ : C →ₐ[L] K => φ c) he

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.exists_etale_lift {L T K : Type u} [CommRing L] [CommRing T] [Field K] (π₀ : L →+* K)
    (hloc : ∀ a, π₀ a ≠ 0 → IsUnit a)
    (hroot : ∀ f : L[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0)
    {V : Scheme.{u}} (c : Spec (CommRingCat.of T) ⟶ V) [Etale c] (ψ : Spec (CommRingCat.of L) ⟶ V)
    (ρ : T →+* K) (h : Spec.map (CommRingCat.ofHom ρ) ≫ c = Spec.map (CommRingCat.ofHom π₀) ≫ ψ) :
    ∃ η : T →+* L, Spec.map (CommRingCat.ofHom η) ≫ c = ψ ∧ π₀.comp η = ρ := by
  let b : Spec (CommRingCat.of K) ⟶ pullback ψ c :=
    pullback.lift (Spec.map (CommRingCat.ofHom π₀)) (Spec.map (CommRingCat.ofHom ρ)) h.symm
  let pt : Spec (CommRingCat.of K) := default
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, -⟩ :=
    (pullback ψ c).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (b.base pt)) isOpen_univ
  let Wo : (pullback ψ c).Opens := W
  have hW : IsAffineOpen Wo := hW
  have hr : Set.range b.base ⊆ Set.range Wo.ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim x pt]
    exact hzW
  let b' : Spec (CommRingCat.of K) ⟶ Wo.toScheme := IsOpenImmersion.lift Wo.ι b hr
  let B := Γ(pullback ψ c, Wo)
  let β₀ : B →+* K := (Spec.preimage (b' ≫ hW.isoSpec.hom)).hom
  have hb : Spec.map (CommRingCat.ofHom β₀) ≫ hW.fromSpec = b := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc,
      IsOpenImmersion.lift_fac]
  let φ : L →+* B := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnOpen (pullback.fst ψ c) Wo
  let _ : Algebra L B := φ.toAlgebra
  have : Algebra.Etale L B := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnOpen_etale (pullback.fst ψ c) hW
  have hβφ : β₀.comp φ = π₀ := by
    have e1 : b ≫ pullback.fst ψ c = Spec.map (CommRingCat.ofHom π₀) := pullback.lift_fst _ _ _
    rw [← hb, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.fromSpec_comp_eq_spec_structureMapOnOpen _ hW, ← Spec.map_comp] at e1
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e1)
  let Qp : PrimeSpectrum B := ⟨RingHom.ker β₀, RingHom.ker_isPrime β₀⟩
  have : Qp.asIdeal.IsPrime := Qp.2
  have : Algebra.IsEtaleAt L Qp.asIdeal := Algebra.FormallyEtale.comp L B _
  obtain ⟨f, hfQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := L) Qp.asIdeal
  let C := Localization.Away f
  have hfu : IsUnit (β₀ f) := isUnit_iff_ne_zero.2 hfQ
  let βC : C →+* K := IsLocalization.Away.lift f hfu
  have hβC0 : βC.comp (algebraMap B C) = β₀ := IsLocalization.Away.lift_comp f hfu
  have hβC : βC.comp (algebraMap L C) = π₀ := by
    rw [IsScalarTower.algebraMap_eq L B C, ← RingHom.comp_assoc, hβC0]
    exact hβφ
  obtain ⟨σ, hσ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.exists_standardEtale_section π₀ hloc hroot βC hβC
  let sec : Spec (CommRingCat.of L) ⟶ pullback ψ c :=
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ hW.fromSpec
  have hsec1 : sec ≫ pullback.fst ψ c = 𝟙 _ := by
    simp only [sec, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.fromSpec_comp_eq_spec_structureMapOnOpen (pullback.fst ψ c) hW, ← Spec.map_comp]
    rw [← Spec.map_id]
    congr 1
    ext a
    show σ (algebraMap B C (φ a)) = a
    have : algebraMap B C (φ a) = algebraMap L C a := (IsScalarTower.algebraMap_apply L B C a).symm
    rw [this, σ.commutes]; rfl
  have hres : Spec.map (CommRingCat.ofHom π₀) ≫ sec = b := by
    have e : (π₀.comp σ.toRingHom).comp (algebraMap B C) = β₀ := by rw [hσ, hβC0]
    calc Spec.map (CommRingCat.ofHom π₀) ≫ sec =
        Spec.map (CommRingCat.ofHom ((π₀.comp σ.toRingHom).comp (algebraMap B C))) ≫ hW.fromSpec := by
          simp only [sec, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      _ = b := by rw [e, hb]
  refine ⟨(Spec.preimage (sec ≫ pullback.snd ψ c)).hom, ?_, ?_⟩
  · rw [CommRingCat.ofHom_hom, Spec.map_preimage, Category.assoc, ← pullback.condition, ← Category.assoc, hsec1,
      Category.id_comp]
  · have e2 : Spec.map (CommRingCat.ofHom (π₀.comp (Spec.preimage (sec ≫ pullback.snd ψ c)).hom)) =
        Spec.map (CommRingCat.ofHom ρ) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, Spec.map_preimage, ← Category.assoc, hres]
      exact pullback.lift_snd _ _ _
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e2)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftOverHenselianPoint.StandardEtaleSections
