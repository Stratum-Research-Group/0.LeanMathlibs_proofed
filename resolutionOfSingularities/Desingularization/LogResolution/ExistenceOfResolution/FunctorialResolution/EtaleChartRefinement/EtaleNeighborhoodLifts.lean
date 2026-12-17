import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.StandardEtalePushout
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoodLift.PushoutDescent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoodLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.EtaleNeighborhoodLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.exists_etale_lift_of_etale_neighborhood (S : Type u) [CommRing S] (e : S) (P : Scheme.{u})
    (g : P ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {e}))) [Etale g] (q : P) :
    ∃ (S'' : Type u) (_ : CommRing S'') (_ : Algebra S S'') (_ : Algebra.Etale S S''),
    ∀ (e'' : S'') (qm : (S ⧸ Ideal.span {e}) →+* (S'' ⧸ Ideal.span {e''})), e'' = algebraMap S S'' e →
      qm.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp (algebraMap S S'') →
      ∃ h : Spec (CommRingCat.of (S'' ⧸ Ideal.span {e''})) ⟶ P,
        h ≫ g = Spec.map (CommRingCat.ofHom qm) ∧ q ∈ Set.range h.base ∧ IsOpenImmersion h := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hqW, -⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ q) isOpen_univ
  have hW' : IsAffineOpen W := hW
  let φ : Spec Γ(P, W) ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {e})) := hW'.fromSpec ≫ g
  let ψ0 := Spec.preimage φ
  have hE : RingHom.Etale ψ0.hom := by
    have : Etale φ := inferInstanceAs (Etale (hW'.fromSpec ≫ g))
    have : Etale (Spec.map ψ0) := by rw [Spec.map_preimage]; exact this
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  let := ψ0.hom.toAlgebra
  have : Algebra.Etale (S ⧸ Ideal.span {e}) Γ(P, W) := hE
  let Q := hW'.primeIdealOf ⟨q, hqW⟩
  have : Nontrivial Γ(P, W) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨Q⟩
  have : Nontrivial (S ⧸ Ideal.span {e}) := RingHom.domain_nontrivial ψ0.hom
  obtain ⟨s, hsQ, hstd⟩ :=
    Algebra.IsEtaleAt.exists_isStandardEtale (R := S ⧸ Ideal.span {e}) Q.asIdeal
  let Bs := Localization.Away s
  let : Algebra S Bs :=
    ((algebraMap (S ⧸ Ideal.span {e}) Bs).comp (algebraMap S (S ⧸ Ideal.span {e}))).toAlgebra
  have : IsScalarTower S (S ⧸ Ideal.span {e}) Bs := .of_algebraMap_eq' rfl
  obtain ⟨S'', _, _, ψ, hE'', hPO⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.exists_etale_pushout_of_standardEtale (A := S) (C := S ⧸ Ideal.span {e}) (B := Bs)
      Ideal.Quotient.mk_surjective
  refine ⟨S'', inferInstance, inferInstance, hE'', ?_⟩
  intro e'' qm he hq
  obtain ⟨d, hd, hdq⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoodLift.exists_descent_through_pushout e (algebraMap (S ⧸ Ideal.span {e}) Bs) ψ hPO e'' qm he hq
  have := hd
  let ι : Spec (.of Bs) ⟶ P :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(P, W) Bs)) ≫ hW'.fromSpec
  have hι : ι ≫ g = Spec.map (CommRingCat.ofHom (algebraMap (S ⧸ Ideal.span {e}) Bs)) := by
    have : CommRingCat.ofHom (algebraMap (S ⧸ Ideal.span {e}) Bs) =
        ψ0 ≫ CommRingCat.ofHom (algebraMap Γ(P, W) Bs) := by
      ext x; exact IsScalarTower.algebraMap_apply (S ⧸ Ideal.span {e}) Γ(P, W) Bs x
    rw [this, Spec.map_comp, Spec.map_preimage]
    simp only [ι, φ, Category.assoc]
  have hh : (Spec.map d ≫ ι) ≫ g = Spec.map (CommRingCat.ofHom qm) := by
    rw [Category.assoc, hι, ← Spec.map_comp, hdq]
  refine ⟨Spec.map d ≫ ι, hh, ?_, ?_⟩
  · have hQ : Q ∈ (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(P, W))) := hsQ
    rw [← PrimeSpectrum.localization_away_comap_range Bs s] at hQ
    obtain ⟨p, hp⟩ := hQ
    refine ⟨(inv (Spec.map d)) p, ?_⟩
    have hp' : (Spec.map (CommRingCat.ofHom (algebraMap Γ(P, W) Bs))) p = Q := hp
    have e1 : (Spec.map d ≫ ι) ((inv (Spec.map d)) p) = ι p := by
      show (inv (Spec.map d) ≫ Spec.map d ≫ ι) p = ι p
      rw [IsIso.inv_hom_id_assoc]
    have e2 : ι p =
        hW'.fromSpec ((Spec.map (CommRingCat.ofHom (algebraMap Γ(P, W) Bs))) p) := rfl
    show (Spec.map d ≫ ι) ((inv (Spec.map d)) p) = q
    rw [e1, e2, hp']
    exact hW'.fromSpec_primeIdealOf ⟨q, hqW⟩
  · have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(P, W) Bs))) :=
      IsOpenImmersion.of_isLocalization s
    infer_instance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.EtaleNeighborhoodLifts
