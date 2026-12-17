import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.UnramifiedUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.eq_of_formallyUnramified_of_residue {X Y : Scheme.{u}} (f : X ⟶ Y) [FormallyUnramified f] [LocallyOfFiniteType f]
    (R : CommRingCat.{u}) [IsLocalRing R] (g₁ g₂ : Spec R ⟶ X) (hf : g₁ ≫ f = g₂ ≫ f)
    (hk : Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g₁ =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ g₂) : g₁ = g₂ := by
  set ι := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) with hι
  set G := pullback.lift g₁ g₂ hf with hG
  have hιG : ι ≫ G = (ι ≫ g₁) ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id, hk]
  have hr : Set.range G.base ⊆ Set.range (pullback.diagonal f).base := by
    rintro _ ⟨x, rfl⟩
    have hm : G (IsLocalRing.closedPoint R) ∈ (pullback.diagonal f).opensRange := by
      let pt : Spec (CommRingCat.of (IsLocalRing.ResidueField R)) := IsLocalRing.closedPoint _
      have hpt : ι pt = IsLocalRing.closedPoint R := IsLocalRing.PrimeSpectrum.comap_residue R pt
      have h1 : (ι ≫ G) pt = ((ι ≫ g₁) ≫ pullback.diagonal f) pt := by rw [hιG]
      simp only [Scheme.Hom.comp_apply] at h1
      refine ⟨g₁ (ι pt), ?_⟩
      rw [← h1, hpt]
    exact ((IsLocalRing.specializes_closedPoint x).map G.base.hom.continuous).mem_open
      (pullback.diagonal f).opensRange.isOpen hm
  have hfac := IsOpenImmersion.lift_fac (pullback.diagonal f) G hr
  have e₁ : g₁ = IsOpenImmersion.lift (pullback.diagonal f) G hr := by
    have := congrArg (· ≫ pullback.fst f f) hfac
    simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, G, pullback.lift_fst] at this
    exact this.symm
  have e₂ : g₂ = IsOpenImmersion.lift (pullback.diagonal f) G hr := by
    have := congrArg (· ≫ pullback.snd f f) hfac
    simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, G, pullback.lift_snd] at this
    exact this.symm
  rw [e₁, e₂]

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.sub_mem_span_of_isSamePoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j j' : χ.S →+* WittVector p O)
    (hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j' (χ.C.equation p))) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ χ j j') (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j') :
    ∀ s, j s - j' s ∈ Ideal.span {j (χ.C.equation p)} := by
  obtain ⟨h, hE⟩ := hP
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hξ'
  have := χ.et
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.eq_of_formallyUnramified_of_residue χ.c (CommRingCat.of (WittVector p O ⧸ Ideal.span {j' (χ.C.equation p)}))
    (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)))
    (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j'))) (by rw [Category.assoc]; exact hE) ?_
  · intro s
    rw [← Spec.map_comp, Spec.map_inj] at key
    have := congrArg (fun φ => φ.hom (Ideal.Quotient.mk _ s)) key
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Ideal.quotEquivOfEq_mk] at this
    rw [Ideal.Quotient.eq] at this
    rw [h]; exact this
  · simp only [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Ideal.quotEquivOfEq_mk]
    rw [← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff]
    intro hu
    obtain ⟨e, he⟩ := hu.exists_right_inv
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at he
    have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_of_mem_span Vp hξ' he
    have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp (j s - j' s) = 0 := by
      rw [map_sub, sub_eq_zero]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff Vp j j').1 hc s
    rw [map_sub, map_mul, hd, zero_mul, zero_sub, neg_eq_zero, map_one] at h0
    have h1 : (1 : O) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.valLtOneIdeal Vp := Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h0)
    have h2 : Vp.v 1 < 1 := h1
    rw [map_one] at h2
    exact lt_irrefl _ h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.UnramifiedUniqueness
