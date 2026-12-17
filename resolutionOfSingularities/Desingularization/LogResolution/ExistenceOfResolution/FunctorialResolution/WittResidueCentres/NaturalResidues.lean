import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.ResidueMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.SameCentreCongruence
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentExponentShift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.NaturalResidues

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.isUnit_of_residue_isUnit (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {x : WittVector p O} (h : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp x)) : IsUnit x := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm.isUnit_iff_isUnit_coeff_zero, ← WittVector.constantCoeff_apply]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials.isUnit_of_v_eq_one Vp ?_
  obtain ⟨y, hy⟩ := h.exists_right_inv
  obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
  have hm : WittVector.constantCoeff x * y' - 1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal Vp := by
    rw [← Ideal.Quotient.eq, map_mul, map_one]; exact hy
  have h1 : Vp.v (WittVector.constantCoeff x * y') = 1 := by
    refine le_antisymm (Vp.le_one _) ?_
    have e : (1 : O) = WittVector.constantCoeff x * y' - (WittVector.constantCoeff x * y' - 1) := by ring
    have h2 := Vp.v.map_sub (WittVector.constantCoeff x * y') (WittVector.constantCoeff x * y' - 1)
    rw [← e, Vp.v.map_one] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 hm)
  rw [Vp.v.map_mul] at h1
  refine le_antisymm (Vp.le_one _) ?_
  calc (1 : NNReal) = _ := h1.symm
    _ ≤ Vp.v (WittVector.constantCoeff x) * 1 := mul_le_mul_of_nonneg_left (Vp.le_one _) zero_le
    _ = _ := mul_one _

variable {n nB l : ℕ} {S : Type u} [CommRing S] {SB : Type u} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residue_natural (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ}
    {S₁ : Type u} [CommRing S₁] (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (j₁ : S →+* WittVector p O) (β : Fin nB → O)
    (hβ : ∀ b, Vp.v (β b) < 1) (J : S₁ →+* WittVector p O) (hJι : J.comp G.ι₁ = j₁)
    (hJb : ∀ b, J (G.bv b) = WittVector.teichmuller p (β b))
    (r₁ : S ⧸ Ideal.span {C.equation p} →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal Vp) (hr₁ : ∀ s, r₁ (Ideal.Quotient.mk _ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp (j₁ s)) (z : S₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp (J z) = r₁ (G.e (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z))) := by
  let θ₁ : S₁ →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal Vp := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp).comp J
  let θ₂ : S₁ →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal Vp := r₁.comp (G.e.comp ((algebraMap _
    (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g))).comp (Ideal.Quotient.mk (Ideal.span {G.FFn}))))
  have hb1 : ∀ b, θ₁ (G.bv b) = 0 := fun b => by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp (J (G.bv b)) = 0
    rw [hJb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap_teichmuller]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hβ b)
  have hb2 : ∀ b, θ₂ (G.bv b) = 0 := fun b => by
    show r₁ (G.e (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g))
      (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.bv b)))) = 0
    rw [G.he_b, map_zero]
  have hpoly : θ₁.comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) = θ₂.comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp (J (MvPolynomial.eval₂Hom G.ι₁ G.bv (MvPolynomial.C s))) =
        r₁ (G.e (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g))
          (Ideal.Quotient.mk (Ideal.span {G.FFn}) (MvPolynomial.eval₂Hom G.ι₁ G.bv (MvPolynomial.C s)))))
      rw [MvPolynomial.eval₂Hom_C, G.he_s, hr₁, ← RingHom.comp_apply J G.ι₁, hJι]
    · intro i
      show θ₁ (MvPolynomial.eval₂Hom G.ι₁ G.bv (MvPolynomial.X i)) = θ₂ (MvPolynomial.eval₂Hom G.ι₁ G.bv (MvPolynomial.X i))
      rw [MvPolynomial.eval₂Hom_X', hb1, hb2]
  have hker : ∀ (T : S₁) (θ : S₁ →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal Vp), (∀ b, θ (G.bv b) = 0) →
      Ideal.span (Set.range fun i => T * G.bv i) ≤ RingHom.ker θ := by
    intro T θ hθ
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_mul, hθ, mul_zero]
  obtain ⟨y, hy⟩ := G.c3 z
  have e1 : θ₁ z = θ₁ (MvPolynomial.eval₂Hom G.ι₁ G.bv y) := by
    rw [← sub_eq_zero, ← map_sub]; exact hker _ θ₁ hb1 hy
  have e2 : θ₂ z = θ₂ (MvPolynomial.eval₂Hom G.ι₁ G.bv y) := by
    rw [← sub_eq_zero, ← map_sub]; exact hker _ θ₂ hb2 hy
  show θ₁ z = θ₂ z
  rw [e1, e2, ← RingHom.comp_apply, hpoly, RingHom.comp_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.natural_localization_lift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ}
    {S₁ : Type u} [CommRing S₁] (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (j₁ : S →+* WittVector p O) (β : Fin nB → O)
    (hβ : ∀ b, Vp.v (β b) < 1) (J : S₁ →+* WittVector p O) (hJι : J.comp G.ι₁ = j₁)
    (hJb : ∀ b, J (G.bv b) = WittVector.teichmuller p (β b))
    (r₁ : S ⧸ Ideal.span {C.equation p} →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.valuationMaximalIdeal Vp) (hr₁ : ∀ s, r₁ (Ideal.Quotient.mk _ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp (j₁ s))
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (hJF : J G.FFn ∈ Ideal.span {ξ}) :
    ∃ L : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g) →+* WittVector p O ⧸ Ideal.span {ξ},
      (∀ z, L (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z)) = Ideal.Quotient.mk _ (J z)) ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMapQuotient Vp ξ hξ).comp L = r₁.comp G.e := by
  let Jb : S₁ ⧸ Ideal.span {G.FFn} →+* WittVector p O ⧸ Ideal.span {ξ} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp J) (fun a ha => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hJF, mul_zero])
  have hu : IsUnit (Jb (Ideal.Quotient.mk _ G.g)) := by
    have h1 : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residueMap Vp (J G.g)) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residue_natural Vp G j₁ β hβ J hJι hJb r₁ hr₁ G.g]
      exact ((IsLocalization.Away.algebraMap_isUnit _).map G.e).map r₁
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.isUnit_of_residue_isUnit Vp h1).map (Ideal.Quotient.mk _)
  refine ⟨IsLocalization.Away.lift _ hu, fun z => ?_, ?_⟩
  · rw [IsLocalization.Away.lift_eq]
    rfl
  · apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g))
    apply Ideal.Quotient.ringHom_ext
    ext z
    simp only [RingHom.comp_apply]
    rw [IsLocalization.Away.lift_eq, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.residue_natural Vp G j₁ β hβ J hJι hJb r₁ hr₁ z]
    rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.NaturalResidues
