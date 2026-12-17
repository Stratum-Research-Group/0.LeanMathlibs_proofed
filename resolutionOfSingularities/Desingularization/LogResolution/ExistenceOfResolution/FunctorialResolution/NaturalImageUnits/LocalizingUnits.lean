import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.LocalizingUnits

universe u w w'

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.isUnit_of_isUnit_mk_of_le_jacobson {R : Type*} [CommRing R] (I : Ideal R) (hI : I ≤ (⊥ : Ideal R).jacobson) (x : R)
    (h : IsUnit (Ideal.Quotient.mk I x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
  have hm : x * y' - 1 ∈ I := by
    rw [← Ideal.Quotient.eq]
    simpa using hy
  exact isUnit_of_mul_isUnit_left (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (hI hm))

variable {p : ℕ} [Fact p.Prime]
variable {n nB l N : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.isUnit_apply_localizingElement {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {S₁ : Type w} [CommRing S₁]
    (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) {R : Type*} [CommRing R] (I : Ideal R) (hI : I ≤ (⊥ : Ideal R).jacobson)
    (J : S₁ →+* R) (hp : ((p : ℕ) : R) ∈ I) (hx : J (G.ι₁ (∏ k, C.coord k ^ C.α k)) ∈ I) (hb : ∀ b, J (G.bv b) ∈ I) :
    IsUnit (J G.g) := by
  let κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C →+* R ⧸ I := Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp (J.comp G.ι₁)) (by
    intro a ha
    have : Ideal.span {((p : ℕ) : S), ∏ i, C.coord i ^ C.α i} ≤ RingHom.ker ((Ideal.Quotient.mk I).comp (J.comp G.ι₁)) := by
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_natCast]
        exact Ideal.Quotient.eq_zero_iff_mem.2 hp
      · show Ideal.Quotient.mk I (J (G.ι₁ _)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 hx
    exact this ha)
  let ev₀ : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) →+* R ⧸ I := MvPolynomial.eval₂Hom κ (fun _ => 0)
  have hev₀ : ev₀ = κ.comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ev₀]
    · intro i; simp [ev₀]
  have hh : IsUnit (ev₀ G.h₀) := by
    rw [hev₀, RingHom.comp_apply, G.h₀0, map_one]; exact isUnit_one
  let F : Localization.Away G.h₀ →+* R ⧸ I := IsLocalization.Away.lift G.h₀ hh
  let q₁ : S₁ →+* S₁ ⧸ Ideal.span {G.FFn} := Ideal.Quotient.mk _
  let q₂ := algebraMap (S₁ ⧸ Ideal.span {G.FFn}) (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g))
  let q₃ : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g) →+* _ := Ideal.Quotient.mk
    (Ideal.span {(algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) G.g))
        (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (∏ k, C.coord k ^ C.α k))))})
  let Gm : S₁ →+* R ⧸ I := F.comp (G.modπ.toRingHom.comp (q₃.comp (q₂.comp q₁)))
  have hGs : ∀ s, Gm (G.ι₁ s) = Ideal.Quotient.mk I (J (G.ι₁ s)) := by
    intro s
    have := G.hmod_s s
    simp only [Gm, q₁, q₂, q₃, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [this]
    simp only [F, IsLocalization.Away.lift_eq, ev₀, MvPolynomial.eval₂Hom_C]
    rfl
  have hGb : ∀ i, Gm (G.bv i) = 0 := by
    intro i
    have := G.hmod_b i
    simp only [Gm, q₁, q₂, q₃, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [this]
    simp [F, IsLocalization.Away.lift_eq, ev₀]
  have hE : Gm.comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) =
      ((Ideal.Quotient.mk I).comp J).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) := by
    apply MvPolynomial.ringHom_ext
    · intro s; simp [hGs]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hGb]
      exact (Ideal.Quotient.eq_zero_iff_mem.2 (hb i)).symm
  have hK : ∀ z ∈ Ideal.span (Set.range fun i => G.ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * G.bv i),
      Gm z = 0 ∧ Ideal.Quotient.mk I (J z) = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩
      refine ⟨by rw [map_mul, hGb, mul_zero], ?_⟩
      rw [map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (hb i), mul_zero]
    · simp
    · intro x y _ _ hx hy
      simp [hx.1, hy.1, hx.2, hy.2]
    · intro a x _ hx
      simp [smul_eq_mul, hx.1, hx.2]
  have hG : Gm = (Ideal.Quotient.mk I).comp J := by
    ext z
    obtain ⟨y, hy⟩ := G.c3 z
    obtain ⟨h1, h2⟩ := hK _ hy
    have e1 := congrArg (fun f => f y) hE
    simp only [RingHom.comp_apply] at e1
    rw [map_sub] at h1 h2
    rw [map_sub] at h2
    rw [sub_eq_zero] at h1 h2
    change Gm z = _
    rw [h1, e1]
    exact h2.symm
  have hu : IsUnit (Gm G.g) := by
    have : IsUnit (q₂ (q₁ G.g)) := IsLocalization.Away.algebraMap_isUnit _
    show IsUnit (F (G.modπ.toRingHom (q₃ (q₂ (q₁ G.g)))))
    exact ((this.map q₃).map G.modπ.toRingHom).map F
  rw [hG, RingHom.comp_apply] at hu
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.isUnit_of_isUnit_mk_of_le_jacobson I hI _ hu

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalImageUnits.LocalizingUnits
