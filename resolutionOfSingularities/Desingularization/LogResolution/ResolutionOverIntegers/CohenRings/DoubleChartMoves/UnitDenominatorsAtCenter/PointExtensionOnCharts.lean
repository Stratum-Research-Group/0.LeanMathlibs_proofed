import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.LinkedChartReduction
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointExtensionOnCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isPoint_comp_of_comp_eq {n r' nB : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (τL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LocalTranslation p C r' nB) {E : Type u}
    [CommRing E] (g : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorsorCoordRing p C r' →+* E) (τ : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.ZeroSectionNbhdMap E nB) (prh : Localization.Away τL.h →+* Localization.Away τ.h)
    (hprh : prh.comp (algebraMap (MvPolynomial (Fin nB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorsorCoordRing p C r')) (Localization.Away τL.h)) =
      (algebraMap (MvPolynomial (Fin nB) E) (Localization.Away τ.h)).comp (MvPolynomial.map g))
    {W : Type u} [CommRing W] (s : E →+* W) (sb : Localization.Away τ.h →+* W) (hsb : sb.comp τ.baseMap = s) {ϖ : O}
    (ψ : W →+* O ⧸ Ideal.span {ϖ}) (β : Fin nB → O) (hbv : ∀ c, ψ (sb (τ.fiberCoord c)) = Ideal.Quotient.mk _ (β c)) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMovePoint τL (ψ.comp (s.comp g)) β (ψ.comp (sb.comp prh)) := by
  refine ⟨fun e => ?_, fun c => ?_⟩
  · have h := RingHom.congr_fun hprh (MvPolynomial.C e)
    rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C] at h
    rw [RingHom.comp_apply, RingHom.comp_apply, h, ← hsb]
    rfl
  · have h := RingHom.congr_fun hprh (MvPolynomial.X c)
    rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X] at h
    rw [RingHom.comp_apply, RingHom.comp_apply, h]
    exact hbv c

theorem ringHom_comp_comp_eq_of_comp_eq {A E L1 L2 W Q : Type u} [CommRing A] [CommRing E] [CommRing L1] [CommRing L2] [CommRing W]
    [CommRing Q] (ψ : W →+* Q) (sb : L2 →+* W) (prh : L1 →+* L2) (t1 : A →+* L1) (t2 : E →+* L2) (g : A →+* E)
    (hτ : ∀ e, t2 (g e) = prh (t1 e)) : (ψ.comp (sb.comp prh)).comp t1 = ψ.comp ((sb.comp t2).comp g) :=
  RingHom.ext fun e => (congrArg (fun y => ψ (sb y)) (hτ e)).symm

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

noncomputable def logCoordEquivMatchedSet (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : {i // i ∈ L.tauData.c.C.xs} ≃ {k // k ∈ L.doubleChart.P.I} :=
  (Equiv.subtypeEquiv (finCongr L.hn) (fun i => by rw [finCongr_apply, L.hJ]; exact L.hxs i)).trans L.doubleChart.P.μ.symm

theorem coordEquiv_apply_eq_cast (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (i : Fin L.tauData.c.n) (hi : i ∈ L.tauData.c.C.xs) :
    (L.doubleChart.P.μ ⟨(logCoordEquivMatchedSet L ⟨i, hi⟩).1, (logCoordEquivMatchedSet L ⟨i, hi⟩).2⟩).1 = Fin.cast L.hn i := by
  simp [logCoordEquivMatchedSet]

theorem xi_apply_eq_of_matching (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {C : Type u} [CommRing C] (φ : C →+* O) (x : Fin TD.r → C)
    (i : Fin L.tauData.c.n) (hi : i ∈ L.tauData.c.C.xs) (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I)
    (h : (L.doubleChart.P.μ ⟨k, hk⟩).1 = Fin.cast L.hn i) : logCoordValue L φ x i = φ (x k) := by
  have e : L.doubleChart.P.μ.symm ⟨Fin.cast L.hn i, cast_mem_matchedCoords L hi⟩ = ⟨k, hk⟩ := by
    rw [Equiv.symm_apply_eq]; exact Subtype.ext h.symm
  rw [logCoordValue, dif_pos hi, e]

theorem span_admissibleMonomial_eq_span_map (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {C : Type u} [CommRing C] (f : C) (x : Fin TD.r → C)
    (φ : C →+* O) (hf : f = ∏ k, x k ^ TD.α k) (hunit : ∀ k, k ∉ L.doubleChart.P.I → IsUnit (x k))
    (hα : ∀ k (hk : k ∈ L.doubleChart.P.I), L.doubleChart.zc.C.α (L.doubleChart.P.μ ⟨k, hk⟩).1 = TD.α k) :
    Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial L.tauData.c.C (logCoordValue L φ x)} = Ideal.span {φ f} := by
  have h1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial L.tauData.c.C (logCoordValue L φ x) = ∏ k ∈ L.doubleChart.P.I, φ (x k) ^ TD.α k := by
    refine prod_pow_eq_of_equiv _ _ (logCoordEquivMatchedSet L) _ L.tauData.c.C.α_zero _ (fun k => φ (x k)) TD.α (fun i hi => ⟨?_, ?_⟩)
    · exact xi_apply_eq_of_matching L φ x i hi _ _ (coordEquiv_apply_eq_cast L i hi)
    · rw [← L.hα i, ← coordEquiv_apply_eq_cast L i hi, hα]
  have h2 : φ f = ∏ k, φ (x k) ^ TD.α k := by
    rw [hf, map_prod]; simp only [map_pow]
  rw [h1, h2]
  exact span_prod_pow_eq_of_isUnit _ (fun k => φ (x k)) TD.α (fun k hk => (hunit k hk).map φ)
end

theorem pointExtensionOnCharts (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftTransferOfMonomialChart Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L τ C _ f x b s sb hAlg hτE hf hunit hα hsb hbv φ _ hf1 j τ₀
    hlift _ hred jb hmove hdist
  choose pr ε hpr htr _ prh hprh hτ using hτE
  have hspan := span_admissibleMonomial_eq_span_map L f x φ hf hunit hα
  have hle : Ideal.span {f} ≤ (Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial L.tauData.c.C (logCoordValue L φ x)}).comap φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, hspan]
    exact Ideal.mem_span_singleton_self _
  choose ψ hψ using (⟨Ideal.quotientMap _ φ hle, fun c => Ideal.quotientMap_mk⟩ :
    ∃ ψ : C ⧸ Ideal.span {f} →+* O ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.admissibleMonomial L.tauData.c.C (logCoordValue L φ x)},
      ∀ c, ψ (Ideal.Quotient.mk _ c) = Ideal.Quotient.mk _ (φ c))
  have hIsRed := isReductionModUniformizer_of_linkedChartReduction L pr ε hpr htr f x φ s j ψ hψ hspan.ge hred
  have hadm := isAdmissible_of_linkedChartReduction L pr ε hpr htr f x φ s hf1 j τ₀ hlift hred
  have hξe : ∀ e, Vp.v (unmatchedCoordValue L φ x e) = 1 := fun e =>
    v_eq_one_of_isUnit Vp ((hunit _ ((Fintype.equivFin {i // i ∉ L.doubleChart.P.I}).symm e).2).map φ)
  have hβ : ∀ c, Vp.v (φ (b c)) ≤ 1 := fun c => Vp.le_one _
  have hOm := isPoint_comp_of_comp_eq L.tauData.τL (ε.toRingHom.comp pr) τ prh hprh s sb hsb ψ (fun c => φ (b c))
    (fun c => (congrArg ψ (hbv c)).trans (hψ _))
  choose jQ τQ hQ hsim _ hredQ using L.tauData.pt hAlg j τ₀ (logCoordValue L φ x) (unmatchedCoordValue L φ x) (fun c => φ (b c))
    _ _ hlift hadm hξe hβ hIsRed hOm jb hmove hdist
  have heq := ringHom_comp_comp_eq_of_comp_eq ψ sb prh L.tauData.τL.tau τ.tau (ε.toRingHom.comp pr) hτ
  rw [heq] at hredQ
  exact ⟨jQ, τQ, hQ, hsim, linkedChartReduction_of_isReductionModUniformizer L pr ε hpr htr f x φ (sb.comp τ.tau) jQ ψ hψ hspan.le hredQ⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointExtensionOnCharts
