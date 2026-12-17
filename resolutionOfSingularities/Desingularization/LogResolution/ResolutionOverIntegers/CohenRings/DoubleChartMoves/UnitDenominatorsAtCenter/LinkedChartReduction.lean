import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.MatchedCoordValues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ZeroSectionNeighborhoodDescent
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointExtensionOnCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem exists_quotient_mk_eq {C : Type u} [CommRing C] {f : C} (y : C ⧸ Ideal.span {f}) :
    ∃ c : C, Ideal.Quotient.mk (Ideal.span {f}) c = y := Ideal.Quotient.mk_surjective y

theorem comp_comp_comp_apply {A B C D E : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    (ψ : D →+* E) (u : C →+* D) (ε : B ≃+* C) (pr : A →+* B) (y : A) :
    (ψ.comp (u.comp (ε.toRingHom.comp pr))) y = ψ (u (ε (pr y))) := rfl

section
variable (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (pr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorsorCoordRing p L.tauData.c.C L.doubleChart.P.numUnmatched →+* TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched)
  (ε : TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched ≃+* L.CoordAlgebra) (hpr : IsStandardProjection p L.tauData.c.C L.doubleChart.P.numUnmatched pr) (htr : L.IsChartTransport ε)
  {C : Type u} [CommRing C] (f : C) (x : Fin TD.r → C) (φ : C →+* O)
include hpr htr

theorem isReductionModUniformizer_of_linkedChartReduction (u : L.CoordAlgebra →+* C ⧸ Ideal.span {f}) (j : L.tauData.c.S →+* WittVector p O) {ϖ : O}
    (ψ : C ⧸ Ideal.span {f} →+* O ⧸ Ideal.span {ϖ})
    (hψ : ∀ c, ψ (Ideal.Quotient.mk _ c) = Ideal.Quotient.mk _ (φ c))
    (hsub : Ideal.span {φ f} ≤ Ideal.span {ϖ}) (hred : L.IsReductionOf f x u φ j) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsReduction L.tauData.c.C j (logCoordValue L φ x) (unmatchedCoordValue L φ x) ϖ (ψ.comp (u.comp (ε.toRingHom.comp pr))) := by
  refine ⟨fun s' => ?_, fun i hi => ?_, fun e => ?_⟩
  · choose c hc using exists_quotient_mk_eq (f := f) (u (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.eS s')))
    have hm := hred.1 s' c hc
    rw [comp_comp_comp_apply]
    rw [equiv_proj_ofChartRing_eq L pr ε hpr htr, ← hc, hψ, Ideal.Quotient.eq]
    exact hsub hm
  · have key : ∀ kk : {k // k ∈ L.doubleChart.P.I}, (L.doubleChart.P.μ ⟨kk.1, kk.2⟩).1 = Fin.cast L.hn i →
        ∃ l : O, l * WittVector.constantCoeff (j (L.tauData.c.C.coord i)) = logCoordValue L φ x i ∧
          (ψ.comp (u.comp (ε.toRingHom.comp pr))) (torsorCoordVar p L.tauData.c.C L.doubleChart.P.numUnmatched (Sum.inl i)) =
            Ideal.Quotient.mk _ l := by
      intro kk hk
      have ea := (torsorVar_inl_coord_xi_correspond L pr ε hpr htr φ x i hi kk.1 kk.2 hk).1
      have eb := (torsorVar_inl_coord_xi_correspond L pr ε hpr htr φ x i hi kk.1 kk.2 hk).2.1
      have ec := (torsorVar_inl_coord_xi_correspond L pr ε hpr htr φ x i hi kk.1 kk.2 hk).2.2
      choose c hc using exists_quotient_mk_eq (f := f) (u (torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.doubleChart.P.componentLabel kk.1)))
      choose la hla hmem using hred.2.1 kk.1 kk.2 c hc
      refine ⟨la, ?_, ?_⟩
      · rw [ec, ← hla, eb]
      · rw [comp_comp_comp_apply]
        rw [ea, ← hc, hψ, Ideal.Quotient.eq]
        exact hsub hmem
    exact key (L.doubleChart.P.μ.symm ⟨Fin.cast L.hn i, cast_mem_matchedCoords L hi⟩) (by simp)
  · choose c hc using exists_quotient_mk_eq (f := f)
      (u (torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.doubleChart.P.componentLabel ((Fintype.equivFin {i // i ∉ L.doubleChart.P.I}).symm e).1)))
    have hm := hred.2.2 _ ((Fintype.equivFin {i // i ∉ L.doubleChart.P.I}).symm e).2 c hc
    rw [comp_comp_comp_apply]
    rw [equiv_proj_torsorVar_inr_eq L pr ε hpr htr, ← hc, hψ, Ideal.Quotient.eq]
    exact hsub hm

theorem isAdmissible_of_linkedChartReduction (u : L.CoordAlgebra →+* C ⧸ Ideal.span {f}) (hf1 : Vp.v (φ f) < 1) (j : L.tauData.c.S →+* WittVector p O)
    (τ₀ : Fin L.tauData.c.n → O) (hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp L.tauData.c.C j τ₀) (hred : L.IsReductionOf f x u φ j) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsAdmissible Vp L.tauData.c.C τ₀ (logCoordValue L φ x) := by
  intro i hi
  have key : ∀ kk : {k // k ∈ L.doubleChart.P.I}, (L.doubleChart.P.μ ⟨kk.1, kk.2⟩).1 = Fin.cast L.hn i →
      Vp.v (logCoordValue L φ x i) = Vp.v (τ₀ i) := by
    intro kk hk
    have eb := (torsorVar_inl_coord_xi_correspond L pr ε hpr htr φ x i hi kk.1 kk.2 hk).2.1
    have ec := (torsorVar_inl_coord_xi_correspond L pr ε hpr htr φ x i hi kk.1 kk.2 hk).2.2
    choose c hc using exists_quotient_mk_eq (f := f) (u (torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.doubleChart.P.componentLabel kk.1)))
    choose la hla hmem using hred.2.1 kk.1 kk.2 c hc
    have hcu : IsUnit (Ideal.Quotient.mk (Ideal.span {f}) c) := by
      rw [hc]; exact (torsorVar_isUnit _ _ _ _).map u
    have hvla : Vp.v la = 1 := v_eq_one_of_v_sub_lt_one Vp (v_map_eq_one_of_isUnit_mk Vp f φ hf1 c hcu) (v_lt_one_of_mem_span Vp hf1 hmem)
    choose w hw hjw using hlift.1 i hi
    rw [ec, ← hla, eb]
    exact v_eq_of_eq_teichmuller_mul_unit Vp hw hjw rfl hvla
  exact key (L.doubleChart.P.μ.symm ⟨Fin.cast L.hn i, cast_mem_matchedCoords L hi⟩) (by simp)

theorem linkedChartReduction_of_isReductionModUniformizer (t' : L.CoordAlgebra →+* C ⧸ Ideal.span {f}) (jQ : L.tauData.c.S →+* WittVector p O) {ϖ : O}
    (ψ : C ⧸ Ideal.span {f} →+* O ⧸ Ideal.span {ϖ})
    (hψ : ∀ c, ψ (Ideal.Quotient.mk _ c) = Ideal.Quotient.mk _ (φ c))
    (hsup : Ideal.span {ϖ} ≤ Ideal.span {φ f})
    (hred : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsReduction L.tauData.c.C jQ (logCoordValue L φ x) (unmatchedCoordValue L φ x) ϖ (ψ.comp (t'.comp (ε.toRingHom.comp pr)))) :
    L.IsReductionOf f x t' φ jQ := by
  refine ⟨fun s' c hc => ?_, fun k hk c hc => ?_, fun k hk c hc => ?_⟩
  · have e := hred.1 s'
    rw [comp_comp_comp_apply] at e
    rw [equiv_proj_ofChartRing_eq L pr ε hpr htr, ← hc, hψ, Ideal.Quotient.eq] at e
    exact hsup e
  · have key : ∀ i : Fin L.tauData.c.n, Fin.cast L.hn i = (L.doubleChart.P.μ ⟨k, hk⟩).1 →
        ∃ la : O, la * WittVector.constantCoeff (jQ (L.eS.symm (L.doubleChart.zc.C.coord (L.doubleChart.P.μ ⟨k, hk⟩).1))) = φ (x k) ∧
          φ c - la ∈ Ideal.span {φ f} := by
      intro i hi'
      have hi : i ∈ L.tauData.c.C.xs := (L.hxs i).mpr (by rw [hi', ← L.hJ]; exact (L.doubleChart.P.μ ⟨k, hk⟩).2)
      have ea := (torsorVar_inl_coord_xi_correspond L pr ε hpr htr φ x i hi k hk hi'.symm).1
      have eb := (torsorVar_inl_coord_xi_correspond L pr ε hpr htr φ x i hi k hk hi'.symm).2.1
      have ec := (torsorVar_inl_coord_xi_correspond L pr ε hpr htr φ x i hi k hk hi'.symm).2.2
      choose la hl he using hred.2.1 i hi
      rw [comp_comp_comp_apply] at he
      rw [ea, ← hc, hψ, Ideal.Quotient.eq] at he
      exact ⟨la, by rw [eb, hl, ec], hsup he⟩
    exact key (Fin.cast L.hn.symm (L.doubleChart.P.μ ⟨k, hk⟩).1) (Fin.ext rfl)
  · have he := hred.2.2 (Fintype.equivFin {i // i ∉ L.doubleChart.P.I} ⟨k, hk⟩)
    rw [comp_comp_comp_apply] at he
    rw [equiv_proj_torsorVar_inr_eq L pr ε hpr htr, Equiv.symm_apply_apply, ← hc, hψ, Ideal.Quotient.eq] at he
    have hx : unmatchedCoordValue L φ x (Fintype.equivFin {i // i ∉ L.doubleChart.P.I} ⟨k, hk⟩) = φ (x k) := by
      simp [unmatchedCoordValue]
    rw [hx] at he
    exact hsup he
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PointExtensionOnCharts
