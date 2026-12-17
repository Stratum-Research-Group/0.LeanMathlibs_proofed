import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartCoordinateReindexing
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace ChartPairDictionary

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem coe_uniformizer_eq_prod_pow (CD : TiltChart TD ek) : ((CD.D.πRb : CD.D.Rb) : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i :=
  (ChartCoordinates.tie_of_mem_charts CD.mem).2.2.2.1

section
variable {K₀ : Type u} [Field K₀] [Algebra Λ K₀] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety j KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]
  (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY) (At : TranslatedCoordinateAtlas Y.FY) (lk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AtlasAgreement Y At)
include lk

noncomputable def chartAlgebraEquiv (i : At.ι) : Y.A (lk.e i) ≃ₐ[kb] (atlasChartPairData At).A i :=
  Subalgebra.equivOfEq _ _ (lk.hA i).symm

theorem coe_chartAlgebraEquiv_apply (i : At.ι) (x : Y.A (lk.e i)) : ((chartAlgebraEquiv Y At lk i x : (atlasChartPairData At).A i) : KY) = x := rfl

theorem coe_chartUniformizer (i : At.ι) : ((uniformizerOnChart (atlasChartPairData At) i : (atlasChartPairData At).A i) : KY) = (Y.πA (lk.e i) : KY) := by
  rw [(Y.hπA _).1, coe_uniformizer_eq_prod_pow, map_prod]
  show At.T ^ At.r₀ = _
  rw [lk.hT, lk.hr₀, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [Y.hγ a, map_pow, map_pow, ← pow_mul, mul_comm]

theorem chartAlgebraEquiv_uniformizer (i : At.ι) : chartAlgebraEquiv Y At lk i (Y.πA (lk.e i)) = uniformizerOnChart (atlasChartPairData At) i :=
  Subtype.ext (by rw [coe_chartAlgebraEquiv_apply, coe_chartUniformizer])

noncomputable def quotientMapToChart (i : At.ι) :
    Y.A (lk.e i) ⧸ Ideal.span {Y.πA (lk.e i)} →+* (atlasChartPairData At).A i ⧸ Ideal.span {uniformizerOnChart (atlasChartPairData At) i} :=
  Ideal.quotientMap _ (chartAlgebraEquiv Y At lk i).toRingHom (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    show chartAlgebraEquiv Y At lk i (Y.πA (lk.e i)) ∈ _
    rw [chartAlgebraEquiv_uniformizer]
    exact Ideal.subset_span rfl)

theorem quotientMap_mk (i : At.ι) (x : Y.A (lk.e i)) :
    quotientMapToChart Y At lk i (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (chartAlgebraEquiv Y At lk i x) :=
  Ideal.quotientMap_mk

noncomputable def firstSectionModUniformizer (i : At.ι) := (quotientMapToChart Y At lk i).comp (Y.sE (lk.e i))

noncomputable def secondSectionModUniformizer (i : At.ι) := (quotientMapToChart Y At lk i).comp (Y.tE (lk.e i))

theorem sMap_algebraMap (i : At.ι) (c : kb) : firstSectionModUniformizer Y At lk i (residueFieldToTorsorAlgebraOfChart p ek (Y.L (lk.e i)).doubleChart.kap _ _ c) = algebraMap kb _ c := by
  rw [firstSectionModUniformizer, RingHom.comp_apply, Y.hsE _ _ (algebraMap kb _ c) ((Y.L (lk.e i)).doubleChart.q_kb c).symm, quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (Y.ib.commutes c))

theorem tMap_algebraMap (i : At.ι) (c : kb) : secondSectionModUniformizer Y At lk i (residueFieldToTorsorAlgebraOfChart p ek (Y.L (lk.e i)).doubleChart.kap _ _ c) = algebraMap kb _ c := by
  have h : Y.tE (lk.e i) (residueFieldToTorsorAlgebraOfChart p ek (Y.L (lk.e i)).doubleChart.kap _ _ c) = Y.sE (lk.e i) (residueFieldToTorsorAlgebraOfChart p ek (Y.L (lk.e i)).doubleChart.kap _ _ c) :=
    calc _ = Y.sb (lk.e i) ((Y.τ (lk.e i)).tau _) := (RingHom.congr_fun (Y.sb_t (lk.e i)) _).symm
      _ = Y.sb (lk.e i) ((Y.τ (lk.e i)).baseMap _) := congrArg (Y.sb (lk.e i)) (Y.expansion_fixes_residueField (lk.e i) c)
      _ = _ := RingHom.congr_fun (Y.sb_s (lk.e i)) _
  exact (congrArg (quotientMapToChart Y At lk i) h).trans (sMap_algebraMap Y At lk i c)

noncomputable def labelEquiv (i : At.ι) : Fin (atlasChartPairData At).r ≃ ↥(Y.L (lk.e i)).doubleChart.P.J ⊕ Fin (Y.L (lk.e i)).doubleChart.P.numUnmatched :=
  (finCongr lk.hr).trans (Y.L (lk.e i)).doubleChart.P.componentLabel

theorem coord_mem_chartAlgebra (i : At.ι) (a : Fin (atlasChartPairData At).r) : (atlasChartPairData At).X a ∈ (atlasChartPairData At).A i := by
  show At.X a ∈ (At.Y i).A
  have h1 : At.X a = ((Y.XA (lk.e i) (Fin.cast lk.hr a) : Y.A (lk.e i)) : KY) := by
    rw [Y.hXA]; exact lk.hX a
  rw [h1, lk.hA]
  exact (Y.XA _ _).2

theorem sMap_coord (i : At.ι) (a : Fin (atlasChartPairData At).r) :
    firstSectionModUniformizer Y At lk i (torsorCoord p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (labelEquiv Y At lk i) a) =
      Ideal.Quotient.mk _ ⟨(atlasChartPairData At).X a, coord_mem_chartAlgebra Y At lk i a⟩ := by
  have h := (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek (Y.L (lk.e i)).doubleChart).2.1 (Fin.cast lk.hr a)
  rw [show torsorCoord p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (labelEquiv Y At lk i) a =
    torsorCoord p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (Y.L (lk.e i)).doubleChart.P.componentLabel (Fin.cast lk.hr a) from rfl]
  rw [firstSectionModUniformizer, RingHom.comp_apply, Y.hsE _ _ _ h.symm, quotientMap_mk]
  congr 1
  apply Subtype.ext
  rw [coe_chartAlgebraEquiv_apply]
  show Y.ib ((Y.L (lk.e i)).doubleChart.tiltCoord (Fin.cast lk.hr a)) = At.X a
  rw [(tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek (Y.L (lk.e i)).doubleChart).1]
  exact (lk.hX a).symm

theorem tMap_coord (i : At.ι) (a : Fin (atlasChartPairData At).r) :
    secondSectionModUniformizer Y At lk i (torsorCoord p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (labelEquiv Y At lk i) a) =
      Ideal.Quotient.mk _ ⟨(atlasChartPairData At).X a, coord_mem_chartAlgebra Y At lk i a⟩ := by
  have hs := sMap_coord Y At lk i a
  have e1 : torsorCoord p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (labelEquiv Y At lk i) a =
    torsorCoord p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (Y.L (lk.e i)).doubleChart.P.componentLabel (Fin.cast lk.hr a) := rfl
  have h : Y.tE (lk.e i) (torsorCoord p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (Y.L (lk.e i)).doubleChart.P.componentLabel (Fin.cast lk.hr a)) =
      Y.sE (lk.e i) (torsorCoord p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (Y.L (lk.e i)).doubleChart.P.componentLabel (Fin.cast lk.hr a)) := by
    calc _ = Y.sb (lk.e i) ((Y.τ (lk.e i)).tau _) := (RingHom.congr_fun (Y.sb_t (lk.e i)) _).symm
      _ = Y.sb (lk.e i) ((Y.τ (lk.e i)).baseMap _) := congrArg (Y.sb (lk.e i)) (Y.expansion_fixes_monomialCoord (lk.e i) (Fin.cast lk.hr a))
      _ = _ := RingHom.congr_fun (Y.sb_s (lk.e i)) _
  rw [e1] at hs ⊢
  rw [secondSectionModUniformizer, RingHom.comp_apply, h]
  exact hs

noncomputable def firstRadiusIndexEquiv (i : At.ι) : Fin (Y.L (lk.e i)).doubleChart.zc.n ≃ Fin ((atlasChartPairData At).CA i).m :=
  finCongr ((Y.hM _).trans lk.hM.symm)

noncomputable def secondRadiusIndexEquiv (i : At.ι) : Fin (Y.L (lk.e i)).doubleChart.zc.n ≃ Fin ((atlasChartPairData At).CB i).m :=
  finCongr ((Y.hM _).trans lk.hM.symm)

theorem firstTheta_mem_chartAlgebra (i : At.ι) (m : Fin ((atlasChartPairData At).CA i).m) : ((atlasChartPairData At).CA i).θ m ∈ (atlasChartPairData At).A i := by
  revert m
  show ∀ m : Fin At.M, (At.Y i).θA m ∈ (At.Y i).A
  intro m
  rw [lk.hθA, lk.hA]
  exact Y.hRb _ _

theorem secondTheta_mem_chartAlgebra (i : At.ι) (m : Fin ((atlasChartPairData At).CB i).m) : ((atlasChartPairData At).CB i).θ m ∈ (atlasChartPairData At).A i := by
  revert m
  show ∀ m : Fin At.M, (At.Y i).θB m ∈ (At.Y i).A
  intro m
  rw [lk.hθB, lk.hA]
  obtain ⟨x, hx, -⟩ := Y.hθB (lk.e i) (Fin.cast lk.hM m)
  rw [← hx]; exact x.2

theorem sMap_theta (i : At.ι) (l : Fin (Y.L (lk.e i)).doubleChart.zc.n) :
    firstSectionModUniformizer Y At lk i (torsorRadiusCoord p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (Y.L (lk.e i)).doubleChart.P.numUnmatched l) =
      Ideal.Quotient.mk _ ⟨((atlasChartPairData At).CA i).θ (firstRadiusIndexEquiv Y At lk i l), firstTheta_mem_chartAlgebra Y At lk i _⟩ := by
  have h := (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek (Y.L (lk.e i)).doubleChart).2.2.1 l
  rw [firstSectionModUniformizer, RingHom.comp_apply, Y.hsE _ _ _ h.symm, quotientMap_mk]
  congr 1
  apply Subtype.ext
  rw [coe_chartAlgebraEquiv_apply]
  show Y.ib ((Y.L (lk.e i)).doubleChart.radiusCoord l) = (At.Y i).θA (Fin.cast ((Y.hM _).trans lk.hM.symm) l)
  rw [lk.hθA]
  congr 2

theorem tMap_theta (i : At.ι) (l : Fin (Y.L (lk.e i)).doubleChart.zc.n) :
    secondSectionModUniformizer Y At lk i (torsorRadiusCoord p (Y.L (lk.e i)).doubleChart.zc.C (Y.L (lk.e i)).doubleChart.P.J (Y.L (lk.e i)).doubleChart.P.numUnmatched l) =
      Ideal.Quotient.mk _ ⟨((atlasChartPairData At).CB i).θ (secondRadiusIndexEquiv Y At lk i l), secondTheta_mem_chartAlgebra Y At lk i _⟩ := by
  obtain ⟨x, hx, hxt⟩ := Y.hθB (lk.e i) (Fin.cast (Y.hM _) l)
  have e : Fin.cast (Y.hM (lk.e i)).symm (Fin.cast (Y.hM _) l) = l := by ext; simp
  rw [e] at hxt
  rw [secondSectionModUniformizer, RingHom.comp_apply, ← hxt, quotientMap_mk]
  congr 1
  apply Subtype.ext
  rw [coe_chartAlgebraEquiv_apply, hx]
  show _ = (At.Y i).θB (Fin.cast ((Y.hM _).trans lk.hM.symm) l)
  rw [lk.hθB]
  congr 1

noncomputable def baseCoordOnChart (i : At.ι) (c : Fin (Y.L (lk.e i)).tauData.cB.n) : (atlasChartPairData At).A i :=
  chartAlgebraEquiv Y At lk i (Y.bY (lk.e i) c)

noncomputable def baseCoordIndexEmbedding (i : At.ι) : Fin (Y.L (lk.e i)).tauData.cB.n ↪ Fin ((atlasChartPairData At).CA i).e :=
  ⟨fun c => Fin.cast lk.hE.symm (Y.bix (Fin.cast (Y.hnB _) c)), fun _ _ h =>
    Fin.cast_injective _ (Y.bix_inj (Fin.cast_injective _ h))⟩

theorem coe_secondaryCoord_eq_omega (i : At.ι) (c : Fin (Y.L (lk.e i)).tauData.cB.n) :
    ((baseCoordOnChart Y At lk i c : (atlasChartPairData At).A i) : KY) = ((atlasChartPairData At).CA i).ω (baseCoordIndexEmbedding Y At lk i c) := by
  rw [baseCoordOnChart, coe_chartAlgebraEquiv_apply]
  show _ = (At.Y i).ω (Fin.cast lk.hE.symm (Y.bix (Fin.cast (Y.hnB _) c)))
  rw [lk.hω]
  have e : Fin.cast lk.hE (Fin.cast lk.hE.symm (Y.bix (Fin.cast (Y.hnB (lk.e i)) c))) =
    Y.bix (Fin.cast (Y.hnB (lk.e i)) c) := by ext; simp
  rw [e, Y.ωb]
  congr 2

theorem exists_lift_tMap_eq_comp_tau (i : At.ι) : ∃ ev : Localization.Away (Y.τ (lk.e i)).h →+*
    (atlasChartPairData At).A i ⧸ Ideal.span {uniformizerOnChart (atlasChartPairData At) i},
    ev.comp (Y.τ (lk.e i)).baseMap = firstSectionModUniformizer Y At lk i ∧
      (∀ c, ev ((Y.τ (lk.e i)).fiberCoord c) = Ideal.Quotient.mk _ (baseCoordOnChart Y At lk i c)) ∧
      secondSectionModUniformizer Y At lk i = ev.comp (Y.τ (lk.e i)).tau :=
  ⟨(quotientMapToChart Y At lk i).comp (Y.sb (lk.e i)), by rw [RingHom.comp_assoc, Y.sb_s]; rfl,
    fun c => by rw [RingHom.comp_apply, Y.sb_b, quotientMap_mk]; rfl, by rw [RingHom.comp_assoc, Y.sb_t]; rfl⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 600000 in
theorem exists_lift_of_tMap_neg (i : At.ι) : ∃ ev' : Localization.Away (Y.τ (lk.e i)).h →+*
    (atlasChartPairData At).A i ⧸ Ideal.span {uniformizerOnChart (atlasChartPairData At) i},
    ev'.comp (Y.τ (lk.e i)).baseMap = secondSectionModUniformizer Y At lk i ∧
      ∀ c, ev' ((Y.τ (lk.e i)).fiberCoord c) = -Ideal.Quotient.mk _ (baseCoordOnChart Y At lk i c) :=
  ⟨(quotientMapToChart Y At lk i).comp (Y.sb' (lk.e i)), by rw [RingHom.comp_assoc, Y.sb'_t]; rfl,
    fun c => by rw [RingHom.comp_apply, Y.sb'_b, map_neg (quotientMapToChart Y At lk i), quotientMap_mk]; rfl⟩

end

end ChartPairDictionary

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
