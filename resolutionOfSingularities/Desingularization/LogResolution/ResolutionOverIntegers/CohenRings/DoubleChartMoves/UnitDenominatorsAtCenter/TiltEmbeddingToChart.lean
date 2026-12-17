import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartLiftTeichmuller
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartReadings

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
  {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem label_of_mem {CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek} (k : Fin TD.r) (hk : k ∈ CD.P.I) :
    CD.P.componentLabel k = Sum.inl (CD.P.μ ⟨k, hk⟩) := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_pos hk]

theorem label_of_not_mem {CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek} (k : Fin TD.r) (hk : k ∉ CD.P.I) :
    CD.P.componentLabel k = Sum.inr (Fintype.equivFin _ ⟨k, hk⟩) := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_neg hk]

theorem exists_correspondModUniformizer (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (x : CD.D.R) : ∃ xb : CD.D.Rb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CorrespondModUniformizer TD CD.g CD.hb (x : TD.Kh) (xb : TD.Kb) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.exists_correspondModUniformizer CD.g_ne CD.hR CD.hb_ne CD.hRb x

theorem tiltCoord_mem_tiltAffineRing (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (k : Fin TD.r) : TD.tiltCoord k ∈ CD.D.Rb := by
  rw [CD.hRb]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.le_adjoinInverse _ _ (TD.XbA k).2

theorem map_sub_mem_span_of_mk_eq {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) {f c c' : A}
    (h : Ideal.Quotient.mk (Ideal.span {f}) c = Ideal.Quotient.mk _ c') : ψ c - ψ c' ∈ Ideal.span {ψ f} := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  exact Ideal.mem_span_singleton'.2 ⟨ψ d, by rw [← map_mul, hd, map_sub]⟩

section
variable {KY : Type u} [Field KY] [Algebra kb KY] (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY)

def tiltEmbeddingToChartAlgebra (a : Fin G.m) : (G.L a).doubleChart.D.Rb →+* G.A a :=
  (G.ib.toRingHom.comp (G.L a).doubleChart.D.Rb.val.toRingHom).codRestrict (G.A a) (fun x => G.hRb a x)

theorem coe_chartAlgebraMap (a : Fin G.m) (x : (G.L a).doubleChart.D.Rb) : ((tiltEmbeddingToChartAlgebra G a x : G.A a) : KY) = G.ib (x : TD.Kb) := rfl

def compTiltEmbedding (a : Fin G.m) (ψ : G.A a →+* O) : (G.L a).doubleChart.D.Rb →+* O := ψ.comp (tiltEmbeddingToChartAlgebra G a)

theorem chartAlgebraMap_tiltUniformizer (a : Fin G.m) : tiltEmbeddingToChartAlgebra G a (G.L a).doubleChart.D.πRb = G.πA a :=
  Subtype.ext (G.hπA a).1.symm

theorem tiltChartHom_tiltUniformizer (a : Fin G.m) (ψ : G.A a →+* O) : compTiltEmbedding G a ψ (G.L a).doubleChart.D.πRb = ψ (G.πA a) := by
  simp only [compTiltEmbedding, RingHom.comp_apply, chartAlgebraMap_tiltUniformizer]

theorem chartAlgebraMap_tiltCoord (a : Fin G.m) (k : Fin TD.r) : tiltEmbeddingToChartAlgebra G a ⟨TD.tiltCoord k, tiltCoord_mem_tiltAffineRing _ k⟩ = G.XA a k :=
  Subtype.ext (G.hXA a k).symm

theorem sectionMap_eq_mk_chartAlgebraMap (a : Fin G.m) (s : (G.L a).tauData.c.S) (xb : (G.L a).doubleChart.D.Rb)
    (hc : Ideal.Quotient.mk _ xb = (G.L a).residueMapOnChartRing s) :
    G.sE a (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p (G.L a).doubleChart.zc.C (G.L a).doubleChart.P.J (G.L a).doubleChart.P.numUnmatched ((G.L a).eS s)) =
      Ideal.Quotient.mk _ (tiltEmbeddingToChartAlgebra G a xb) :=
  G.hsE a _ xb hc

end

section
variable {KY : Type u} [Field KY] [Algebra kb KY] (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY)

theorem readsChartRingAt_and_readsUnitPartAt (a : Fin G.m) (ψ : G.A a →+* O) (P : UntiltPoint Vp Λ KV t) (jV : (G.L a).tauData.c.S →+* WittVector p O)
    (τV : Fin (G.L a).tauData.c.n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (G.L a).tauData.c (AlgHom.id Λ KV) P jV τV)
    (hT : ∀ i, jV ((G.L a).tauData.c.C.coord i) = WittVector.teichmuller p (τV i))
    (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.ReadsChartRingAt (G.L a) (compTiltEmbedding G a ψ) P) (hLam : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.ReadsUnitPartAt (G.L a) (compTiltEmbedding G a ψ) P) :
    Vp.v (ψ (G.πA a)) = Vp.v (∏ i, τV i ^ (G.L a).tauData.c.C.α i) ∧
      (G.L a).IsReductionOf (G.πA a) (G.XA a) (G.sE a) ψ jV := by
  obtain ⟨hn, hS'⟩ := hS jV τV hL
  rw [tiltChartHom_tiltUniformizer] at hn hS'
  have hLam' := hLam jV τV hL hT
  simp only [tiltChartHom_tiltUniformizer] at hLam'
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro s c hc
    obtain ⟨a₀, y, hay⟩ := ReductionModUniformizer.exists_sub_monomial_mul_eq_toQuotient (G.L a).tauData.c s
    obtain ⟨xb, hxb⟩ := ReductionModUniformizer.exists_correspondModUniformizer (G.L a).doubleChart (ReductionModUniformizer.toZariskiSubalgebra _ a₀)
    have h1 := map_sub_mem_span_of_mk_eq ψ (hc.trans (sectionMap_eq_mk_chartAlgebraMap G a s xb (ReductionModUniformizer.quotient_mk_eq_of_correspond_of_reduction _ (ReductionModUniformizer.reduction_toZariskiChart_eq _ hay) hxb)))
    have h2 := hS' s _ xb (ReductionModUniformizer.reduction_toZariskiChart_eq _ hay) hxb
    have : ψ c - WittVector.constantCoeff (jV s) =
        (ψ c - ψ (tiltEmbeddingToChartAlgebra G a xb)) + (compTiltEmbedding G a ψ xb - WittVector.constantCoeff (jV s)) := by
      simp only [compTiltEmbedding, RingHom.comp_apply]; ring
    rw [this]; exact add_mem h1 h2
  · intro k hk c hc
    obtain ⟨xb, hxb⟩ := exists_correspondModUniformizer (G.L a).doubleChart ((G.L a).doubleChart.P.lam k)
    have hq := (G.L a).doubleChart.q_lam k hk xb hxb
    rw [← label_of_mem k hk] at hq
    have h1 := map_sub_mem_span_of_mk_eq ψ (hc.trans (G.hsE a _ xb hq.symm))
    obtain ⟨la, hla, h2⟩ := hLam' k hk xb ⟨TD.tiltCoord k, tiltCoord_mem_tiltAffineRing _ k⟩ hxb rfl
    refine ⟨la, ?_, ?_⟩
    · rw [hla]; simp only [compTiltEmbedding, RingHom.comp_apply, chartAlgebraMap_tiltCoord]
    · have : ψ c - la = (ψ c - ψ (tiltEmbeddingToChartAlgebra G a xb)) + (compTiltEmbedding G a ψ xb - la) := by
        simp only [compTiltEmbedding, RingHom.comp_apply]; ring
      rw [this]; exact add_mem h1 h2
  · intro k hk c hc
    have hq := (G.L a).doubleChart.q_X k hk ⟨TD.tiltCoord k, tiltCoord_mem_tiltAffineRing _ k⟩ rfl
    rw [← label_of_not_mem k hk] at hq
    exact map_sub_mem_span_of_mk_eq ψ (hc.trans ((G.hsE a _ _ hq.symm).trans (congrArg (Ideal.Quotient.mk _) (chartAlgebraMap_tiltCoord G a k))))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartReadings
