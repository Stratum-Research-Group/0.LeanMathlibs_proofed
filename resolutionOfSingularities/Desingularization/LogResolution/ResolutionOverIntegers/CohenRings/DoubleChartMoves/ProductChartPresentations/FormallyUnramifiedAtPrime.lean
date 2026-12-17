import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.FormallyUnramifiedAtUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraUnramified
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinateCompatibility
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace WeightDecomposition

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

set_option maxHeartbeats 1600000 in
theorem formallyUnramified_atPrime_of_uniformizer_mem (hLC : LocalCoordinatesGenerate Vp Λ kb) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V)
    {KY : Type u} [Field KY] [Algebra kb KY] (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
    (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) (bx : Fin L.tauData.cB.n → Fin N1)
    (τ : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n) (H₁ : MvPolynomial (Fin N1) L.doubleChart.D.Rb)
    (πA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)) (s : L.CoordAlgebra →+* Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁) ⧸ Ideal.span {πA})
    (sb sb' : Localization.Away τ.h →+* Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁) ⧸ Ideal.span {πA})
    (θB : Fin L.doubleChart.zc.n → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁))
    (zB : Fin TD.r ⊕ Fin L.doubleChart.zc.n ⊕ Fin (L.doubleChart.P.e + N1) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁))
    (hFG : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)).FG)
    (hk : ∀ c, τ.tau (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c) = τ.baseMap (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c))
    (hind : AlgebraicIndependent ib.fieldRange β) (hH₁ : H₁ ≠ 0)
    (hX : ∀ k, τ.tau (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel k) = τ.baseMap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel k))
    (hdet : IsUnit G.det) (hπA : (πA : KY) = ib (L.doubleChart.D.πRb : TD.Kb))
    (hs : ∀ e (x : L.doubleChart.D.Rb) (y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)), (y : KY) = ib (x : TD.Kb) →
      Ideal.Quotient.mk _ x = L.doubleChart.q e → s e = Ideal.Quotient.mk _ y)
    (hsbs : sb.comp τ.baseMap = s)
    (hbv : ∀ c (y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)), (y : KY) = ∑ b', ib (G (bx c) b' : TD.Kb) * β b' →
      sb (τ.fiberCoord c) = Ideal.Quotient.mk _ y)
    (hsb't : sb'.comp τ.baseMap = sb.comp τ.tau) (hsb'b : ∀ c, sb' (τ.fiberCoord c) = -sb (τ.fiberCoord c)) (hsb's : sb'.comp τ.tau = s)
    (hθB : ∀ i, Ideal.Quotient.mk _ (θB i) = sb (τ.tau (torsorRadiusCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched i)))
    (hzB : ∀ a, (zB a : KY) = (mixedCoordinates L ib β G (fun i => (θB i : KY))).allCoords a) :
    ∀ (Q : Ideal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁))) [Q.IsPrime], πA ∈ Q →
      ((algebraMap _ (Localization.AtPrime Q)).comp (MvPolynomial.aeval (R := ℤ) zB).toRingHom).FormallyUnramified := by
  classical
  intro Q _ hπQ
  haveI : Algebra.FiniteType kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)) := (Subalgebra.fg_iff_finiteType _).1 hFG
  letI : Algebra (IntegralCoordinateRing kb TD.r L.doubleChart.zc.n) L.CoordAlgebra := (polynomialToTorsorAlgebra p kb L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel).toAlgebra
  haveI : Algebra.FormallyUnramified (IntegralCoordinateRing kb TD.r L.doubleChart.zc.n) L.CoordAlgebra :=
    (torsorAlgebraFormallyUnramified (p := p)) kb _ _ L.doubleChart.zc.C L.doubleChart.P.J _ _ L.doubleChart.P.componentLabel (le_of_eq L.hJ)
  have hcoord := ChartCoordinates.coordinates_compatible L.doubleChart
  let X : Fin TD.r → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁) := fun a => zB (Sum.inl a)
  let ω : Fin (L.doubleChart.P.e + N1) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁) := fun b => zB (Sum.inr (Sum.inr b))
  have hXv : ∀ a, (X a : KY) = ib (TD.tiltCoord a) := fun a => by
    show (zB (Sum.inl a) : KY) = _
    rw [hzB]; rfl
  have hωv : ∀ b, (ω b : KY) = L.productCoord ib β G b := fun b => by
    show (zB (Sum.inr (Sum.inr b)) : KY) = _
    rw [hzB]; rfl
  have hθv : ∀ i, zB (Sum.inr (Sum.inl i)) = θB i := fun i => Subtype.ext (by
    rw [hzB]; rfl)
  have hzeq : Sum.elim X (Sum.elim θB ω) = zB := by
    funext a
    rcases a with a | a | a
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl, hθv]
    · rfl
  have hπ : πA ∈ Subring.closure (Set.range X) := by
    have : πA = ∏ i, X i ^ TD.α i := Subtype.ext (by
      rw [hπA, (ChartCoordinates.tie_of_mem_charts L.doubleChart.mem).2.2.2.1, map_prod]
      push_cast
      simp only [map_pow, hXv])
    rw [this]
    exact Subring.prod_mem _ (fun i _ => Subring.pow_mem _ (Subring.subset_closure (Set.mem_range_self i)) _)
  have hsbω : ∀ c, sb (τ.fiberCoord c) = Ideal.Quotient.mk _ (ω (Fin.natAdd L.doubleChart.P.e (bx c))) := fun c =>
    hbv c _ (by rw [hωv, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.productCoord, Fin.append_right])
  have hC0 : ∀ c : kb, s (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c) = algebraMap kb _ c := fun c =>
    hs _ (algebraMap kb _ c) (algebraMap kb _ c) (ib.commutes c).symm (L.doubleChart.q_kb c).symm
  have hC : ∀ c : kb, sb (τ.tau (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c)) = algebraMap kb _ c := fun c => by
    rw [hk c, ← hC0 c, ← hsbs]; rfl
  have hXc : ∀ a, sb (τ.tau (algebraMap (IntegralCoordinateRing kb TD.r L.doubleChart.zc.n) L.CoordAlgebra (MvPolynomial.X (Sum.inl a)))) =
      Ideal.Quotient.mk _ (X a) := fun a => by
    have hxa : algebraMap (IntegralCoordinateRing kb TD.r L.doubleChart.zc.n) L.CoordAlgebra (MvPolynomial.X (Sum.inl a)) =
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel a := by
      show polynomialToTorsorAlgebra p kb L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel (MvPolynomial.X (Sum.inl a)) = _
      simp only [polynomialToTorsorAlgebra, MvPolynomial.eval₂Hom_X', Sum.elim_inl]
    rw [hxa, hX a]
    show (sb.comp τ.baseMap) _ = _
    rw [hsbs]
    exact hs _ (L.doubleChart.xbD (L.doubleChart.P.σ.symm (Sum.inl a))) (X a) (by rw [hXv, ← hcoord.1 a]; rfl) (hcoord.2.1 a).symm
  have hθ : ∀ m, sb (τ.tau (algebraMap (IntegralCoordinateRing kb TD.r L.doubleChart.zc.n) L.CoordAlgebra (MvPolynomial.X (Sum.inr m)))) =
      Ideal.Quotient.mk _ (θB m) := fun m => by
    have hxm : algebraMap (IntegralCoordinateRing kb TD.r L.doubleChart.zc.n) L.CoordAlgebra (MvPolynomial.X (Sum.inr m)) =
        torsorRadiusCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched m := by
      show polynomialToTorsorAlgebra p kb L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel (MvPolynomial.X (Sum.inr m)) = _
      simp only [polynomialToTorsorAlgebra, MvPolynomial.eval₂Hom_X', Sum.elim_inr]
    rw [hxm, hθB m]
  have hRb : ∀ x : L.doubleChart.D.Rb, ib (x : TD.Kb) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁) := fun x =>
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, x.2, rfl⟩))
  have hloc : ∀ f : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁) ⧸ Ideal.span {πA}, ∃ u w, IsUnit w ∧ f * w = u ∧
      u ∈ Algebra.adjoin kb (Set.range s ∪ Set.range fun b => Ideal.Quotient.mk (Ideal.span {πA}) (ω b)) ∧
      w ∈ Algebra.adjoin kb (Set.range s ∪ Set.range fun b => Ideal.Quotient.mk (Ideal.span {πA}) (ω b)) := by
    intro f
    obtain ⟨v, w, hw, hfw, hv, hw'⟩ := hLC red t FV TD ek F₀ N X' V L KY ib N1 β G H₁ _ hRb πA s hind hH₁ hdet rfl hπA
      (fun e x hq => hs e x _ rfl hq) f
    have mono : Algebra.adjoin kb (Set.range s ∪ {y | ∃ b, ∃ x : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁),
        (x : KY) = L.productCoord ib β G b ∧ y = Ideal.Quotient.mk _ x}) ≤
        Algebra.adjoin kb (Set.range s ∪ Set.range fun b => Ideal.Quotient.mk (Ideal.span {πA}) (ω b)) := by
      refine Algebra.adjoin_mono (Set.union_subset_union_right _ ?_)
      rintro y ⟨b, x, hx, rfl⟩
      exact ⟨b, by rw [show x = ω b from Subtype.ext (by rw [hx, hωv])]⟩
    exact ⟨v, w, hw, hfw, mono hv, mono hw'⟩
  have key := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnramifiedAtUniformizer.formallyUnramifiedAtUniformizer kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)) πA TD.r L.doubleChart.zc.n
    (L.doubleChart.P.e + N1) L.tauData.cB.n L.CoordAlgebra (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched) τ X θB ω (fun c => Fin.natAdd L.doubleChart.P.e (bx c)) s sb sb' hπ hsbs hsbω hsb't hsb'b
    hsb's hC0 hC hXc hθ hloc Q hπQ
  rwa [hzeq] at key

end WeightDecomposition

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
