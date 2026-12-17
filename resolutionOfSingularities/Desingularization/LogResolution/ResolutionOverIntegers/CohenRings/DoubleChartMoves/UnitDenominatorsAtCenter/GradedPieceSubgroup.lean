import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.GradedClosure
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseHomogeneousPart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.HomogeneousCorrespondentHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GradedResidueMap

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.UniformizerCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

def pieceAddSubgroup {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n : ℕ} (G : TorusGrading k K n) (R : Subalgebra k K)
    (w : Fin n → ℤ) : AddSubgroup R :=
  (G.pc w).toAddSubgroup.comap R.val.toRingHom.toAddMonoidHom

theorem chartResidueMapIsGraded_of_correspondent {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] (h1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.UniformizerCorrespondence.ExistsHomogeneousCorrespondent Vp Λ kb) (h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.UniformizerCorrespondence.CorrespondModUniformizerMul Vp Λ kb) (h3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.UniformizerCorrespondence.EqOneOfCorrespondOne Vp Λ kb) : ChartResidueMapIsGraded Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek CD 𝒜 wS wL hwS hσ hlamW hXW hGH w x hx
  obtain ⟨-, -, -, -, -, -, -, -, -, hι, hXw, -, -, -, -, -, -, -, hκX, -⟩ := TD.clauses
  have hone : (1 : CD.D.Rb) ∈ pieceAddSubgroup TD.T.Fb.G CD.D.Rb 0 := TD.T.Fb.G.one
  have hmul : ∀ a b (x y : CD.D.Rb), x ∈ pieceAddSubgroup TD.T.Fb.G CD.D.Rb a → y ∈ pieceAddSubgroup TD.T.Fb.G CD.D.Rb b →
      x * y ∈ pieceAddSubgroup TD.T.Fb.G CD.D.Rb (a + b) := fun a b x y hx hy => TD.T.Fb.G.mul _ _ _ _ hx hy
  have hinvL : ∀ (u0 : CD.D.R) (w' : Fin (j + TD.r) → ℤ) (xb : CD.D.Rb), IsUnit u0 →
      (u0 : TD.Kh) ∈ TD.T.F.G.pc w' → CorrespondModUniformizer TD CD.g CD.hb (u0 : TD.Kh) (xb : TD.Kb) →
      ∃ yb : CD.D.Rb, yb ∈ pieceAddSubgroup TD.T.Fb.G CD.D.Rb (-w') ∧
        Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) (xb * yb) = 1 := by
    intro u0 w' xb hu hw' hc
    obtain ⟨u1, hu1⟩ := hu.exists_right_inv
    have hK : (u0 : TD.Kh) * (u1 : TD.Kh) = 1 := by
      have := congrArg (fun z : CD.D.R => (z : TD.Kh)) hu1
      simpa using this
    have hw1 : (u1 : TD.Kh) ∈ TD.T.F.G.pc (-w') := by
      rw [eq_inv_of_mul_eq_one_right hK]; exact TD.T.F.G.inv _ _ hw'
    obtain ⟨yb, hyb, hc'⟩ := h1 red t FV TD ek CD hGH (-w') (u1 : TD.Kh) u1.2 hw1
    have hm := h2 red t FV TD CD.g CD.hb _ _ _ _ hc hc'
    rw [hK] at hm
    exact ⟨yb, hyb, h3 red t FV TD ek CD (xb * yb) hm⟩
  have hlam : ∀ v, ∃ xb yb : CD.D.Rb, xb ∈ pieceAddSubgroup TD.T.Fb.G CD.D.Rb (wL v) ∧ yb ∈ pieceAddSubgroup TD.T.Fb.G CD.D.Rb (-wL v) ∧
      CD.q (torsorVar p CD.zc.C CD.P.J CD.P.numUnmatched v) = Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) xb ∧
      Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) (xb * yb) = 1 := by
    rintro (jv | e)
    · obtain ⟨⟨i, hi⟩, rfl⟩ := CD.P.μ.surjective jv
      have hw := hlamW i hi
      obtain ⟨xb, hxb, hc⟩ := h1 red t FV TD ek CD hGH _ _ (CD.P.lam i).2 hw
      obtain ⟨yb, hyb, hinv⟩ := hinvL (CD.P.lam i) _ xb (CD.P.hlam i hi).1 hw hc
      exact ⟨xb, yb, hxb, hyb, CD.q_lam i hi xb hc, hinv⟩
    · obtain ⟨⟨i, hi⟩, rfl⟩ := (Fintype.equivFin _).surjective e
      have hmemb : TD.tiltCoord i ∈ CD.D.Rb := by rw [CD.hRb]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside.le_adjoinInverse _ _ (TD.XbA i).2
      obtain ⟨x0, hx0, hu⟩ := CD.P.unitX i hi
      have hcX : CorrespondModUniformizer TD CD.g CD.hb (x0 : TD.Kh) (TD.tiltCoord i) :=
        ⟨0, TD.XA i, TD.XbA i, by rw [pow_zero, mul_one, hx0], by rw [pow_zero, mul_one],
          hκX i⟩
      obtain ⟨yb, hyb, hinv⟩ := hinvL x0 (torusWeight j TD.r i) ⟨TD.tiltCoord i, hmemb⟩ hu (by rw [hx0]; exact (hXw i).1) hcX
      refine ⟨⟨TD.tiltCoord i, hmemb⟩, yb, ?_, ?_, CD.q_X i hi _ rfl, hinv⟩
      · rw [hXW i hi]; exact (hXw i).2
      · rw [hXW i hi]; exact hyb
  have hS : ∀ l s, s ∈ 𝒜 l → ∃ z : CD.D.Rb, z ∈ pieceAddSubgroup TD.T.Fb.G CD.D.Rb (wS l) ∧
      CD.q (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p CD.zc.C CD.P.J CD.P.numUnmatched s) = Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) z := by
    intro l s hs
    obtain ⟨a, ha, hsa⟩ := hσ l s hs
    have hw1 : TD.ι (a : KV) ∈ TD.T.F.G.pc (wS l) := by
      rw [hwS l]; exact hι l _ ha
    have hB : TD.ι (a : KV) ∈ CD.P.B₀ := by
      rw [CD.P.hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, Set.mem_univ _, rfl⟩)))
    have hmem : TD.ι (a : KV) ∈ CD.D.R := by
      rw [CD.P.hR]; exact Algebra.subset_adjoin (Or.inl hB)
    obtain ⟨z, hz, hc⟩ := h1 red t FV TD ek CD hGH _ _ hmem hw1
    refine ⟨z, hz, ?_⟩
    rw [← CD.q_S a z hc, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing, ofChartAlgebra, hsa]
  exact exists_homogeneous_lift_of_mem_closure (pieceAddSubgroup TD.T.Fb.G CD.D.Rb) _ CD.q hone hmul (torsorVar p CD.zc.C CD.P.J CD.P.numUnmatched) wL
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p CD.zc.C CD.P.J CD.P.numUnmatched) 𝒜 wS hlam hS w x hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GradedResidueMap
