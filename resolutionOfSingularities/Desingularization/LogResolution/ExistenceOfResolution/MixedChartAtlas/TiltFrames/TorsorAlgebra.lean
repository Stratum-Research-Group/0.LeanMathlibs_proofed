import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MixedAtlasResidueMaps
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra
universe u

section

variable (p : ℕ) [Fact p.Prime]

section
variable {n : ℕ} {S : Type u} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.zmodToChartQuotient (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : ZMod p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C :=
  (Ideal.Quotient.lift (Ideal.span {((p : ℕ) : ℤ)}) (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) (fun a ha => by
    have hp : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i}))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [hp])).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.torsorDenominator (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (J : Finset (Fin n)) (r' : ℕ) : MvPolynomial (↥J ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) :=
  (∏ i : ↥J, MvPolynomial.X (Sum.inl i)) * ∏ e : Fin r', MvPolynomial.X (Sum.inr e)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (J : Finset (Fin n)) (r' : ℕ) : Type u := Localization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.torsorDenominator p C J r')

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ofChartRing (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (J : Finset (Fin n)) (r' : ℕ) (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra p C J r' :=
  algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ s : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C) : MvPolynomial (↥J ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.torsorVar (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (J : Finset (Fin n)) (r' : ℕ) (v : ↥J ⊕ Fin r') : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra p C J r' :=
  algebraMap _ _ (MvPolynomial.X v : MvPolynomial (↥J ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.residueFieldToTorsorAlgebra {kb : Type u} [Field kb] (ek : kb →+* ZMod p) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (J : Finset (Fin n)) (r' : ℕ) :
    kb →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra p C J r' :=
  (algebraMap (MvPolynomial (↥J ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra p C J r')).comp
    (MvPolynomial.C.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.zmodToChartQuotient p C).comp ek))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra
