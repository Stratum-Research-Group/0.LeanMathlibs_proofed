import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.ResidueFunction
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.ResidueUnitLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.CoordinateUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.CoordinateUnitsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.TorusPointEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.WittVectorResidue
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.WittVectorResidueSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.ResidueFunctionOnPieces
open AddMonoidAlgebra
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P)
  {E : K' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O S.c.n l} (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsLaurentRepresentation S E) (hRaL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v)
  (hEvS : ∀ q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V q.1 q.2.1 → ∀ ξ : WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ →
    q.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) ∈ Ideal.span {ξ} →
    ∃ e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v q ξ e.toRingHom)
  (hd0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.constantCoeffAlgHom S.c.n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h)))
include hE hRaL hEvS hd0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueFunction_eq_mul_unitMonomial_of_mem_piece (dd : Fin l → ℤ) {a : K'} (ha : a ∈ S.toricChartRing) (had : a ∈ X'.F.G.pc dd) (t : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueField V)ˣ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueFunction V E a t = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueFunction V E a 1 * (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial t (Finsupp.equivFunOnFinite.symm dd) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueField V) := by
  set d := Finsupp.equivFunOnFinite.symm dd
  set γ : Fin l → Oˣ := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.liftResidueUnit V (t i) with hγ
  obtain ⟨e, he, himg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.exists_isEvalAt_laurentValue S hE hRaL hEvS hd0 γ
  obtain ⟨e1, he1, himg1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.exists_isEvalAt_laurentValue S hE hRaL hEvS hd0 1
  have hv : ∀ i, X'.v i ≠ 0 := fun i => X'.indep.ne_zero i
  obtain ⟨b, hb, hab⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.exists_eq_mul_unitMonomial_of_mem_piece S.c hv X'.F.G X'.deg0 X'.degv (hRaL ha) dd had
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.map_eq_map_mul_unitMonomial S.c hv e.toRingHom (hRaL ha) hb d hab
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.map_eq_map_mul_unitMonomial S.c hv e1.toRingHom (hRaL ha) hb d hab
  have hB := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.eq_of_forall_sectionToField_eq S.c X'.v e e1 (fun s hs => by exact (he.1 s hs).trans (he1.1 s hs).symm) b hb
  let f : WittVector p O →* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.constantCoeffAlgHom S.c.n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h)) :=
    ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.constantCoeffAlgHom S.c.n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.constantCoeffAlgHom S.c.n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h)))).comp
      (Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.constantCoeffAlgHom S.c.n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h)}))).toMonoidHom
  have hU : (fun i => Units.map e.toRingHom.toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnitsInSubring S.c hv i)) =
      (fun i => Units.map e1.toRingHom.toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinateUnitsInSubring S.c hv i)) *
        (fun i => Units.map f (Units.map (WittVector.teichmuller p) (γ i))) := by
    funext i
    ext
    show e ⟨X'.v i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinate_mem_laurentSubalgebra S.c i⟩ = e1 ⟨X'.v i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinate_mem_laurentSubalgebra S.c i⟩ * f (WittVector.teichmuller p (γ i : O))
    have ev := he.2 i (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinate_mem_laurentSubalgebra S.c i)
    have ev1 := he1.2 i (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.coordinate_mem_laurentSubalgebra S.c i)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at ev ev1
    rw [ev, ev1]
    simp only [f, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.centerTorusPoint, Pi.one_apply, Units.val_one, mul_one, map_mul, MonoidHom.coe_coe, RingHom.coe_comp,
      Function.comp_apply, RingHom.toMonoidHom_eq_coe]
  have hmain : e.toRingHom ⟨a, hRaL ha⟩ =
      e1.toRingHom ⟨a, hRaL ha⟩ * f ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (fun i => Units.map (WittVector.teichmuller p) (γ i)) d : _) : WittVector p O) := by
    have hB' : e.toRingHom ⟨b, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv_le_laurentSubalgebra S.c X'.v hb⟩ = e1.toRingHom ⟨b, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.adjoinWithUniformizerInv_le_laurentSubalgebra S.c X'.v hb⟩ := hB
    rw [h1, h2, hB', hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial_mul, Units.val_mul, mul_assoc]
    congr 2
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.units_map_unitMonomial, Units.coe_map]
  have hi : e.toRingHom ⟨a, hRaL ha⟩ = _ := himg a ha
  have hi1 : e1.toRingHom ⟨a, hRaL ha⟩ = _ := himg1 a ha
  rw [hi, hi1] at hmain
  have hres : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (E a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.centerTorusPoint S.c.n γ)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (E a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.centerTorusPoint S.c.n 1) *
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (fun i => Units.map (WittVector.teichmuller p) (γ i)) d : (WittVector p O)ˣ) : WittVector p O)) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_eq_of_algebraMap_eq V hd0
    rw [map_mul, map_mul]
    exact hmain
  rw [map_mul] at hres
  have hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial (fun i => Units.map (WittVector.teichmuller p) (γ i)) d : _) : WittVector p O) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial t d : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueField V) := by
    have key : ∀ u : (WittVector p O)ˣ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V ↑u = ↑(Units.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V).toMonoidHom u) := fun u => rfl
    rw [key, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.units_map_unitMonomial]
    congr 2
    funext i
    ext
    simp [γ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_teichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.liftResidueUnit, (Ideal.Quotient.mk_surjective ((t i : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueField V))).choose_spec]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueFunction_eq_wittVectorResidue_liftResidueUnit S, hres, hw]
  congr 1
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueFunction_residueUnits S hE hEvS hd0 1 a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueUnits_one]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.ResidueFunctionOnPieces
