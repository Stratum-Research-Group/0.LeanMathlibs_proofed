import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.ResidueFunctionOfUnits
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin (unitMonomial units_map_unitMonomial unitMonomial_mul IsGradedEvaluation)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}
variable {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}
  (S : PolydiscData V F₀ N X' P)
  {E : K' → LaurentPowerSeries p O S.c.n l} (hE : IsLaurentRepresentation S E) (hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v)
  (hEvS : ∀ q : PolydiscPoint p O S.c.n l, IsOpenUnitBallPoint V q.1 q.2.1 → ∀ ξ : WittVector p O, IsDistinguished V ξ →
    q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
    ∃ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e)
  (hd0 : IsDistinguished V ((constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h)))
include hE hRaL hEvS hd0

theorem residueFunction_add {a b : K'} (ha : a ∈ S.chartRing) (hb : b ∈ S.chartRing) (t : Fin l → (ResidueField V)ˣ) :
    residueFunction V E (a + b) t = residueFunction V E a t + residueFunction V E b t := by
  obtain ⟨e, -, himg⟩ := exists_isEvalAt_evalLaurent S hE hRaL hEvS hd0 (fun i => liftResidueUnit V (t i))
  rw [residueFunction_eq_wittResidue_liftResidueUnit S, residueFunction_eq_wittResidue_liftResidueUnit S, residueFunction_eq_wittResidue_liftResidueUnit S, ← map_add]
  apply wittResidue_eq_of_algebraMap_eq V hd0
  rw [map_add, map_add, ← himg a ha, ← himg b hb, ← himg (a + b) (S.chartRing.add_mem ha hb)]
  exact map_add e ⟨a, hRaL ha⟩ ⟨b, hRaL hb⟩

theorem residueFunction_mul {a b : K'} (ha : a ∈ S.chartRing) (hb : b ∈ S.chartRing) (t : Fin l → (ResidueField V)ˣ) :
    residueFunction V E (a * b) t = residueFunction V E a t * residueFunction V E b t := by
  obtain ⟨e, -, himg⟩ := exists_isEvalAt_evalLaurent S hE hRaL hEvS hd0 (fun i => liftResidueUnit V (t i))
  rw [residueFunction_eq_wittResidue_liftResidueUnit S, residueFunction_eq_wittResidue_liftResidueUnit S, residueFunction_eq_wittResidue_liftResidueUnit S, ← map_mul]
  apply wittResidue_eq_of_algebraMap_eq V hd0
  rw [map_mul, map_mul, ← himg a ha, ← himg b hb, ← himg (a * b) (S.chartRing.mul_mem ha hb)]
  exact map_mul e ⟨a, hRaL ha⟩ ⟨b, hRaL hb⟩

theorem residueFunction_one (t : Fin l → (ResidueField V)ˣ) : residueFunction V E 1 t = 1 := by
  obtain ⟨e, -, himg⟩ := exists_isEvalAt_evalLaurent S hE hRaL hEvS hd0 (fun i => liftResidueUnit V (t i))
  rw [residueFunction_eq_wittResidue_liftResidueUnit S, ← map_one (wittResidue V)]
  apply wittResidue_eq_of_algebraMap_eq V hd0
  rw [← himg 1 S.chartRing.one_mem, map_one, map_one]
  exact map_one e

theorem residueFunction_eq_mul_unitMonomial_of_mem_piece (dd : Fin l → ℤ) {a : K'} (ha : a ∈ S.chartRing) (had : a ∈ X'.F.G.pc dd) (t : Fin l → (ResidueField V)ˣ) :
    residueFunction V E a t = residueFunction V E a 1 * (unitMonomial t (Finsupp.equivFunOnFinite.symm dd) : ResidueField V) := by
  set d := Finsupp.equivFunOnFinite.symm dd
  set γ : Fin l → Oˣ := fun i => liftResidueUnit V (t i) with hγ
  obtain ⟨e, he, himg⟩ := exists_isEvalAt_evalLaurent S hE hRaL hEvS hd0 γ
  obtain ⟨e1, he1, himg1⟩ := exists_isEvalAt_evalLaurent S hE hRaL hEvS hd0 1
  have hv : ∀ i, X'.v i ≠ 0 := fun i => X'.indep.ne_zero i
  obtain ⟨b, hb, hab⟩ := exists_eq_mul_unitMonomial_of_mem_piece S.c hv X'.F.G X'.deg0 X'.degv (hRaL ha) dd had
  have h1 := map_mul_unitMonomial S.c hv e (hRaL ha) hb d hab
  have h2 := map_mul_unitMonomial S.c hv e1 (hRaL ha) hb d hab
  have hB := eq_of_forall_toExtensionField_eq S.c X'.v e e1 (fun a' hs => by
    obtain ⟨s, hsq⟩ := Ideal.Quotient.mk_surjective (S.c.fch.ι a')
    exact (he.1 a' s hsq hs).trans (he1.1 a' s hsq hs).symm) b hb
  let f : WittVector p O →* UntiltField V ((constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h)) :=
    ((algebraMap (UntiltRing V ((constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h))) (UntiltField V ((constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h)))).comp
      (Ideal.Quotient.mk (Ideal.span {(constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h)}))).toMonoidHom
  have hU : (fun i => Units.map e.toMonoidHom (varUnits S.c hv i)) =
      (fun i => Units.map e1.toMonoidHom (varUnits S.c hv i)) *
        (fun i => Units.map f (Units.map (WittVector.teichmuller p) (γ i))) := by
    funext i
    ext
    show e ⟨X'.v i, var_mem_laurentSubalgebra S.c i⟩ = e1 ⟨X'.v i, var_mem_laurentSubalgebra S.c i⟩ * f (WittVector.teichmuller p (γ i : O))
    have ev := he.2 i (var_mem_laurentSubalgebra S.c i)
    have ev1 := he1.2 i (var_mem_laurentSubalgebra S.c i)
    rw [ev, ev1]
    simp only [f, centerTorusPoint, Pi.one_apply, Units.val_one, mul_one, map_mul, MonoidHom.coe_coe, RingHom.coe_comp,
      Function.comp_apply, RingHom.toMonoidHom_eq_coe]
  have hEvalEq : e ⟨a, hRaL ha⟩ =
      e1 ⟨a, hRaL ha⟩ * f ((unitMonomial (fun i => Units.map (WittVector.teichmuller p) (γ i)) d : _) : WittVector p O) := by
    have hB' : e ⟨b, chartSubalgebraAwayMonomial_le_laurentSubalgebra S.c X'.v hb⟩ = e1 ⟨b, chartSubalgebraAwayMonomial_le_laurentSubalgebra S.c X'.v hb⟩ := hB
    rw [h1, h2, hB', hU, unitMonomial_mul, Units.val_mul, mul_assoc]
    congr 2
    rw [← units_map_unitMonomial, Units.coe_map]
  have hi : e ⟨a, hRaL ha⟩ = _ := himg a ha
  have hi1 : e1 ⟨a, hRaL ha⟩ = _ := himg1 a ha
  rw [hi, hi1] at hEvalEq
  have hres : wittResidue V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.evalLaurent (E a) (centerTorusPoint S.c.n γ)) = wittResidue V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.evalLaurent (E a) (centerTorusPoint S.c.n 1) *
      ((unitMonomial (fun i => Units.map (WittVector.teichmuller p) (γ i)) d : (WittVector p O)ˣ) : WittVector p O)) := by
    apply wittResidue_eq_of_algebraMap_eq V hd0
    rw [map_mul, map_mul]
    exact hEvalEq
  rw [map_mul] at hres
  have hw : wittResidue V ((unitMonomial (fun i => Units.map (WittVector.teichmuller p) (γ i)) d : _) : WittVector p O) =
      (unitMonomial t d : ResidueField V) := by
    have key : ∀ u : (WittVector p O)ˣ, wittResidue V ↑u = ↑(Units.map (wittResidue V).toMonoidHom u) := fun u => rfl
    rw [key, units_map_unitMonomial]
    congr 2
    funext i
    ext
    simp [γ, wittResidue_teichmuller, liftResidueUnit, (Ideal.Quotient.mk_surjective ((t i : ResidueField V))).choose_spec]
  rw [residueFunction_eq_wittResidue_liftResidueUnit S, hres, hw]
  congr 1
  rw [← residueFunction_residueUnits S hE hEvS hd0 1 a, residueUnits_one]

theorem isGradedEvaluation_residueFunction : IsGradedEvaluation S.chartRing X'.F.G (residueFunction V E) :=
  ⟨fun _ ha _ hb t => residueFunction_add S hE hRaL hEvS hd0 ha hb t, fun _ ha _ hb t => residueFunction_mul S hE hRaL hEvS hd0 ha hb t,
    residueFunction_one S hE hRaL hEvS hd0, fun dd _ ha had t => residueFunction_eq_mul_unitMonomial_of_mem_piece S hE hRaL hEvS hd0 dd ha had t, S.inv⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
