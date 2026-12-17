import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.AdmissibilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.ChainSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.NowhereDenseFamilies
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.Support
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.SmoothIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.FiniteFamilies
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isDomain_of_perfectValuation {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) :
    IsDomain O := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isLocalRing_of_perfectValuation Vp
  have : NoZeroDivisors O := ⟨fun {a b} h => by
    have h' := congrArg Vp.v h
    rw [map_mul, map_zero, mul_eq_zero] at h'
    exact h'.imp (Vp.eq_zero a) (Vp.eq_zero b)⟩
  exact NoZeroDivisors.to_isDomain O

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.genericPointMapsInto_tilt {s : ℕ} {S : Type u} [CommRing S] {n : ℕ} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (L : Fin s → Finset (Fin n))
    (hL : ∀ m, L m ⊆ C.xs) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [IsDomain O]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O) (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GenericPointMapsInto (tb.point τb) (⋃ m, tb.colour C L m)ᶜ := by
  intro hmem
  obtain ⟨m', hm'⟩ := Set.mem_iUnion.mp hmem
  have hpt : tb.e.hom.base ((tb.point τb).base (genericPoint (Spec (CommRingCat.of O)))) =
      (Spec.map (CommRingCat.ofHom τb)).base (genericPoint (Spec (CommRingCat.of O))) := by
    rw [← Scheme.Hom.comp_apply]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hm2 : tb.e.hom.base ((tb.point τb).base (genericPoint (Spec (CommRingCat.of O)))) ∈
      ⋃ l ∈ L m', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p C l := hm'
  rw [hpt] at hm2
  obtain ⟨l, hl, hz⟩ := Set.mem_iUnion₂.mp hm2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.mem_zeroLocus_spec_iff] at hz
  have hz' : τb (Ideal.Quotient.mk _ (C.coord l)) ∈ (genericPoint (Spec (CommRingCat.of O))).asIdeal := hz
  rw [genericPoint_eq_bot_of_affine] at hz'
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (C.coord l) = 0 := (Ideal.mem_bot).mp hz'
  apply ht.1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  rw [h0, zero_pow]
  have := C.α_pos l (hL m' hl)
  omega

variable (p) in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.blowupCentersFamilyExist : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BlowupCentersFamilyExist.{u} p := by
  intro s T hT ι _ S _ n C L tb Jb hLxs hsnc m hdim
  have hF := fun k => hT.1 (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k) (hsnc k)
  choose G hG hGi using hF
  have hnoeth : ∀ k, IsNoetherian (tb k).Vb.X := fun k => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackIntegralClosure.isLocallyNoetherian_variety p (tb k).Vb
    have := (tb k).Vb.qc
    have := QuasiCompact.compactSpace_of_compactSpace (tb k).Vb.s
    exact ⟨⟩
  have hB := fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isNowhereDense_iUnion_fin ((tb k).colour (C k) (L k)) (hsnc k).1.1
  obtain ⟨A, hA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.exists_blowupCenters_family (p := p) (fun k => (tb k).Vb.X) (fun k => (tb k).Vb.reduced)
    (fun k => (T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)).toTowerOfBlowups)
    (fun k => ⋃ n, (tb k).colour (C k) (L k) n) (fun k => (hB k).1) (fun k => (hB k).2)
    (fun k i => by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isNowhereDense_of_subset_compl (((T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)).c i).support.isClosed)
        (hGi k i).2.2.2.2.1 ?_
      intro y hy hyG
      have h1 : ((T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)).p i).base y ∈ (G k : Set (tb k).Vb.X) := hyG
      rw [hG k] at h1
      exact h1 ((hGi k i).1 hy))
    (fun k i => (hGi k i).1)
    (fun k i => by have := (hGi k i).2.2.1; infer_instance) m
  choose K hK hKs hKn using hA
  refine ⟨fun i => A i, fun k => ⟨K k, 1, one_pos, hKs k, ?_, ?_⟩⟩
  · refine ⟨_, _, 𝟙 _, hK k, Category.id_comp _, inferInstance, fun y => ?_, ⊤, by simp, inferInstance, by simp⟩
    obtain ⟨hreg, -⟩ := ((hGi k m).2.2.2.2.2.2.2.2 (hdim k)).1 y
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
  · intro O _ _ _ Vp hac hsf τb htp
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isDomain_of_perfectValuation Vp
    have gen := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.genericPointMapsInto_tilt (C k) (L k) (hLxs k) (tb k) Vp τb htp
    have hl := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.tower_lift_unique p s T hT (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k) (hsnc k) O Vp ((tb k).point τb) gen i
    choose ρs hρs using fun i => (hl i).exists
    have hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.IsCompatibleChain (T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)).toTowerOfBlowups ρs := fun i =>
      (hl i).unique (by rw [Category.assoc, (T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)).π_p, hρs]) (hρs i)
    have hc : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)) i ((tb k).point τb) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (ρs i) ((T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)).c i) := by
      intro i
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm
      have hset : {r | ∃ ρ' : Spec (CommRingCat.of O) ⟶ (T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)).Y i,
          ρ' ≫ (T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)).p i = (tb k).point τb ∧
            r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ' ((T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)).c i)} =
          {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (ρs i) ((T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)).c i)} := by
        ext r
        constructor
        · rintro ⟨ρ', h1, rfl⟩
          rw [(hl i).unique h1 (hρs i)]
          rfl
        · intro hr
          exact ⟨ρs i, hρs i, hr⟩
      rw [hset, csSup_singleton]
    have hK' := hKn k O Vp ρs hch
    rw [hρs 0] at hK'
    rw [hK', pow_one, Fin.prod_univ_eq_prod_range
      (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T (tb k).Vb ((tb k).colour (C k) (L k)) (Jb k)) i ((tb k).point τb) ^ A i) m]
    exact Finset.prod_congr rfl fun i _ => by rw [hc i]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.FiniteFamilies
