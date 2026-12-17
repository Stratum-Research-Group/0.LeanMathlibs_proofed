import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberProjection
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberReducedness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorAndLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.DimensionBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.EqualityOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.SaturatedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsBallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StageSequences
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunsFromBallSuprema
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.rootedRunExists_of_windowTowerExists (p : ℕ) [Fact p.Prime] (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorRegularOnParamZero.{u} p) (hPure : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorFiberPureDimensional.{u} p)
(hExp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsJetExponent.{u} p) (hTow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerExists.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p)
    (hKB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairBound.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsAdmissibleConstantsViaJets.{u} p := by
  intro Tr hR eps E _hFl _hQP
  obtain ⟨n, hnE, hnU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.rootTorsorDimensionBounded p E
  set e1 := max eps 1 with he1
  set nmax := n + 1 + e1 with hnmax
  set r0 := 2 * (nmax + 1) + 1 with hr0d
  have hr0 : 1 ≤ r0 := by omega
  let Er := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootedSetupOfRootTorsor (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorRegular_of_regularOnParamZero hReg) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorFiberConditions_of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.root_torsor_fiber_reduced _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.root_param_nonZeroDivisor_on_fiber hPure) E r0 hr0
  have hdEr : ∀ x : Er.EE, ringKrullDim (Er.EE.presheaf.stalk x) ≤ (nmax : WithBot ℕ∞) := fun x =>
    (hnU r0 hr0 x).trans (by exact_mod_cast (by omega : n ≤ nmax))
  obtain ⟨X0, e, he_s, he_π, he_Tm, he_r0, he_n⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_window_data_of_rooted_setup p Er nmax hdEr (by change 2 * nmax + 1 ≤ r0; omega)
  obtain ⟨h, hh⟩ := hExp Tr hR Er nmax hdEr (le_refl r0)
  set N := h + 3 with hN
  set L := r0 * (N - 1) + 1 with hL
  set L' := r0 * (N + 2 * h + 2) + 1 with hL'
  have hM1 : ∀ U : X0.V.affineOpens, X0.π.ideal U ^ (N - 1) ≤ ((Er.idealSupParamPow N).comap e.hom).ideal U := by
    intro U
    rw [he_π]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.principalIdealSheaf_pow_le_comap e.hom _ (N - 1) _ le_sup_right U
  obtain ⟨Θ1, D1, T1, J1, K1, hT1⟩ := hTow Tr hR 1 X0 _ (N - 1) hM1 L
  have hst := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.stage_eq_comap_of_isBlowupTower Tr hT1 L le_rfl
  let ρW1 : (T1.level L).2.V ⟶ Er.EE := T1.toBase L ≫ e.hom
  let O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.equalizerOpen ((Er.idealSupParamPow N).comap ρW1) ((Er.paramPowIdeal N).comap ρW1)
  let V1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.restrictWindowData (T1.level L).2 O
  let ρ1 : V1.V ⟶ Er.EE := O.ι ≫ ρW1
  have hover : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataOverRootedSetup Er N V1 ρ1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (O.ι ≫ T1.toBase L ≫ e.hom) ≫ Er.s = O.ι ≫ (T1.level L).2.str
      rw [Category.assoc, Category.assoc, he_s, hst.2.2]
    · change ((T1.level L).2.π).comap O.ι = _
      rw [hst.1, he_π, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc]
      all_goals rfl
    · change ((T1.level L).2.Tm).comap O.ι = _
      rw [hst.2.1, he_Tm, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc]
      all_goals rfl
    · change Er.I.comap ρ1 ≤ (Er.paramPowIdeal N).comap ρ1
      refine (Scheme.IdealSheafData.comap_mono ρ1 (le_sup_left : Er.I ≤ Er.idealSupParamPow N)).trans (le_of_eq ?_)
      exact (Scheme.IdealSheafData.comap_comp _ _ _).trans
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.comap_equalizerOpen _ _).trans (Scheme.IdealSheafData.comap_comp _ _ _).symm)
  have hoi : IsOpenImmersion (O.ι : O.toScheme ⟶ (T1.level L).2.V) := inferInstance
  obtain ⟨⟨Ka, Kb, hKab⟩, -⟩ := hK Er N h (by omega) (by omega) _ V1 ρ1 hover
  have hB2 := hKB Er N h (by omega) (by omega) _ V1 ρ1 hover Ka Kb hKab
  obtain ⟨Θ2, D2, T2, J2, K2, hT2⟩ := hTow Tr hR _ V1 (Ka * Kb) (N + 2 * h + 2) hB2 L'
  let ρ2 : (T2.level L').2.V ⟶ Er.EE := T2.toBase L' ≫ ρ1
  let κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants :=
    { eps := e1, nmax := nmax, r0 := r0, h := h, N := N, L := L, L' := L', Θ1 := Θ1, D1 := D1, Θ2 := Θ2, D2 := D2,
      E1 := fun _ => 0, E2 := fun _ => 0, n1 := 0, eS := 0, eJ := 0, N0 := 1, EA := fun _ => 0, Ed := fun _ => 0 }
  let U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er :=
    { X0 := X0, e0 := e.hom, T1 := T1, J1 := J1, K1 := K1, firstOpen := V1, ι := O.ι, Ka := Ka, Kb := Kb, I2 := Ka * Kb,
      T2 := T2, J2 := J2, K2 := K2, Ifff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.saturationSheaf (Er.I.comap ρ2) (ρ2.appTop Er.T') }
  refine ⟨κ, le_max_left _ _, ⟨⟨Er, pullback.fst _ _, pullback.snd _ _,
    ⟨⟨IsPullback.of_hasPullback _ _, rfl, rfl, rfl, rfl⟩, rfl⟩, ?_⟩, by change 1 + e1 ≤ nmax; omega, ?_⟩⟩
  · refine ⟨⟨le_max_right _ _, le_rfl, by change h + 3 ≤ N; omega, by change r0 * (N - 1) < L; omega,
      by change r0 * (N + 2 * h + 2) < L'; omega, le_rfl⟩, rfl, hh, U, ?_⟩
    refine ⟨inferInstance, he_s, he_π, he_Tm, he_r0, he_n, hT1, hoi, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.isWindowDataHom_restrictWindowData _ O, ?_, hKab,
      fun _ => rfl, hT2, fun W g => Iff.rfl⟩
    intro x
    change x ∈ Set.range O.ι.base ↔ _
    rw [Scheme.Opens.range_ι]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.mem_equalizerOpen_iff _ _ x
  · intro x
    have e2 : nmax - 1 - e1 = n := by omega
    change ringKrullDim _ ≤ ((nmax - 1 - e1 : ℕ) : WithBot ℕ∞)
    rw [e2]
    exact hnE x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.rootedRunExists_of_existsSupOnBallsIdeal (p : ℕ) [Fact p.Prime] (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorRegularOnParamZero.{u} p)
    (hPure : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorFiberPureDimensional.{u} p) (hExp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsJetExponent.{u} p) (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsSupOnBallsIdeal.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p)
    (hKB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairBound.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsAdmissibleConstantsViaJets.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.rootedRunExists_of_windowTowerExists p hReg hPure hExp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerExists_of_supOnBalls p hEx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.supOnBallsIdeal_ballStable p)) hK hKB

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunsFromBallSuprema
