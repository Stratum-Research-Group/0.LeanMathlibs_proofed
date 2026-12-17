import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapsAndSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SecondHalves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.StageMorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRuns
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.colour_eq_boundary_of_one_colour (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p 1) (m : Fin 1) : X.B m = (X.π.support : Set X.V) := by
  have hU : (⋃ n, X.B n) = (X.π.support : Set X.V) := X.crs.2.2.2.2.2.2.2.2.2.1
  rw [← hU]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    exact ⟨m, hx⟩
  · rintro ⟨n, hn⟩
    rwa [Subsingleton.elim m n]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.rootedRunPullback_of_components {p : ℕ} [Fact p.Prime] (hUP1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsRootTorsorAndLift.{u} p) (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p)
    (hDim : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.RootTorsorDimensionBoundOfSmooth.{u} p) (hCU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.CodimEqOfRootTorsor.{u} p) (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.CodimEqOfRootedSetupHom.{u} p) (hPC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalIdealSheafComap.{u})
    (hMC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapMulIdealSheaf.{u}) (hFL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.FlatLocalEqualityIff.{u} p) (hOC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.WindowDataRestrictsToOpens.{u} p) (hSat : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.SaturationSheafExists.{u})
    (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IdealPairConditionComap.{u} p) (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ExponentConditionComap.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.AdmissibleConstantsPullbackViaJets.{u} p := by
  intro Tr hR κ E E' f hfE hn hqp hA
  obtain ⟨n, hn, hsm⟩ := hn
  obtain ⟨⟨Er, q, t, ⟨hup, hcE⟩, hOK, hr0, hexp, U, hU⟩, hroom, hdimE⟩ := hA
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hOK
  obtain ⟨Er', q', t', hr0', hup'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.exists_rootTorsor hUP1 hCU E' κ.r0 (by omega)
  have hrr : Er'.r0 = Er.r0 := hr0'.trans hr0.symm
  obtain ⟨f', -, hf', -⟩ := hUP1.2 E E' f hfE Er q t Er' q' t' hrr hup hup'.1
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.codim_eq_or_eq_top hCM f' hf'
  have hdim' : ∀ x : Er'.EE, ringKrullDim (Er'.EE.presheaf.stalk x) ≤ ((κ.nmax : ℕ) : WithBot ℕ∞) := by
    intro x
    refine (hDim E E' f n (κ.nmax - 1 - κ.eps) hfE hsm hdimE Er' q' t' hup'.1 x).trans ?_
    exact_mod_cast (by omega : κ.nmax - 1 - κ.eps + n + 1 ≤ κ.nmax)
  obtain ⟨X0', e, hes, hπ', hTm', hr', hn'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_window_data_of_rooted_setup p Er' κ.nmax hdim' (by rw [hr0']; omega)
  obtain ⟨hiso, hstr0, hπ0, hTm0, hr00, hn0, hT1, hιo, hιD, hrg, hK12, hI2, hT2, hsat⟩ := hU
  have : Smooth f' := hf'.1
  let g : X0'.V ⟶ U.X0.V := e.hom ≫ f' ≫ inv U.e0
  have hge : g ≫ U.e0 = e.hom ≫ f' := by simp [g]
  have hpi : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap f' =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er'.boundaryFunction}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_boundaryIdeal hPC f' hf'
  have hπg : X0'.π = U.X0.π.comap g := by
    rw [hπ0, ← Scheme.IdealSheafData.comap_comp, hge, Scheme.IdealSheafData.comap_comp, hpi]
    exact hπ'
  have hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom U.X0 X0' g := by
    refine ⟨⟨inferInstance, hπg, ?_⟩, ?_, hr'.trans (hr0'.trans hr00.symm), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.spec_localIntegers_hom_ext _ _⟩
    · intro m
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.colour_eq_boundary_of_one_colour, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.colour_eq_boundary_of_one_colour, hπg, Scheme.IdealSheafData.support_comap]
      rfl
    · rw [hTm0, ← Scheme.IdealSheafData.comap_comp, hge, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_span_rootParameter hPC f' hf', hTm']
  have hI1 : ((Er.idealSupParamPow κ.N).comap U.e0).comap g = (Er'.idealSupParamPow κ.N).comap e.hom := by
    rw [← Scheme.IdealSheafData.comap_comp, hge, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_interiorIdealPow hPC f' hf']
  obtain ⟨⟨T1', J1', K1', hT1'⟩, hii⟩ := hTP Tr hR 1 U.X0 X0' g hg _ κ.L κ.Θ1 κ.D1 U.T1 U.J1 U.K1 hT1
  obtain ⟨fs, hfs0, hsq⟩ := hii T1' J1' K1' hT1'
  obtain ⟨hgL, hrhoL⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stages_comap hg hT1 hT1' fs hfs0 (fun j hj => ⟨(hsq j hj).1, (hsq j hj).2.2.2⟩) κ.L
    (Nat.lt_succ_self _)
  have hTPE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.WindowTowerPullbackExists Tr := fun s0 X0 X1 f hf I L Θ D T J K hT =>
    (hTP Tr hR s0 X0 X1 f hf I L Θ D T J K hT).1
  have hYπ : (U.T1.level κ.L).2.π = Er.boundaryIdeal.comap U.firstTowerToBase := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stage_boundary_eq_comap hT1 κ.L le_rfl, hπ0, ← Scheme.IdealSheafData.comap_comp]
    rfl
  have hρ : (T1'.toBase κ.L ≫ e.hom) ≫ f' = fs ⟨κ.L, Nat.lt_succ_self _⟩ ≫ U.firstTowerToBase := by
    rw [Category.assoc, ← hge, ← Category.assoc, ← hrhoL, Category.assoc]
    rfl
  have H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IsSecondHalf Tr κ Er (U.T1.level κ.L).2 U.firstTowerToBase U.firstOpen U.ι U.Ka U.Kb U.I2 U.T2 U.J2 U.K2 U.Ifff :=
    ⟨hιo, hιD, hrg, hK12, hI2, hT2, hsat⟩
  obtain ⟨V1', ι', Ka', Kb', I2', T2', J2', K2', Ifff', hι', hιD', hrg', hK', hI2', hT2', hsat'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.secondHalf_comap_of_stages hTPE hPC hMC hFL hOC hSat hK f' hf' hrr hc κ (by omega) h3 (U.T1.level κ.L) (T1'.level κ.L)
      (fs ⟨κ.L, Nat.lt_succ_self _⟩) hgL U.firstTowerToBase (T1'.toBase κ.L ≫ e.hom) hρ hYπ U.firstOpen U.ι U.Ka U.Kb U.I2 U.T2 U.J2 U.K2
      U.Ifff H
  refine ⟨Er', q', t', hup', ⟨h1, h2, h3, h4, h5, h6⟩, hr0', hX Er Er' f' hf' hrr hc κ.h hexp,
    ⟨X0', e.hom, T1', J1', K1', V1', ι', Ka', Kb', I2', T2', J2', K2', Ifff'⟩, ?_⟩
  refine ⟨inferInstance, hes, hπ', hTm', hr'.trans hr0', hn', ?_, hι', hιD', hrg', hK', hI2', hT2', hsat'⟩
  rw [← hI1]
  exact hT1'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRuns
