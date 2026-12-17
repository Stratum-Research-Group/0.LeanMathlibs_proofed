import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsBallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StageSequences
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.PrependingSteps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isColoredSncScheme_cast {V : Scheme.{u}} {str : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))} {π : V.IdealSheafData}
    {s s' : ℕ} (h : s = s') (B : ℕ → Set V) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p str π (fun m : Fin s' => B m)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p str π (fun m : Fin s => B m) := by
  subst h
  exact hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) : IsLocallyNoetherian X.V := by
  have : IsNoetherianRing (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have : LocallyOfFiniteType X.str := X.crs.2.1
  exact LocallyOfFiniteType.isLocallyNoetherian X.str

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isWindowDataHomOfEq_of_smooth {A A1 : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} (hs : A1.1 = A.1) (g : A1.2.V ⟶ A.2.V) (hsm : Smooth g)
    (hπ : A1.2.π = A.2.π.comap g)
    (hB : ∀ (m : ℕ) (hm : m < A1.1), A1.2.B ⟨m, hm⟩ = g.base ⁻¹' A.2.B ⟨m, hs ▸ hm⟩)
    (hT : A1.2.Tm = A.2.Tm.comap g) (hr : A1.2.r0 = A.2.r0) (hstr : g ≫ A.2.str = A1.2.str) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsWindowDataHomOfEq hs A.2 A1.2 g := by
  obtain ⟨s, X⟩ := A
  obtain ⟨s1, X1⟩ := A1
  dsimp only at hs g hsm hπ hB hT hr hstr ⊢
  subst hs
  exact ⟨⟨hsm, hπ, fun m => hB m.1 m.2⟩, hT, hr, hstr⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.exists_isTowerStep_comap (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hPull : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealPullback.{u} p) {s0 : ℕ}
    {X0 X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {f : X1.V ⟶ X0.V} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 f) {I : X0.V.IdealSheafData} {Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants}
    {D : ℕ} {J K : X0.V.IdealSheafData} {A : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ν : A.2.V ⟶ X0.V}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep Tr X0 I Θ D J K A ν) :
    ∃ (X1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p A.1) (ν1 : X1'.V ⟶ X1.V) (g : X1'.V ⟶ A.2.V),
      IsPullback g ν1 ν f ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom A.2 X1' g ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep Tr X1 (I.comap f) Θ D (J.comap f) (K.comap f) ⟨A.1, X1'⟩ ν1 := by
  obtain ⟨hD, hJ, hA, hK, hN, hs, hπ, hT, hr, hn, hstr, hB⟩ := h
  have hBS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X0 J := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.supOnBallsIdeal_ballStable p s0 X0 I D J hJ
  obtain ⟨-, -, hZ3, hZ4, hZ5⟩ := (hR s0).2
  obtain ⟨hA1, hK'⟩ := hZ5 Θ X0 X1 f hf J hBS hA
  obtain ⟨hK1, hNB⟩ := hK' K hK
  have hPb : IsPullback (pullback.fst ν f) (pullback.snd ν f) ν f := IsPullback.of_hasPullback ν f
  obtain ⟨hNs, hWC⟩ := hNB A.2.V (pullback ν f) ν (pullback.snd ν f) (pullback.fst ν f) hN hPb
  have hBS1 := hZ4 X0 X1 f hf J hBS
  obtain ⟨-, -, hall⟩ := hZ3 Θ X1 (J.comap f) (K.comap f) hBS1 hA1 hK1
  obtain ⟨hcrs, -, hTc, hd⟩ := hall _ (pullback.snd ν f) hNs
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.windowDataOfBlowup X1 A.1 (pullback ν f) (pullback.snd ν f)
    (fun m => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr s0) Θ X1 (J.comap f) (pullback.snd ν f) m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isColoredSncScheme_cast hs _ hcrs) hTc hd,
    pullback.snd ν f, pullback.fst ν f, hPb, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨hD, hPull s0 X0 X1 f hf I D J hJ, hA1, hK1, hNs, hs, rfl, rfl, rfl, rfl, rfl, fun m => rfl⟩⟩
  · exact MorphismProperty.of_isPullback (P := @Smooth) hPb.flip hf.1.1
  · show X1.π.comap (pullback.snd ν f) = A.2.π.comap (pullback.fst ν f)
    rw [hπ, hf.1.2.1, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullback.condition]
  · intro m
    rw [hB m]
    exact (hWC m).symm
  · show X1.Tm.comap (pullback.snd ν f) = A.2.Tm.comap (pullback.fst ν f)
    rw [hT, hf.2.1, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullback.condition]
  · show X1.r0 = A.2.r0
    rw [hr, hf.2.2.1]
  · show pullback.fst ν f ≫ A.2.str = pullback.snd ν f ≫ X1.str
    rw [← hstr, ← hf.2.2.2, pullback.condition_assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isTowerStep_comap_unique (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hPull : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealPullback.{u} p)
    (hUniq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupBallIdealUnique.{u} p) {s0 s1 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s1} (hs : s1 = s0)
    {f : X1.V ⟶ X0.V} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsWindowDataHomOfEq hs X0 X1 f) {I : X0.V.IdealSheafData} {Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ}
    {J K : X0.V.IdealSheafData} {A : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ν : A.2.V ⟶ X0.V} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep Tr X0 I Θ D J K A ν)
    {J1 K1 : X1.V.IdealSheafData} {A1 : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ν1 : A1.2.V ⟶ X1.V}
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep Tr X1 (I.comap f) Θ D J1 K1 A1 ν1) :
    ∃ g : A1.2.V ⟶ A.2.V, IsPullback g ν1 ν f ∧ J1 = J.comap f ∧ K1 = K.comap f ∧
      (∀ m : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr s1) Θ X1 J1 ν1 m = g.base ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr s0) Θ X0 J ν m) ∧
      ∃ hs' : A1.1 = A.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsWindowDataHomOfEq hs' A.2 A1.2 g := by
  obtain ⟨-, hZ2, -, hZ4, hZ5⟩ := (hR s0).2
  subst hs
  have hf' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 f := hf
  obtain ⟨hD, hJ, hA, hK, hN, hs, hπ, hT, hr, hn, hstr, hB⟩ := h
  obtain ⟨-, hJ1, hA1, hK1, hN1, hs1, hπ1, hT1, hr1, -, hstr1, hB1⟩ := h1
  have eJ : J1 = J.comap f :=
    hUniq _ X1 (I.comap f) D J1 (J.comap f) hJ1 (hPull _ X0 X1 f hf' I D J hJ)
  subst eJ
  have hBS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X0 J := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.supOnBallsIdeal_ballStable p _ X0 I D J hJ
  obtain ⟨hA1', hK'⟩ := hZ5 Θ X0 X1 f hf' J hBS hA
  obtain ⟨hKc, hNB⟩ := hK' K hK
  have eK : K1 = K.comap f := (hZ2 Θ X1 (J.comap f) (hZ4 X0 X1 f hf' J hBS) hA1').unique hK1 hKc
  subst eK
  have hPb : IsPullback (pullback.fst ν f) (pullback.snd ν f) ν f := IsPullback.of_hasPullback ν f
  obtain ⟨hNs, -⟩ := hNB A.2.V (pullback ν f) ν (pullback.snd ν f) (pullback.fst ν f) hN hPb
  have : IsLocallyNoetherian A1.2.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData A1.2
  have : IsLocallyNoetherian A.2.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData A.2
  have : Smooth (pullback.fst ν f) := MorphismProperty.of_isPullback (P := @Smooth) hPb.flip hf'.1.1
  have : IsLocallyNoetherian (pullback ν f) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst ν f)
  obtain ⟨θ, hθ, hiso⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_iso_of_isNormalizedBlowup hN1 hNs
  have hc : (θ ≫ pullback.fst ν f) ≫ ν = ν1 ≫ f := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hθ]
  have hPg : IsPullback (θ ≫ pullback.fst ν f) ν1 ν f :=
    IsPullback.of_iso_pullback ⟨hc⟩ (asIso θ) rfl hθ
  obtain ⟨-, hWC⟩ := hNB A.2.V A1.2.V ν ν1 (θ ≫ pullback.fst ν f) hN hPg
  refine ⟨θ ≫ pullback.fst ν f, hPg, rfl, rfl, fun m => (hWC m).symm, hs1.trans hs.symm, ?_⟩
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isWindowDataHomOfEq_of_smooth
  · infer_instance
  · rw [hπ1, hπ, hf'.1.2.1, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hc]
  · intro m hm
    rw [hB1 ⟨m, hm⟩, hB]
    exact (hWC m).symm
  · rw [hT1, hT, hf'.2.1, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hc]
  · rw [hr1, hr, hf'.2.2.1]
  · rw [← hstr1, ← hstr, ← Category.assoc, hc, Category.assoc, hf'.2.2.2]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
