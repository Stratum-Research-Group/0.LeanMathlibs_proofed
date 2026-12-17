import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFiberCard
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem flatteningTower_of_quotientIsTower {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hQuotientIsTower : QuotientIsTower k p) (hQuotientHomogeneous : QuotientHomogeneous k p) (hFE : FibersUnderBaseChange k p)
    (hTL : TowerProperties.{u} p) (hBE : ExistsBigIsometricExtension k) : FlatteningTower k p := by
  intro j P _ _ _ G β hH hfin
  suffices H : ∀ (n : ℕ) (β : Fin j → G.O), Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β → (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite →
      (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).ncard = n →
      ∃ (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (β' : Fin j → G.O), IsArtinSchreierTower p r w ∧
        (∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst w (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β' ∧
        ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q), IsIsometric i →
          ∀ a a' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
          (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map i (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) → a = a' from
    H _ β hH hfin rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β hH hfin hn
    have hP := hH.big
    have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
    have : CharP P p := DeckSetTranslation.charP_of_algebra k P p
    have hMx : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
    by_cases h0 : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ {0}
    · refine ⟨0, fun m => X m, β, isArtinSchreierTower_zero_X p, fun m => by rw [subst_self]; rfl, hH, ?_⟩
      intro Q _ _ _ i hi a a' ha ha' h
      exact eq_of_evalTsum_map_eq_of_isIsometric G β hH hFE hBE h0 Q i hi a a' ha ha' h
    · obtain ⟨a, haF, ha0⟩ := Set.not_subset.1 h0
      obtain ⟨r, w, β₁, hwT, hfac, hH1, hfin1, hlt⟩ :=
        exists_isArtinSchreierTower_ncard_fiber_lt G β hH hBD hQuotientIsTower hQuotientHomogeneous hFE hTL hfin haF (fun h => ha0 (Set.mem_singleton_iff.2 h))
      obtain ⟨r', w', β', hw'T, hfac', hH', hinj⟩ := ih _ (hn ▸ hlt) β₁ hH1 hfin1 rfl
      have hTw := hTL j P hMx r w hwT
      have hTw' := hTL j P hMx r' w' hw'T
      refine ⟨r + r', fun m => subst w (w' m), β', hTw.2.2.1 r' w' hw'T, fun m => ?_, hH', hinj⟩
      rw [hfac m, hfac' m, subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun m => (hTw'.1.1 m).2)
        (hasSubst_of_constantCoeff_zero fun m => (hTw.1.1 m).2)]

end Desingularization.LogResolution.FiberSystems
