import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FlatnessInduction
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.FlatTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem flatness {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBD : GlobalFrames.BreaksDeckGroup k p) (hQuotientTower : quotientTower k p) (hQuotientPropertyDatum : quotientPropertyDatum k p) (hFE : fiberExtension k p)
    (hTL : towerOfExtensions.{u} p) (hBE : largeExtension k) : flatTensor k p := by
  intro j P _ _ _ G β hH hfin
  suffices H : ∀ (n : ℕ) (β : Fin j → G.O), PropertyDatum k p G β → (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)).Finite →
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)).ncard = n →
      ∃ (r : ℕ) (w : Fin j → series j P) (β' : Fin j → G.O), IsTower p r w ∧
        (∀ m, (β m : series j P) = subst w (β' m : series j P)) ∧ PropertyDatum k p G β' ∧
        ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q), iso i →
          ∀ a a' : Fin j → Q, IsInDomain a → IsInDomain a' →
          (∀ m, evalAt a (map i (β' m : series j P)) = evalAt a' (map i (β' m : series j P))) → a = a' from
    H _ β hH hfin rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β hH hfin hn
    have hP := hH.big
    have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
    have : CharP P p := FiberExtension.charP_of_charP k P p
    have hMx : IsMaximallyComplete P := ⟨hP.ac, hP.sph, hP.onto⟩
    by_cases h0 : (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)) ⊆ {0}
    · refine ⟨0, fun m => X m, β, tower_zero_X p, fun m => by rw [subst_self]; rfl, hH, ?_⟩
      intro Q _ _ _ i hi a a' ha ha' h
      exact injective_base G β hH hFE hBE h0 Q i hi a a' ha ha' h
    · obtain ⟨a, haF, ha0⟩ := Set.not_subset.1 h0
      obtain ⟨r, w, β₁, hwT, hfac, hH1, hfin1, hlt⟩ :=
        exists_succ G β hH hBD hQuotientTower hQuotientPropertyDatum hFE hTL hfin haF (fun h => ha0 (Set.mem_singleton_iff.2 h))
      obtain ⟨r', w', β', hw'T, hfac', hH', hinj⟩ := ih _ (hn ▸ hlt) β₁ hH1 hfin1 rfl
      have hTw := hTL j P hMx r w hwT
      have hTw' := hTL j P hMx r' w' hw'T
      refine ⟨r + r', fun m => subst w (w' m), β', hTw.2.2.1 r' w' hw'T, fun m => ?_, hH', hinj⟩
      rw [hfac m, hfac' m, subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun m => (hTw'.1.1 m).2)
        (hasSubst_of_constantCoeff_zero fun m => (hTw.1.1 m).2)]

end Desingularization.SemistableReduction.RegularModels.HullDynamics
