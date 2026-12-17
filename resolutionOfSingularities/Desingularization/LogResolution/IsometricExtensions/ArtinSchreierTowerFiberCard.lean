import Desingularization.LogResolution.IsometricExtensions.FreeAutGroupOfFinite
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber

section
variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma exists_isArtinSchreierTower_ncard_fiber_lt [CharP k p] [Fact p.Prime] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β)
    (hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hQuotientIsTower : QuotientIsTower k p) (hQuotientHomogeneous : QuotientHomogeneous k p) (hFE : FibersUnderBaseChange k p)
    (hTL : TowerProperties.{u} p) (hfin : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite) {a : Fin j → P}
    (haF : a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ha0 : a ≠ 0) :
    ∃ (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (β₁ : Fin j → G.O), IsArtinSchreierTower p r w ∧
      (∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst w (β₁ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β₁ ∧
      (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β₁ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite ∧
      (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β₁ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).ncard < (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).ncard := by
  have hP := hH.big
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := DeckSetTranslation.charP_of_algebra k P p
  have hMx : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => (G.O_eq _).1 (β m).2
  obtain ⟨Δ, ρ, hρa, hΔfin, hone, hne, hiff, hfree, hhom⟩ := hBD j P G β hH a haF ha0
  have hρ1 : ρ < 1 := hρa.trans_lt (norm_lt_one_of_inOpenUnitPolydisc haF.1)
  have hFG : IsFreeAutGroup Δ ρ := isFreeAutGroup_of_finite hβb hΔfin hone hiff hfree
  obtain ⟨r, w, hwT, hcard, hinv, -⟩ := hQuotientIsTower j P hP (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) Δ ρ hρ1 hFG hhom
  obtain ⟨hwQ, -, -, hwpts⟩ := hTL j P hMx r w hwT
  have hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0 := hwQ.1
  have hwb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := fun m => ⟨1, (hw m).1⟩
  have hfac : ∀ m, ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst w g := fun m =>
    (hinv _ (hβb m)).1 (fun δ hδ => ((hiff δ).1 hδ).2.2 m)
  choose g hgb hgβ using hfac
  let β₁ : Fin j → G.O := fun m => ⟨g m, (G.O_eq _).2 (hgb m)⟩
  have hwinv : ∀ δ ∈ Δ, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m := fun δ hδ m =>
    (hinv _ (hwb m)).2 ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m,
      (subst_X (hasSubst_of_constantCoeff_zero fun m => (hw m).2) m).symm⟩ δ hδ
  let ΔO : Set (Fin j → G.O) := {d | (fun m => (d m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ Δ}
  have himg : (fun (d : Fin j → G.O) m => (d m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' ΔO = Δ := by
    ext δ; constructor
    · rintro ⟨d, hd, rfl⟩; exact hd
    · intro hδ
      exact ⟨fun m => ⟨δ m, (G.O_eq _).2 ⟨1, (((hiff δ).1 hδ).1.1 m).1⟩⟩, hδ, rfl⟩
  let wO : Fin j → G.O := fun m => ⟨w m, (G.O_eq _).2 (hwb m)⟩
  have hGD : GenericConjugateToOrigin k p G β ΔO := (hFE j P G β hH).2.2.2 ρ ΔO hρ1 (fun d => hiff _)
  have hH1 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β₁ := by
    refine hQuotientHomogeneous j P G β hH ΔO ρ r wO β₁ hρ1 ?_ ?_ hGD hwT ?_ ?_ hgβ
    · rw [himg]; exact hFG
    · rw [himg]; exact hhom
    · rw [himg]; exact hcard
    · rw [himg]; exact hinv
  refine ⟨r, w, β₁, hwT, hgβ, hH1, ?_⟩
  set S := Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hS
  have hmapid : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map (RingHom.id P) f = f := fun f => by ext I; simp [MvPowerSeries.coeff_map]
  have hsub : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β₁ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ mapPoint w '' S := by
    intro b hb
    have hcnt := (hwpts P (RingHom.id P) (fun x => rfl)).2.2 hP.ac b hb.1
    have hne0 : {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (RingHom.id P) (w m)) = b m}.Nonempty := by
      refine Set.encard_pos.1 ?_
      rw [hcnt]
      exact_mod_cast pow_pos (Fact.out : p.Prime).pos r
    obtain ⟨a', ha'D, ha'w⟩ := hne0
    have hpt : mapPoint w a' = b := funext fun m => by rw [← ha'w m, hmapid]; rfl
    refine ⟨a', ⟨ha'D, fun m => ?_⟩, hpt⟩
    show Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = constantCoeff (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [hgβ m, evalTsum_subst hw ha'D (hgb m), hpt, constantCoeff_subst hw (hgb m)]
    exact hb.2 m
  have hex : ∃ δ ∈ Δ, δ ≠ fun m => X m := by
    by_contra hc; push_neg at hc
    exact hne (Set.eq_singleton_iff_unique_mem.2 ⟨hone, hc⟩)
  obtain ⟨δ, hδ, hδne⟩ := hex
  obtain ⟨hδA, -, hδβ⟩ := (hiff δ).1 hδ
  set d0 := mapPoint δ 0 with hd0
  have hd0ne : d0 ≠ 0 := by
    intro h; apply hδne; apply hfree δ hδ; intro m
    have := congrFun h m; rw [hd0, Desingularization.LogResolution.FiberSystems.ConstantDisplacement.mapPoint_zero] at this; exact this
  have hd0S : d0 ∈ S := by
    refine ⟨inOpenUnitPolydisc_mapPoint (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδA) (inOpenUnitPolydisc_zero (P := P)), fun m => ?_⟩
    show Desingularization.NonarchimedeanAnalysis.evalTsum d0 (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = constantCoeff (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [hd0, ← Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδA) (inOpenUnitPolydisc_zero (P := P)) (hβb m), hδβ m, Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero]
  have himw : mapPoint w d0 = mapPoint w 0 := by
    rw [hd0, ← mapPoint_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδA) (isIntegralConstantCoeffLtOne_of_hasIntegralCoeffs hw) (inOpenUnitPolydisc_zero (P := P))]
    congr 1; funext m; exact hwinv δ hδ m
  have hninj : ¬ Set.InjOn (mapPoint w) S := fun hi => hd0ne (hi hd0S (zero_mem_fiberThroughOrigin _) himw)
  have himgf : (mapPoint w '' S).Finite := hfin.image _
  have hlt : (mapPoint w '' S).ncard < S.ncard := lt_of_le_of_ne (Set.ncard_image_le hfin)
    (fun h => hninj (Set.injOn_of_ncard_image_eq h hfin))
  exact ⟨himgf.subset hsub, lt_of_le_of_lt (Set.ncard_le_ncard hsub himgf) hlt⟩

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber
