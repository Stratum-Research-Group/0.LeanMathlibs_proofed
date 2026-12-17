import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DisplacementComposition
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FlatTower

section
variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma exists_succ [CharP k p] [Fact p.Prime] (G : GlobalFrame p j P) (β : Fin j → G.O) (hH : PropertyDatum k p G β)
    (hBD : BreaksDeckGroup k p) (hQuotientTower : quotientTower k p) (hQuotientPropertyDatum : quotientPropertyDatum k p) (hFE : fiberExtension k p)
    (hTL : towerOfExtensions.{u} p) (hfin : (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)).Finite) {a : Fin j → P}
    (haF : a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)) (ha0 : a ≠ 0) :
    ∃ (r : ℕ) (w : Fin j → series j P) (β₁ : Fin j → G.O), IsTower p r w ∧
      (∀ m, (β m : series j P) = subst w (β₁ m : series j P)) ∧ PropertyDatum k p G β₁ ∧
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β₁ m : series j P)).Finite ∧
      (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β₁ m : series j P)).ncard < (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)).ncard := by
  have hP := hH.big
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := FiberExtension.charP_of_charP k P p
  have hMx : IsMaximallyComplete P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hβb : ∀ m, IsBounded (β m : series j P) := fun m => (G.O_eq _).1 (β m).2
  obtain ⟨Δ, ρ, hρa, hΔfin, hone, hne, hiff, hfree, hhom⟩ := hBD j P G β hH a haF ha0
  have hρ1 : ρ < 1 := hρa.trans_lt (norm_lt_of_mem haF.1)
  have hFG : FreeFiniteAction Δ ρ := freeGroup_of hβb hΔfin hone hiff hfree
  obtain ⟨r, w, hwT, hcard, hinv, -⟩ := hQuotientTower j P hP (fun m => (β m : series j P)) Δ ρ hρ1 hFG hhom
  obtain ⟨hwQ, -, -, hwpts⟩ := hTL j P hMx r w hwT
  have hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0 := hwQ.1
  have hwb : ∀ m, IsBounded (w m) := fun m => ⟨1, (hw m).1⟩
  have hfac : ∀ m, ∃ g : series j P, IsBounded g ∧ (β m : series j P) = subst w g := fun m =>
    (hinv _ (hβb m)).1 (fun δ hδ => ((hiff δ).1 hδ).2.2 m)
  choose g hgb hgβ using hfac
  let β₁ : Fin j → G.O := fun m => ⟨g m, (G.O_eq _).2 (hgb m)⟩
  have hwinv : ∀ δ ∈ Δ, ∀ m, comparison δ (w m) = w m := fun δ hδ m =>
    (hinv _ (hwb m)).2 ⟨X m, hasBoundedCoeffs_X m,
      (subst_X (hasSubst_of_constantCoeff_zero fun m => (hw m).2) m).symm⟩ δ hδ
  let ΔO : Set (Fin j → G.O) := {d | (fun m => (d m : series j P)) ∈ Δ}
  have himg : (fun (d : Fin j → G.O) m => (d m : series j P)) '' ΔO = Δ := by
    ext δ; constructor
    · rintro ⟨d, hd, rfl⟩; exact hd
    · intro hδ
      exact ⟨fun m => ⟨δ m, (G.O_eq _).2 ⟨1, (((hiff δ).1 hδ).1.1 m).1⟩⟩, hδ, rfl⟩
  let wO : Fin j → G.O := fun m => ⟨w m, (G.O_eq _).2 (hwb m)⟩
  have hGD : genericDivisor k p G β ΔO := (hFE j P G β hH).2.2.2 ρ ΔO hρ1 (fun d => hiff _)
  have hH1 : PropertyDatum k p G β₁ := by
    refine hQuotientPropertyDatum j P G β hH ΔO ρ r wO β₁ hρ1 ?_ ?_ hGD hwT ?_ ?_ hgβ
    · rw [himg]; exact hFG
    · rw [himg]; exact hhom
    · rw [himg]; exact hcard
    · rw [himg]; exact hinv
  refine ⟨r, w, β₁, hwT, hgβ, hH1, ?_⟩
  set S := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P) with hS
  have hmapid : ∀ f : series j P, map (RingHom.id P) f = f := fun f => by ext I; simp [coeff_map]
  have hsub : (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β₁ m : series j P)) ⊆ point w '' S := by
    intro b hb
    have hcnt := (hwpts P (RingHom.id P) (fun x => rfl)).2.2 hP.ac b hb.1
    have hne0 : {a | IsInDomain a ∧ ∀ m, evalAt a (map (RingHom.id P) (w m)) = b m}.Nonempty := by
      refine Set.encard_pos.1 ?_
      rw [hcnt]
      exact_mod_cast pow_pos (Fact.out : p.Prime).pos r
    obtain ⟨a', ha'D, ha'w⟩ := hne0
    have hpt : point w a' = b := funext fun m => by rw [← ha'w m, hmapid]; rfl
    refine ⟨a', ⟨ha'D, fun m => ?_⟩, hpt⟩
    show evalAt a' (β m : series j P) = constantCoeff (β m : series j P)
    rw [hgβ m, eval_subst hw ha'D (hgb m), hpt, subst_const hw (hgb m)]
    exact hb.2 m
  have hex : ∃ δ ∈ Δ, δ ≠ fun m => X m := by
    by_contra hc; push_neg at hc
    exact hne (Set.eq_singleton_iff_unique_mem.2 ⟨hone, hc⟩)
  obtain ⟨δ, hδ, hδne⟩ := hex
  obtain ⟨hδA, -, hδβ⟩ := (hiff δ).1 hδ
  set d0 := point δ 0 with hd0
  have hd0ne : d0 ≠ 0 := by
    intro h; apply hδne; apply hfree δ hδ; intro m
    have := congrFun h m; rw [hd0, point_zero] at this; exact this
  have hd0S : d0 ∈ S := by
    refine ⟨mem_disk_point (admissible_of_isAutomorphism hδA) (zero_mem_disk (P := P)), fun m => ?_⟩
    show evalAt d0 (β m : series j P) = constantCoeff (β m : series j P)
    rw [hd0, ← eval_comp (admissible_of_isAutomorphism hδA) (zero_mem_disk (P := P)) (hβb m), hδβ m, eval_zero_point]
  have himw : point w d0 = point w 0 := by
    rw [hd0, ← point_comp (admissible_of_isAutomorphism hδA) (adjoint_of_w hw) (zero_mem_disk (P := P))]
    congr 1; funext m; exact hwinv δ hδ m
  have hninj : ¬ Set.InjOn (point w) S := fun hi => hd0ne (hi hd0S (zero_mem_fiber _) himw)
  have himgf : (point w '' S).Finite := hfin.image _
  have hlt : (point w '' S).ncard < S.ncard := lt_of_le_of_ne (Set.ncard_image_le hfin)
    (fun h => hninj (Set.injOn_of_ncard_image_eq h hfin))
  exact ⟨himgf.subset hsub, lt_of_le_of_lt (Set.ncard_le_ncard hsub himgf) hlt⟩

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FlatTower
