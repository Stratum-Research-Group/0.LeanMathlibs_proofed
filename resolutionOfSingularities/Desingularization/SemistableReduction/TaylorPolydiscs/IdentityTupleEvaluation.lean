import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
import Desingularization.SemistableReduction.TaylorPolydiscs.IntegralMapToOpenPolydisc
import Desingularization.SemistableReduction.TaylorPolydiscs.ScalarExtensionMap
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PolydiscAutomorphisms

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isAut_X : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  ⟨fun m => ⟨isIntegral_X m, by simp⟩, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]; simp⟩

lemma isAutFixingOrigin_X : IsAutFixingOrigin (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := ⟨isAut_X, fun m => by simp⟩

lemma isArtinSchreierTower_zero_X (p : ℕ) : IsArtinSchreierTower p 0 (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := IsArtinSchreierTower.base _ isAutFixingOrigin_X

lemma mapPoint_X [CompleteSpace P] (a : Fin j → P) : mapPoint (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) a = a := by
  funext m
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X a m

lemma zero_mem_fib [CompleteSpace P] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : (0 : Fin j → P) ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin β :=
  ⟨fun m => by simp, fun m => eval_zero _⟩

lemma norm_lt_one_of_inD {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : ‖a‖ < 1 :=
  (pi_norm_lt_iff one_pos).2 ha

end

section
variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma eq_of_evalAt_eq_of_big (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (hFE : FiberThroughOriginOverExtensions k p)
    (hfib : Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ {0})
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q)
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (a a' : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a')
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) : a = a' := by
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hH.big.sph
  obtain ⟨g, τ, hτ0, hg, hτ, hτβ, -, -⟩ := hH.all Q i hQ hi a ha
  obtain ⟨σ', hσ', -, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m =>
    RecenteredComposition.isBounded_map i hi ((G.O_eq _).1 (β m).2)
  set a'' := mapPoint σ' a' with ha''
  have hA'' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a'' := memOpenPolydisc_mapPoint (isIntegralMapToOpenPolydisc_of_isAutomorphism hσ') ha'
  have hτa'' : mapPoint τ a'' = a' := by
    rw [ha'', ← mapPoint_comp (isIntegralMapToOpenPolydisc_of_isAutomorphism hσ') (isIntegralMapToOpenPolydisc_of_isAutomorphism hτ) ha']
    have : Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement.comp σ' τ = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := funext hστ
    rw [this, mapPoint_X]
  have hτ0' : mapPoint τ 0 = a := by
    rw [mapPoint_zero]
    funext m
    exact hτ0 m
  have key : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a'' (map (g : Q →+* Q) (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) =
      g (constantCoeff (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) := by
    intro m
    rw [← hτβ m, eval_subst (isIntegralMapToOpenPolydisc_of_isAutomorphism hτ) hA'' (hβb m), hτa'', ← h m, ← hτ0',
      ← eval_subst (isIntegralMapToOpenPolydisc_of_isAutomorphism hτ) memOpenPolydisc_zero (hβb m), hτβ m, eval_zero]
    rfl
  set b : Fin j → Q := fun m => g.symm (a'' m) with hb
  have hab : a'' = fun m => g (b m) := by
    funext m
    simp [hb]
  have hbF : b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    refine ⟨memOpenPolydisc_map g.symm (norm_symm_apply g hg) hA'', fun m => ?_⟩
    have := key m
    rw [hab, eval_map g hg] at this
    exact g.injective this
  rw [((hFE j P G β hH).1 Q i hi)] at hbF
  obtain ⟨c, hc, hcb⟩ := hbF
  have hc0 : c = 0 := hfib hc
  have hb0 : b = 0 := by
    rw [← hcb, hc0]
    funext m
    simp
  have ha0 : a'' = 0 := by
    rw [hab, hb0]
    funext m
    simp
  rw [← hτa'', ha0, hτ0']

lemma eq_of_evalAt_eq_of_complete (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (hFE : FiberThroughOriginOverExtensions k p)
    (hBE : ExistsBigExtension k) (hfib : Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ {0})
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (i : P →+* Q) (hi : IsIsometric i) (a a' : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a')
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) : a = a' := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hH.big.sph
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Q c‖ = 1 := fun c hc => by
    change ‖i (algebraMap k P c)‖ = 1
    rw [hi]
    exact hH.big.triv c hc
  obtain ⟨Q', _, _, _, ι, hQ', hι, -⟩ := hBE Q htriv 0
  set ιr : Q →+* Q' := (ι : Q →+* Q') with hιr
  have hι' : ∀ x, ‖ιr x‖ = ‖x‖ := hι
  have hbi : ∀ x, ‖(ιr.comp i) x‖ = ‖x‖ := fun x => by
    rw [RingHom.comp_apply, hι', hi x]
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m =>
    RecenteredComposition.isBounded_map i hi ((G.O_eq _).1 (β m).2)
  have hmm : ∀ m, map (ιr.comp i) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = map ιr (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
    fun m => by
      ext I
      simp [MvPowerSeries.coeff_map]
  have key := eq_of_evalAt_eq_of_big G β hH hFE hfib Q' hQ' (ιr.comp i) hbi
    (fun m => ιr (a m)) (fun m => ιr (a' m)) (fun m => by rw [hι']; exact ha m)
    (fun m => by rw [hι']; exact ha' m) (fun m => by
      rw [hmm, RecenteredComposition.evalAt_map ιr hι' ha (hβb m),
        RecenteredComposition.evalAt_map ιr hι' ha' (hβb m), h m])
  funext m
  exact ιr.injective (congrFun key m)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.PolydiscAutomorphisms
