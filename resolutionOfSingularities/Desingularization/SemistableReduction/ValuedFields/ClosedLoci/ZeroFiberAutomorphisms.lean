import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleSeriesMaps
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SupNormOfMaps
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FlatTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isAutomorphism_X : IsAutomorphism (fun m => (X m : series j P)) :=
  ⟨fun m => ⟨isIntegral_X m, by simp⟩, by rw [SeriesComposition.jacobian_X]; simp⟩

lemma automorphism_zero_X : autIdentityComponent (fun m => (X m : series j P)) := ⟨isAutomorphism_X, fun m => by simp⟩

lemma tower_zero_X (p : ℕ) : IsTower p 0 (fun m => (X m : series j P)) := IsTower.base _ automorphism_zero_X

lemma point_X [CompleteSpace P] (a : Fin j → P) : point (fun m => (X m : series j P)) a = a := by
  funext m
  exact eval_X a m

lemma zero_mem_fiber [CompleteSpace P] (β : Fin j → series j P) : (0 : Fin j → P) ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber β :=
  ⟨fun m => by simp, fun m => eval_zero_point _⟩

lemma norm_lt_of_mem {a : Fin j → P} (ha : IsInDomain a) : ‖a‖ < 1 :=
  (pi_norm_lt_iff one_pos).2 ha

end

section
variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma injective_large (G : GlobalFrame p j P) (β : Fin j → G.O) (hH : PropertyDatum k p G β) (hFE : fiberExtension k p)
    (hfib : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => (β m : series j P)) ⊆ {0})
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : LargeAction k Q)
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (a a' : Fin j → Q) (ha : IsInDomain a) (ha' : IsInDomain a')
    (h : ∀ m, evalAt a (map i (β m : series j P)) = evalAt a' (map i (β m : series j P))) : a = a' := by
  have : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hH.big.sph
  obtain ⟨g, τ, hτ0, hg, hτ, hτβ, -, -⟩ := hH.all Q i hQ hi a ha
  obtain ⟨σ', hσ', -, hστ⟩ := isAutomorphism_inv hτ
  have hβb : ∀ m, IsBounded (map i (β m : series j P)) := fun m =>
    FiberExtension.isBounded_map i hi ((G.O_eq _).1 (β m).2)
  set a'' := point σ' a' with ha''
  have hA'' : IsInDomain a'' := mem_disk_point (admissible_of_isAutomorphism hσ') ha'
  have hτa'' : point τ a'' = a' := by
    rw [ha'', ← point_comp (admissible_of_isAutomorphism hσ') (admissible_of_isAutomorphism hτ) ha']
    have : comp σ' τ = fun m => (X m : series j Q) := funext hστ
    rw [this, point_X]
  have hτ0' : point τ 0 = a := by
    rw [point_zero]
    funext m
    exact hτ0 m
  have key : ∀ m, evalAt a'' (map (g : Q →+* Q) (map i (β m : series j P))) =
      g (constantCoeff (map i (β m : series j P))) := by
    intro m
    rw [← hτβ m, eval_comp (admissible_of_isAutomorphism hτ) hA'' (hβb m), hτa'', ← h m, ← hτ0',
      ← eval_comp (admissible_of_isAutomorphism hτ) zero_mem_disk (hβb m), hτβ m, eval_zero_point]
    rfl
  set b : Fin j → Q := fun m => g.symm (a'' m) with hb
  have hab : a'' = fun m => g (b m) := by
    funext m
    simp [hb]
  have hbF : b ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => map i (β m : series j P)) := by
    refine ⟨mem_disk_map g.symm (series_symm g hg) hA'', fun m => ?_⟩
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

lemma injective_base (G : GlobalFrame p j P) (β : Fin j → G.O) (hH : PropertyDatum k p G β) (hFE : fiberExtension k p)
    (hBE : largeExtension k) (hfib : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => (β m : series j P)) ⊆ {0})
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (i : P →+* Q) (hi : iso i) (a a' : Fin j → Q) (ha : IsInDomain a) (ha' : IsInDomain a')
    (h : ∀ m, evalAt a (map i (β m : series j P)) = evalAt a' (map i (β m : series j P))) : a = a' := by
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hH.big.sph
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  obtain ⟨Q', _, _, _, ι, hQ', hι, -⟩ := hBE Q 0
  set ιr : Q →+* Q' := (ι : Q →+* Q') with hιr
  have hι' : ∀ x, ‖ιr x‖ = ‖x‖ := hι
  have hbi : ∀ x, ‖(ιr.comp i) x‖ = ‖x‖ := fun x => by
    rw [RingHom.comp_apply, hι', hi x]
  have hβb : ∀ m, IsBounded (map i (β m : series j P)) := fun m =>
    FiberExtension.isBounded_map i hi ((G.O_eq _).1 (β m).2)
  have hmm : ∀ m, map (ιr.comp i) (β m : series j P) = map ιr (map i (β m : series j P)) :=
    fun m => by
      ext I
      simp [coeff_map]
  have key := injective_large G β hH hFE hfib Q' hQ' (ιr.comp i) hbi
    (fun m => ιr (a m)) (fun m => ιr (a' m)) (fun m => by rw [hι']; exact ha m)
    (fun m => by rw [hι']; exact ha' m) (fun m => by
      rw [hmm, FiberExtension.evalAt_map ιr hι' ha (hβb m), FiberExtension.evalAt_map ιr hι' ha' (hβb m),
        h m])
  funext m
  exact ιr.injective (congrFun key m)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FlatTower
