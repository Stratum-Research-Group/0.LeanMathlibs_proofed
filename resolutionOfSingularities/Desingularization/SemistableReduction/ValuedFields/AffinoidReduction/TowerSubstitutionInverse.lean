import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RootPolyIntegrality
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion

lemma TowerInversion.basicSubst_X (p : ℕ) [Fact p.Prime] {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] [CharP Q p] (a : Fin j) {π : Q} (hπ : ‖π‖ < 1) {y : Fin j → Q} (hy : IsInDomain y)
    (m : Fin j) : evalAt (Function.update y a (y a + π)) (HullDynamics.artinSchreier p a π m) = evalAt y (HullDynamics.artinSchreier p a π m) := by
  rcases eq_or_ne m a with rfl | h
  · have e : HullDynamics.artinSchreier p m π m = layerVariables p m π := by simp [HullDynamics.artinSchreier, layerVariables]
    rw [e, substFactor_X p m hπ hy]
  · have e : HullDynamics.artinSchreier p a π m = X m := by simp [HullDynamics.artinSchreier, h]
    rw [e, eval_X, eval_X, Function.update_of_ne h]

theorem TowerInversion.inverse_exists_of_bound {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] (hTL : HullDynamics.towerOfExtensions.{u} p)
    {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] [CharP Q p] (hP : LargeAction k Q) :
    ∀ (r : ℕ) (w : Fin j → series j Q), HullDynamics.IsTower p r w → ∀ f : series j Q, IsBounded f →
      (∀ a a', IsInDomain a → IsInDomain a' → (∀ m, evalAt a (w m) = evalAt a' (w m)) → evalAt a f = evalAt a' f) →
      ∃ g : series j Q, IsBounded g ∧ f = subst w g := by
  have : CompleteSpace Q := completeSpace_of_sphericallyComplete hP.sph
  have hM : HullDynamics.IsMaximallyComplete Q := ⟨hP.ac, hP.sph, hP.onto⟩
  intro r w hT
  induction hT with
  | base v hv =>
    intro f hf _
    exact automorphism_preimage hv hf
  | step r w a π v hw hπ0 hπ hv ih =>
    intro f hf hfib
    have hL := hTL j Q hM r w hw
    have hwI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0 := hL.1.1
    have hASI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (HullDynamics.artinSchreier p a π m) ∧ constantCoeff (HullDynamics.artinSchreier p a π m) = 0 :=
      fun m => ⟨isIntegral_rootPoly p a hπ m, constantCoeff_basicSubst p a π m⟩
    have hvb : ∀ m, IsBounded (v m) := fun m => (hv.1.1 m).1.isBounded
    have hub : ∀ m, IsBounded (subst (HullDynamics.artinSchreier p a π) (v m)) := fun m => by
      rw [← comp_eq_subst (fun m => constantCoeff_basicSubst p a π m)]
      exact hasBoundedCoeffs_comp (ρ := 0) (fun m => ⟨isIntegral_rootPoly p a hπ m, by rw [constantCoeff_basicSubst]; simp⟩) le_rfl zero_le_one (hvb m)
    have hw'ev : ∀ x, IsInDomain x → ∀ m, evalAt x (subst w (subst (HullDynamics.artinSchreier p a π) (v m))) =
        evalAt (fun m' => evalAt (fun i => evalAt x (w i)) (HullDynamics.artinSchreier p a π m')) (v m) := by
      intro x hx m
      rw [eval_subst hwI hx (hub m), eval_subst hASI (mem_subst hwI hx) (hvb m)]
    obtain ⟨g, hg, hfg⟩ := ih f hf (fun x x' hx hx' he => hfib x x' hx hx' (fun m => by
      rw [hw'ev x hx, hw'ev x' hx']
      have e : (fun i => evalAt x (w i)) = (fun i => evalAt x' (w i)) := funext he
      rw [e]))
    have lift : ∀ z, IsInDomain z → ∃ x, IsInDomain x ∧ (fun i => evalAt x (w i)) = z := by
      intro z hz
      have hc := (hL.2.2.2 Q (RingHom.id Q) (fun x => rfl)).2.2 hP.ac z hz
      have hne : {x | IsInDomain x ∧ ∀ m, evalAt x (map (RingHom.id Q) (w m)) = z m}.Nonempty := by
        rw [← Set.encard_ne_zero, hc]
        exact_mod_cast pow_ne_zero r hp.out.ne_zero
      obtain ⟨x, hx, hxz⟩ := hne
      exact ⟨x, hx, funext fun m => by simpa [map_id] using hxz m⟩
    have hinv : invariant a π g := by
      intro y hy
      have hy' := mem_domain_X hy a hπ
      obtain ⟨x0, hx0, e0⟩ := lift y hy
      obtain ⟨x1, hx1, e1⟩ := lift _ hy'
      have key := hfib x1 x0 hx1 hx0 (fun m => by
        rw [hw'ev x1 hx1, hw'ev x0 hx0, e0, e1]
        congr 1; funext m'; exact basicSubst_X p a hπ hy m')
      rw [hfg, eval_subst hwI hx1 hg, eval_subst hwI hx0 hg, e0, e1] at key
      exact key
    obtain ⟨h, hh, hgh⟩ := inverse_basicSubst hP p a hπ0 hπ hg hinv
    obtain ⟨h', hh', hhh⟩ := automorphism_preimage hv hh
    refine ⟨h', hh', ?_⟩
    have hsv : HasSubst v := hasSubst_of_constantCoeff_zero hv.2
    have hsu : HasSubst (fun m => subst (HullDynamics.artinSchreier p a π) (v m)) :=
      hasSubst_of_constantCoeff_zero fun m =>
        constantCoeff_subst_eq_zero (hasSubst_basicSubst p a π) (constantCoeff_basicSubst p a π) (hv.2 m)
    have hsw : HasSubst w := hasSubst_of_constantCoeff_zero fun m => (hwI m).2
    rw [hfg, hgh, hhh, subst_comp_subst_apply hsv (hasSubst_basicSubst p a π), subst_comp_subst_apply hsu hsw]

theorem substitution_bijective {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTL : HullDynamics.towerOfExtensions.{u} p) : towerInvariant k p := by
  intro j Q _ _ _ r w hP hT f hf hfib
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
  exact TowerInversion.inverse_exists_of_bound hTL hP r w hT f hf hfib

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
