import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.OriginFixingAutomorphismSubstitution
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AffinoidFrames.TranslationInvariance

lemma TranslationInvariance.evalAt_update_artinSchreierSubst (p : ℕ) [Fact p.Prime] {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] [CharP Q p] (a : Fin j) {π : Q} (hπ : ‖π‖ < 1) {y : Fin j → Q} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y)
    (m : Fin j) : Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update y a (y a + π)) (UniversalPolydiscs.artinSchreierSubst p a π m) = Desingularization.NonarchimedeanAnalysis.evalTsum y (UniversalPolydiscs.artinSchreierSubst p a π m) := by
  rcases eq_or_ne m a with rfl | h
  · have e : UniversalPolydiscs.artinSchreierSubst p m π m = artinSchreierCoord p m π := by simp [UniversalPolydiscs.artinSchreierSubst, artinSchreierCoord]
    rw [e, evalAt_artinSchreierCoord_update_add p m hπ hy]
  · have e : UniversalPolydiscs.artinSchreierSubst p a π m = X m := by simp [UniversalPolydiscs.artinSchreierSubst, h]
    rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Function.update_of_ne h]

theorem TranslationInvariance.exists_eq_subst_of_isArtinSchreierTower {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] (hTL : UniversalPolydiscs.TowerProperties.{u} p)
    {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] [CharP Q p] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) :
    ∀ (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), UniversalPolydiscs.IsArtinSchreierTower p r w → ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f →
      (∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) → Desingularization.NonarchimedeanAnalysis.evalTsum a f = Desingularization.NonarchimedeanAnalysis.evalTsum a' f) →
      ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f = subst w g := by
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hM : UniversalPolydiscs.IsMaximalValuedField Q := ⟨hP.ac, hP.sph, hP.onto⟩
  intro r w hT
  induction hT with
  | base v hv =>
    intro f hf _
    exact exists_eq_subst_of_isAutFixingOrigin hv hf
  | step r w a π v hw hπ0 hπ hv ih =>
    intro f hf hfib
    have hL := hTL j Q hM r w hw
    have hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0 := hL.1.1
    have hASI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (UniversalPolydiscs.artinSchreierSubst p a π m) ∧ constantCoeff (UniversalPolydiscs.artinSchreierSubst p a π m) = 0 :=
      fun m => ⟨isIntegral_artinSchreierSubst p a hπ m, constantCoeff_artinSchreierSubst p a π m⟩
    have hvb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (v m) := fun m => (hv.1.1 m).1.hasBoundedCoeffs
    have hub : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (UniversalPolydiscs.artinSchreierSubst p a π) (v m)) := fun m => by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => constantCoeff_artinSchreierSubst p a π m)]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (ρ := 0) (fun m => ⟨isIntegral_artinSchreierSubst p a hπ m, by rw [constantCoeff_artinSchreierSubst]; simp⟩) le_rfl zero_le_one (hvb m)
    have hw'ev : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (subst w (subst (UniversalPolydiscs.artinSchreierSubst p a π) (v m))) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun m' => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum x (w i)) (UniversalPolydiscs.artinSchreierSubst p a π m')) (v m) := by
      intro x hx m
      rw [evalAt_subst hwI hx (hub m), evalAt_subst hASI (inDisc_evalAt_subst hwI hx) (hvb m)]
    obtain ⟨g, hg, hfg⟩ := ih f hf (fun x x' hx hx' he => hfib x x' hx hx' (fun m => by
      rw [hw'ev x hx, hw'ev x' hx']
      have e : (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum x (w i)) = (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum x' (w i)) := funext he
      rw [e]))
    have lift : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x ∧ (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum x (w i)) = z := by
      intro z hz
      have hc := (hL.2.2.2 Q (RingHom.id Q) (fun x => rfl)).2.2 hP.ac z hz
      have hne : {x | InOpenUnitPolydisc x ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (map (RingHom.id Q) (w m)) = z m}.Nonempty := by
        rw [← Set.encard_ne_zero, hc]
        exact_mod_cast pow_ne_zero r hp.out.ne_zero
      obtain ⟨x, hx, hxz⟩ := hne
      exact ⟨x, hx, funext fun m => by simpa [map_id] using hxz m⟩
    have hinv : IsTranslationInvariant a π g := by
      intro y hy
      have hy' := inDisc_update_add hy a hπ
      obtain ⟨x0, hx0, e0⟩ := lift y hy
      obtain ⟨x1, hx1, e1⟩ := lift _ hy'
      have key := hfib x1 x0 hx1 hx0 (fun m => by
        rw [hw'ev x1 hx1, hw'ev x0 hx0, e0, e1]
        congr 1; funext m'; exact evalAt_update_artinSchreierSubst p a hπ hy m')
      rw [hfg, evalAt_subst hwI hx1 hg, evalAt_subst hwI hx0 hg, e0, e1] at key
      exact key
    obtain ⟨h, hh, hgh⟩ := exists_eq_subst_artinSchreierSubst_of_isTranslationInvariant hP p a hπ0 hπ hg hinv
    obtain ⟨h', hh', hhh⟩ := exists_eq_subst_of_isAutFixingOrigin hv hh
    refine ⟨h', hh', ?_⟩
    have hsv : HasSubst v := hasSubst_of_constantCoeff_zero hv.2
    have hsu : HasSubst (fun m => subst (UniversalPolydiscs.artinSchreierSubst p a π) (v m)) :=
      hasSubst_of_constantCoeff_zero fun m =>
        constantCoeff_subst_eq_zero (hasSubst_artinSchreierSubst p a π) (constantCoeff_artinSchreierSubst p a π) (hv.2 m)
    have hsw : HasSubst w := hasSubst_of_constantCoeff_zero fun m => (hwI m).2
    rw [hfg, hgh, hhh, subst_comp_subst_apply hsv (hasSubst_artinSchreierSubst p a π), subst_comp_subst_apply hsu hsw]

theorem towerInvariantFactors {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTL : UniversalPolydiscs.TowerProperties.{u} p) : TowerInvariantFactors k p := by
  intro j Q _ _ _ r w hP hT f hf hfib
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
  exact TranslationInvariance.exists_eq_subst_of_isArtinSchreierTower hTL hP r w hT f hf hfib

end Desingularization.SemistableReduction.AffinoidFrames
