import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberRoots
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TowerMap
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SupNormOfMaps
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness
open Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberPolynomial

variable {j : ℕ}

section
variable {E H : Type u} [NormedField E] [IsUltrametricDist E]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {ι : E →+* H}

lemma eval_eq_aeval (p : ℕ) (a : Fin j) (π : E) {y : Fin j → H} (hy : IsInDomain y) (m : Fin j) :
    evalAt y (map ι (artinSchreier p a π m)) = toValuation p a (ι π) y m := by
  simp only [toValuation]
  rcases eq_or_ne m a with rfl | hm
  · rw [if_pos rfl, fiberPolynomial_apply, map_sub (map ι), map_pow (map ι), map_mul (map ι), map_X, map_C,
      eval_sub hy (hasBoundedCoeffs_pow (hasBoundedCoeffs_X _) p) (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _)),
      eval_pow hy (hasBoundedCoeffs_X _), eval_mul hy (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), eval_C, eval_X,
      map_pow ι]
  · rw [if_neg hm, roots_ne p π hm, map_X, eval_X]

lemma eval_succ (hι : iso ι) {p : ℕ} (hp : 1 ≤ p) {w : Fin j → series j E} (hw : baseRing w) (a : Fin j)
    {π : E} (hπ : ‖π‖ ≤ 1) {v : Fin j → series j E} (hv : baseRing v) {e : Fin j → H} (he : IsInDomain e)
    (m : Fin j) :
    evalAt e (map ι (subst w (subst (artinSchreier p a π) (v m) : series j E) : series j E)) =
      evalAt (toValuation p a (ι π) fun m => evalAt e (map ι (w m))) (map ι (v m)) := by
  have hy : IsInDomain fun m => evalAt e (map ι (w m)) := eval_mem_disk (coeff_zero_map ι hι hw) he
  have hASv := coeff_zero_subst (coeff_zero_fiberPolynomial hp a hπ) hv
  rw [eval_subst ι hι hw (hASv m).1.isBounded he, eval_subst ι hι (coeff_zero_fiberPolynomial hp a hπ) (hv m).1.isBounded hy]
  congr 1
  funext m'
  exact eval_eq_aeval p a π hy m'

end

section
variable {E H : Type u} [NormedField E] [IsUltrametricDist E]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H]

theorem algebraMap_mem (ι : E →+* H) (hι : iso ι) (L : Subfield H) (hL : IsClosed (L : Set H))
    (hιL : ∀ a, ι a ∈ L) {v : Fin j → series j E} (hv : autIdentityComponent v) {e : Fin j → H} (he : IsInDomain e)
    (hz : ∀ m, evalAt e (map ι (v m)) ∈ L) : ∀ m, e m ∈ L := by
  have : CompleteSpace L := hL.completeSpace_coe
  let ιL : E →+* L := ι.codRestrict L hιL
  have hιL' : iso ιL := fun a => hι a
  have hvL : autIdentityComponent fun m => map ιL (v m) := Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.automorphism_map hιL' hv
  obtain ⟨v', hv'A, h1, _⟩ := automorphism_inv hvL
  have hs : iso L.subtype := fun x => rfl
  have hcomp : ∀ m, map L.subtype (map ιL (v m)) = map ι (v m) := by
    intro m; ext I; simp only [coeff_map]; rfl
  have key := eval_inverse (ι := L.subtype) hs (automorphism_coeff_zero hvL) hv'A h1 he
  let z : Fin j → L := fun m => ⟨_, hz m⟩
  have hzD : ∀ m, ‖z m‖ < 1 := fun m => (eval_mem_disk (coeff_zero_map ι hι (automorphism_coeff_zero hv)) he) m
  have hev : eval L.subtype (fun m => map ιL (v m)) e = fun m => L.subtype (z m) := by
    funext m'; simp only [eval, hcomp]; rfl
  intro m
  have hm := congrFun key m
  rw [← hm, hev]
  have hE := Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension.evalAt_map L.subtype hs hzD (hv'A m).1.isBounded
  show evalAt (fun m => L.subtype (z m)) (map L.subtype (v' m)) ∈ L
  rw [hE]
  exact (evalAt z (v' m)).2

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness
