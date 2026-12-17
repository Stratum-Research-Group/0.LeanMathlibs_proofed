import Desingularization.LogResolution.IsometricExtensions.OpenPolydiscFiber
import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerMap
import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries
open Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

variable {j : ℕ}

section
variable {E H : Type u} [NormedField E] [IsUltrametricDist E]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {ι : E →+* H}

lemma evalTsum_map_artinSchreierSubst (p : ℕ) (a : Fin j) (π : E) {y : Fin j → H} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum y (map ι (artinSchreierSubst p a π m)) = artinSchreierMap p a (ι π) y m := by
  simp only [artinSchreierMap]
  rcases eq_or_ne m a with rfl | hm
  · rw [if_pos rfl, artinSchreierSubst_apply_self, map_sub (map ι), map_pow (map ι), map_mul (map ι), map_X, map_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X,
      map_pow ι]
  · rw [if_neg hm, artinSchreierSubst_apply_of_ne p π hm, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma evalTsum_map_subst_artinSchreierSubst (hι : IsIsometric ι) {p : ℕ} (hp : 1 ≤ p) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hw : IsIntegralNoConstant w) (a : Fin j)
    {π : E} (hπ : ‖π‖ ≤ 1) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsIntegralNoConstant v) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e)
    (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (artinSchreierMap p a (ι π) fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (w m))) (map ι (v m)) := by
  have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (w m)) := inOpenUnitPolydisc_evalTsum (isIntegralNoConstant_map ι hι hw) he
  have hASv := isIntegralNoConstant_subst (isIntegralNoConstant_artinSchreierSubst hp a hπ) hv
  rw [evalTsum_map_subst ι hι hw (hASv m).1.hasBoundedCoeffs he, evalTsum_map_subst ι hι (isIntegralNoConstant_artinSchreierSubst hp a hπ) (hv m).1.hasBoundedCoeffs hy]
  congr 1
  funext m'
  exact evalTsum_map_artinSchreierSubst p a π hy m'

end

section
variable {E H : Type u} [NormedField E] [IsUltrametricDist E]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H]

theorem mem_of_isAutFixingOrigin (ι : E →+* H) (hι : IsIsometric ι) (L : Subfield H) (hL : IsClosed (L : Set H))
    (hιL : ∀ a, ι a ∈ L) {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsAutFixingOrigin v) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e)
    (hz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (v m)) ∈ L) : ∀ m, e m ∈ L := by
  have : CompleteSpace L := hL.completeSpace_coe
  let ιL : E →+* L := ι.codRestrict L hιL
  have hιL' : IsIsometric ιL := fun a => hι a
  have hvL : IsAutFixingOrigin fun m => map ιL (v m) := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAutFixingOrigin_map hιL' hv
  obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hvL
  have hs : IsIsometric L.subtype := fun x => rfl
  have hcomp : ∀ m, map L.subtype (map ιL (v m)) = map ι (v m) := by
    intro m; ext I; simp only [coeff_map]; rfl
  have key := evalMapped_evalMapped_of_subst_eq_X (ι := L.subtype) hs (isIntegralNoConstant_of_isAutFixingOrigin hvL) hv'A h1 he
  let z : Fin j → L := fun m => ⟨_, hz m⟩
  have hzD : ∀ m, ‖z m‖ < 1 := fun m => (inOpenUnitPolydisc_evalTsum (isIntegralNoConstant_map ι hι (isIntegralNoConstant_of_isAutFixingOrigin hv)) he) m
  have hev : evalMapped L.subtype (fun m => map ιL (v m)) e = fun m => L.subtype (z m) := by
    funext m'; simp only [evalMapped, hcomp]; rfl
  intro m
  have hm := congrFun key m
  rw [← hm, hev]
  have hE := Desingularization.LogResolution.FiberSystems.DeckSetTranslation.evalTsum_map L.subtype hs hzD (hv'A m).1.hasBoundedCoeffs
  show Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => L.subtype (z m)) (map L.subtype (v' m)) ∈ L
  rw [hE]
  exact (Desingularization.NonarchimedeanAnalysis.evalTsum z (v' m)).2

end

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries
