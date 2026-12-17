import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GradingPieceAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

theorem pullToExtension_congr {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] {X : PointSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ X, J R = J' R) (R' : Subalgebra k K') :
    pullToExtension X J R' = pullToExtension X J' R' := by
  unfold pullToExtension
  congr 3
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR) ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

def snocZeroAddMonoidHom (l : ℕ) : (Fin l → ℤ) →+ (Fin (l + 1) → ℤ) where
  toFun d := Fin.snoc d 0
  map_zero' := by
    funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  map_add' d e := by
    funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem piSingle_castSucc_eq_snoc {l : ℕ} (j : Fin l) :
    (Pi.single j.castSucc 1 : Fin (l + 1) → ℤ) = Fin.snoc (Pi.single j 1 : Fin l → ℤ) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [Fin.castSucc_ne_last]
  · simp [Pi.single_apply, Fin.castSucc_inj]

theorem piSingle_last_eq_snoc (l : ℕ) : (Pi.single (Fin.last l) 1 : Fin (l + 1) → ℤ) = Fin.snoc (0 : Fin l → ℤ) 1 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.castSucc_ne_last]

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower
