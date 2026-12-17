import LargeCharacteristic.Stage.GeneralStep
import LargeCharacteristic.Stage.PlusIdealLocalisation

noncomputable section

namespace LargeCharacteristic

namespace AffineStage

theorem StageFiltration.plusIdeal_map_of_isLocalization {R R' : Type*} [CommRing R] [CommRing R']
    {r : ℕ} {st : AffineStage R r} {st' : AffineStage R' r} (D : st.StageFiltration)
    (D' : st'.StageFiltration) (ρ : R →+* R') (a : R)
    (hρ : letI := ρ.toAlgebra; IsLocalization.Away a R')
    (φ : st.algebra →+* st'.algebra)
    (hφ : ∀ (x : st.algebra) (l : Fin r → ℤ),
      (φ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))
    (hJ : ∀ l, st'.J l = (st.J l).map ρ) (hFF : ∀ i, D'.FF i = (D.FF i).map φ)
    (v : Fin (r + 1) → ℤ) : D'.plusIdeal v = (D.plusIdeal v).map ρ := by
  exact plusIdealLocalisation_map_eq D D' ρ a hρ φ hφ hJ hFF v

end AffineStage

end LargeCharacteristic

end
