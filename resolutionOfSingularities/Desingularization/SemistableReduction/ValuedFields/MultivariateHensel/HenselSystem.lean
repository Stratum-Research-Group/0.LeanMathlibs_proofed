import Mathlib
open MvPolynomial

namespace Desingularization.SemistableReduction.RegularModels.HenselSystems

noncomputable def jacobian {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] {m : ℕ}
    (G : Fin m → MvPolynomial (Fin m) A) (y : Fin m → C) : Matrix (Fin m) (Fin m) C :=
  fun i j => aeval y (pderiv j (G i))

end Desingularization.SemistableReduction.RegularModels.HenselSystems
