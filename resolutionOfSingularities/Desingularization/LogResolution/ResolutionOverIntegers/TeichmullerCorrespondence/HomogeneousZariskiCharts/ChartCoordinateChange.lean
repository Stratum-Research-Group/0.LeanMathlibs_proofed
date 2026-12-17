import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Localization.Away.Basic

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open MvPolynomial

section
variable {T : Type*} [DecidableEq T] {r : ℕ} {I : Finset (Fin r)} {J : Finset T} (μ : {i // i ∈ I} ≃ {l // l ∈ J})

noncomputable def chartCoordValue {R : Type*} [CommRing R] (t : T → R) (z : Fin r → R) :
    Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I} → R
  | Sum.inl i => if hi : i ∈ I then t (μ ⟨i, hi⟩).1 * z i else z i
  | Sum.inr (Sum.inl l) => t l.1
  | Sum.inr (Sum.inr i) => z i.1

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
