import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe v' w w'

structure RelativeLogChart (Λ : Type v') [CommRing Λ] (n : ℕ) (S : Type w) [CommRing S] where
  xs : Finset (Fin n)
  τ : MvPolynomial (Fin n) Λ →+* S
  etale : τ.FormallyEtale
  eft : τ.EssFiniteType
  α : Fin n → ℕ
  α_pos : ∀ i ∈ xs, 1 ≤ α i
  α_zero : ∀ i ∉ xs, α i = 0
  g : S

namespace RelativeLogChart

variable {Λ : Type v'} [CommRing Λ] {n : ℕ} {S : Type w} [CommRing S]

noncomputable def coord (C : RelativeLogChart Λ n S) (i : Fin n) : S := C.τ (MvPolynomial.X i)
noncomputable def logCoordOrOne (C : RelativeLogChart Λ n S) (i : Fin n) : S := if i ∈ C.xs then C.coord i else 1
noncomputable def equation (p : ℕ) (C : RelativeLogChart Λ n S) : S := (p : S) - (∏ i, C.coord i ^ C.α i) * C.g
noncomputable def structureMap (C : RelativeLogChart Λ n S) : Λ →+* S := C.τ.comp MvPolynomial.C

end RelativeLogChart

structure RelativeLogChartHom (p : ℕ) {Λ : Type v'} [CommRing Λ] {n n' : ℕ} {S : Type w} {S' : Type w'}
    [CommRing S] [CommRing S'] (C : RelativeLogChart Λ n S) (C' : RelativeLogChart Λ n' S') where
  Φ : S →+* S'
  comp_structureMap : Φ.comp C.structureMap = C'.structureMap
  a : Fin n → Fin n' → ℕ
  a_zero : ∀ i l, l ∉ C'.xs → a i l = 0
  u : Fin n → S'
  u_unit : ∀ i, IsUnit (u i)
  hx : ∀ i ∈ C.xs, Φ (C.coord i) = (∏ l, C'.coord l ^ a i l) * u i
  v : S'
  v_unit : IsUnit v
  map_equation : Φ (C.equation p) = v * C'.equation p
  wπ : S'
  wπ_unit : IsUnit wπ
  hπ : Φ (∏ i, C.coord i ^ C.α i) = (∏ l, C'.coord l ^ C'.α l) * wπ

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
