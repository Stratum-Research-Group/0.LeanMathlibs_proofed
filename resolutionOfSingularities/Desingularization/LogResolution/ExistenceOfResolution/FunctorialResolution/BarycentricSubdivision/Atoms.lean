import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Atoms
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul_hom (v w : M →* Multiplicative ℕ) (m : M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (v * w) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v m + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight
  rw [MonoidHom.mul_apply, toAdd_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one_hom (m : M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (1 : M →* Multiplicative ℕ) m = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.hom_ext_of_weight_on_generators {S : Set M} (hS : Submonoid.closure S = ⊤) {v w : M →* Multiplicative ℕ}
    (h : ∀ g ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v g = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g) : v = w := by
  refine MonoidHom.eq_of_eqOn_denseM hS fun g hg => ?_
  have hvw := h g hg
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight at hvw
  exact Multiplicative.toAdd.injective hvw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_le_of_le_on_generators {S : Set M} (hS : Submonoid.closure S = ⊤) {v w : M →* Multiplicative ℕ}
    (h : ∀ g ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v g ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g) (m : M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m := by
  have hm : m ∈ Submonoid.closure S := by
    rw [hS]
    trivial
  induction hm using Submonoid.closure_induction with
  | mem x hx => exact h x hx
  | one => rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one]
  | mul x y _ _ ihx ihy =>
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul]
    omega

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homSubOfLe (v w : M →* Multiplicative ℕ) (h : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m) : M →* Multiplicative ℕ where
  toFun m := Multiplicative.ofAdd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v m)
  map_one' := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one]; rfl
  map_mul' x y := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul]
    have hx := h x; have hy := h y
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w x - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v x + (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w y - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v y))
    congr 1; omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homSubOfLe_spec (v w : M →* Multiplicative ℕ) (h : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m) :
    w = v * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homSubOfLe v w h := by
  ext m
  apply Multiplicative.toAdd.injective
  have hm := h m
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (v * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homSubOfLe v w h) m
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul_hom]
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v m + (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v m)
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_mul_of_weight_le {S : Set M} (hS : Submonoid.closure S = ⊤) {v w : M →* Multiplicative ℕ}
    (h : ∀ g ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v g ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g) : ∃ d, w = v * d :=
  ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homSubOfLe_spec v w (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_le_of_le_on_generators hS h)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atoms_finite (hM : Monoid.FG M) : {a : M →* Multiplicative ℕ | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom a}.Finite := by
  classical
  obtain ⟨S, hS⟩ := Monoid.isMulFG_iff.1 hM
  let φ : (M →* Multiplicative ℕ) → (↥S → ℕ) := fun u g => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u g
  have hinj : Function.Injective φ := by
    intro v w hvw
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.hom_ext_of_weight_on_generators hS fun g hg => ?_
    exact congrFun hvw ⟨g, hg⟩
  have hanti : IsAntichain (· ≤ ·) (φ '' {a | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom a}) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ hne hle
    obtain ⟨d, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_mul_of_weight_le hS (v := a) (w := a') fun g hg => hle ⟨g, hg⟩
    rcases ha'.2 a d hd with h1 | h1
    · exact ha.1 h1
    · exact hne (by rw [hd, h1, mul_one])
  exact Set.Finite.of_finite_image (WellQuasiOrderedLE.finite_of_isAntichain hanti) hinj.injOn

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Atoms
