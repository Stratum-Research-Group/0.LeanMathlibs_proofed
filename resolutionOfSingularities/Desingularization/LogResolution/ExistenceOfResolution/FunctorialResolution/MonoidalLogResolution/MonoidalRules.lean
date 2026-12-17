import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid {R : Type u} [CommRing R] (f : R) : Submonoid (Associates R) where
  carrier := {a | ∃ n : ℕ, a ∣ Associates.mk f ^ n}
  one_mem' := ⟨0, one_dvd _⟩
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by rw [pow_add]; exact mul_dvd_mul hn hm⟩

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid (V : Scheme.{u}) (f : Γ(V, ⊤)) (x : V) : Submonoid (Associates (V.presheaf.stalk x)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid (V.presheaf.germ ⊤ x trivial f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid (M : Type u) [CommMonoid M] : Prop :=
  (∀ a b c : M, a * c = b * c → a = b) ∧ (∀ a : M, IsUnit a → a = 1) ∧ Monoid.FG M ∧
    ∀ (a b : M) (n : ℕ), 0 < n → a ^ n ∣ b ^ n → a ∣ b

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass := ∀ (M : Type u) [CommMonoid M], Prop

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) : Prop :=
  ∃ L : List CommMonCat.{u}, ∀ (M : Type u) [CommMonoid M], T M → ∃ P ∈ L, Nonempty (M ≃* P)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType (V : Scheme.{u}) (f : Γ(V, ⊤)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u} :=
  fun M _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M ∧ ∃ x : V, Nonempty (M ≃* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient {M M' : Type u} [CommMonoid M] [CommMonoid M'] (q : M →* M') : Prop :=
  Function.Surjective q ∧ ∀ a b : M, q a = q b ↔ ∃ c d : M, q c = 1 ∧ q d = 1 ∧ a * c = b * d

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid {M : Type u} [CommMonoid M] (K : Set M) (k : M) : Submonoid (Algebra.GrothendieckGroup M) :=
  Submonoid.closure (Set.range (Algebra.GrothendieckGroup.of (M := M)) ∪
    {g | ∃ k' ∈ K, g = Algebra.GrothendieckGroup.of k' / Algebra.GrothendieckGroup.of k})

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated {G : Type u} [CommGroup G] (Q : Submonoid G) : Prop :=
  ∀ (g : G) (n : ℕ), 0 < n → g ^ n ∈ Q → g ∈ Q

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening {G : Type u} [CommGroup G] (Q : Submonoid G) : Prop :=
  ∃ (r : ℕ) (e : Fin r → G), (∀ i, e i ∈ Q) ∧
    (∀ q ∈ Q, ∃ (c : Fin r → ℕ) (w : G), w ∈ Q ∧ w⁻¹ ∈ Q ∧ q = w * ∏ i, e i ^ c i) ∧
    ∀ c c' : Fin r → ℕ, (∃ w : G, w ∈ Q ∧ w⁻¹ ∈ Q ∧ ∏ i, e i ^ c i = w * ∏ i, e i ^ c' i) → c = c'

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule where
  centerSet : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u} → ∀ (M : Type u) [CommMonoid M], Set M

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.IsAdmissible (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}) : Prop :=
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M M' : Type u) [CommMonoid M] [CommMonoid M'], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M' → T M → T M' →
      ∀ e : M ≃* M', R.centerSet T M' = e '' R.centerSet T M) ∧
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M : Type u) [CommMonoid M], ∀ a ∈ R.centerSet T M, ∀ b : M, a * b ∈ R.centerSet T M) ∧
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M : Type u) [CommMonoid M], (∃ z : M, ∀ m : M, z * m = z) → (1 : M) ∈ R.centerSet T M) ∧
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → T M →
      ∃ s : Finset M, (↑s ⊆ R.centerSet T M) ∧ ∀ k ∈ R.centerSet T M, ∃ i ∈ s, ∃ p : M, k = i * p) ∧
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M M' : Type u) [CommMonoid M] [CommMonoid M'], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M' → T M → T M' →
      ∀ q : M →* M', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q → R.centerSet T M' = q '' R.centerSet T M) ∧
  (∀ (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → T M →
      ∀ k ∈ R.centerSet T M, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (R.centerSet T M) k) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (R.centerSet T M) k))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks (V : Scheme.{u}) (J : ∀ x : V, Ideal (V.presheaf.stalk x)) : V.IdealSheafData :=
  Scheme.IdealSheafData.ofIdeals fun U => ⨅ x : U.1, (J x.1).comap (V.presheaf.germ U.1 x.1 x.2).hom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}) (V : Scheme.{u}) (f : Γ(V, ⊤)) (x : V) : Ideal (V.presheaf.stalk x) :=
  Ideal.span {a | ∃ h : Associates.mk a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x,
    (⟨Associates.mk a, h⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) ∈ R.centerSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x)}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.centerIdeal (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}) : ∀ V : Scheme.{u}, Γ(V, ⊤) → V.IdealSheafData :=
  fun V f => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsLocallyGenerated (V : Scheme.{u}) (J : ∀ x : V, Ideal (V.presheaf.stalk x)) : Prop :=
  ∀ x : V, ∃ (U : V.affineOpens) (_ : x ∈ U.1) (s : Finset Γ(V, U.1)),
    ∀ (y : V) (hy : y ∈ U.1), J y = Ideal.span ((V.presheaf.germ U.1 y hy).hom '' ↑s)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing {R : Type u} [CommRing R] (s : Finset R) (k : R) : Subalgebra R (Localization.Away k) :=
  Algebra.adjoin R ((fun a => algebraMap R (Localization.Away k) a * IsLocalization.Away.invSelf k) '' ↑s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleMonoidalRuleExists : Prop := ∃ R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}, R.IsAdmissible

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
