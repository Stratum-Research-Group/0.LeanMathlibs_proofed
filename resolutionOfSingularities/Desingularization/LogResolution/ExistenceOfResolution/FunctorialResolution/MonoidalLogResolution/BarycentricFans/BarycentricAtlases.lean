import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
open scoped BigOperators

universe u

section

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone where
  support : Finset ℕ
  lattice : AddSubgroup (ℕ → ℤ)

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.IsAdmissible (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) : Prop :=
  (∀ l ∈ c.lattice, ∀ j ∉ c.support, l j = 0) ∧ ∀ x : ℕ → ℤ, (∀ j ∉ c.support, x j = 0) → ∃ n : ℕ, 0 < n ∧ n • x ∈ c.lattice

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict (B : Finset ℕ) : (ℕ → ℤ) →+ (ℕ → ℤ) where
  toFun l j := if j ∈ B then l j else 0
  map_zero' := by funext j; simp
  map_add' a b := by funext j; by_cases h : j ∈ B <;> simp [h]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.face (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (B : Finset ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone := ⟨B, c.lattice.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict B)⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (A : Finset ℕ) (l t : ℕ → ℚ) : ℚ := ∑ j ∈ A, l j * t j

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveOrthant (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) : Set (ℕ → ℚ) := {t | (∀ j ∉ c.support, t j = 0) ∧ ∀ j, 0 ≤ t j}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.dualLattice (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) : Set (ℕ → ℚ) :=
  {t | (∀ j ∉ c.support, t j = 0) ∧ ∀ l ∈ c.lattice, ∃ z : ℤ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (fun j => (l j : ℚ)) t = z}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R : Finset (ℕ → ℚ)) : Set (ℕ → ℚ) :=
  {t | ∃ a : (ℕ → ℚ) → ℚ, (∀ r ∈ R, 0 ≤ a r) ∧ t = ∑ r ∈ R, a r • r}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.IsUnimodularBasis (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (R : Finset (ℕ → ℚ)) : Prop :=
  R.card = c.support.card ∧ (↑R ⊆ c.dualLattice ∩ c.positiveOrthant) ∧ LinearIndependent ℚ (fun r : R => (r : ℕ → ℚ)) ∧
    ∀ t ∈ c.dualLattice, t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R → ∃ n : (ℕ → ℚ) → ℕ, t = ∑ r ∈ R, (n r : ℚ) • r

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (L : Set _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) : Prop :=
  ∀ c ∈ L,
    (∀ B ⊆ c.support, ∀ t, (∀ j ∉ B, t j = 0) → ψ (c.face B) t = ψ c t) ∧
    (∀ t ∈ c.positiveOrthant, 0 ≤ ψ c t) ∧
    ∃ (F : Finset (ℕ → ℚ)) (hF : F.Nonempty), (∀ t ∈ c.positiveOrthant, ψ c t = F.inf' hF (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t)) ∧
      ∀ l ∈ F, ∃ R, c.IsUnimodularBasis R ∧ {t | t ∈ c.positiveOrthant ∧ ψ c t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t} = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LocalResolutionExists : Prop :=
  ∀ L : Set _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone, L.Finite → (∀ c ∈ L, c.IsAdmissible) → (∀ c ∈ L, ∀ B ⊆ c.support, c.face B ∈ L) →
    ∃ ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution L ψ

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas (M : Type u) [CommMonoid M] where
  charts : Set (Finset (Submonoid M))
  cone : Finset (Submonoid M) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone
  evaluation : Finset (Submonoid M) → M →* Multiplicative (ℕ → ℤ)
  locate : (M →* Multiplicative ℕ) → Finset (Submonoid M) × (ℕ → ℚ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.rationalEvaluation {M : Type u} [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (s : Finset (Submonoid M)) (m : M) : ℕ → ℚ :=
  fun j => ((Multiplicative.toAdd (B.evaluation s m) j : ℤ) : ℚ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.IsAdmissible {M : Type u} [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) : Prop :=
  B.charts.Finite ∧
  (∀ s ∈ B.charts, (B.cone s).IsAdmissible ∧
    (B.cone s).lattice = AddSubgroup.closure (Set.range fun m => Multiplicative.toAdd (B.evaluation s m))) ∧
  (∀ s ∈ B.charts, ∀ s' ⊆ s, s' ∈ B.charts ∧ ∃ Bl ⊆ (B.cone s).support, B.cone s' = (B.cone s).face Bl ∧
    ∀ m, Multiplicative.toAdd (B.evaluation s' m) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict Bl (Multiplicative.toAdd (B.evaluation s m))) ∧
  (∀ s ∈ B.charts, ∀ m j, 0 ≤ Multiplicative.toAdd (B.evaluation s m) j) ∧ (∀ s ∈ B.charts, ∀ j ∈ (B.cone s).support, 1 ≤ j) ∧
  (∀ u : M →* Multiplicative ℕ, (B.locate u).1 ∈ B.charts ∧ (B.locate u).2 ∈ (B.cone (B.locate u).1).dualLattice ∩ (B.cone (B.locate u).1).positiveOrthant ∧
    (∀ j ∈ (B.cone (B.locate u).1).support, 0 < (B.locate u).2 j) ∧
    ∀ m, ((Multiplicative.toAdd (u m) : ℕ) : ℚ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone (B.locate u).1).support (B.rationalEvaluation (B.locate u).1 m) (B.locate u).2) ∧
  (∀ (u : M →* Multiplicative ℕ) (s : Finset (Submonoid M)) (t : ℕ → ℚ), s ∈ B.charts → t ∈ (B.cone s).positiveOrthant →
    (∀ j ∈ (B.cone s).support, 0 < t j) → (∀ m, ((Multiplicative.toAdd (u m) : ℕ) : ℚ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (B.rationalEvaluation s m) t) →
    B.locate u = (s, t)) ∧
  (∀ s ∈ B.charts, ∀ t ∈ (B.cone s).dualLattice ∩ (B.cone s).positiveOrthant, (∀ j ∈ (B.cone s).support, 0 < t j) → ∃ u, B.locate u = (s, t))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction {M : Type u} [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (N : ℕ) (u : M →* Multiplicative ℕ) : ℚ :=
  ∑ j ∈ (B.cone (B.locate u).1).support, (N : ℚ) ^ j * (B.locate u).2 j

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.IsProjective {M : Type u} [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) : Prop :=
  ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ u v : M →* Multiplicative ℕ,
    B.correction N u + B.correction N v ≤ B.correction N (u * v) ∧
    ((¬ ∃ s ∈ B.charts, (B.locate u).1 ⊆ s ∧ (B.locate v).1 ⊆ s) → B.correction N u + B.correction N v < B.correction N (u * v))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsNaturalBarycentric (Bary : ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) : Prop :=
  (∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → (Bary M).IsAdmissible ∧ (Bary M).IsProjective) ∧
  (∀ (M M' : Type u) [CommMonoid M] [CommMonoid M'], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M' → ∀ e : M ≃* M',
    ∀ u' : M' →* Multiplicative ℕ, ((Bary M').locate u').2 = ((Bary M).locate (u'.comp e.toMonoidHom)).2 ∧
      (Bary M').cone ((Bary M').locate u').1 = (Bary M).cone ((Bary M).locate (u'.comp e.toMonoidHom)).1) ∧
  (∀ (M M' : Type u) [CommMonoid M] [CommMonoid M'], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M' → ∀ q : M →* M', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q →
    ∀ u' : M' →* Multiplicative ℕ, ((Bary M').locate u').2 = ((Bary M).locate (u'.comp q)).2 ∧
      (Bary M').cone ((Bary M').locate u').1 = (Bary M).cone ((Bary M).locate (u'.comp q)).1)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.conesOfType (Bary : ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) : Set _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone :=
  {c | ∃ (M : Type u) (_ : CommMonoid M), T M ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M ∧ ∃ s ∈ (Bary M).charts, (Bary M).cone s = c}

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.OrderData where
  order : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ
  level : ℕ
  denominator : ℕ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.order (Bary : ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.OrderData) (M : Type u) [CommMonoid M]
    (u : M →* Multiplicative ℕ) : ℚ :=
  (d.denominator : ℚ) * (d.order ((Bary M).cone ((Bary M).locate u).1) ((Bary M).locate u).2 + (Bary M).correction d.level u)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor (Bary : ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.OrderData) (M : Type u) [CommMonoid M]
    (u : M →* Multiplicative ℕ) : ℕ :=
  (⌊_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.order Bary d M u⌋).toNat

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder {M : Type u} [CommMonoid M] (φ : (M →* Multiplicative ℕ) → ℕ) : Set M :=
  {m | ∀ u : M →* Multiplicative ℕ, φ u ≤ Multiplicative.toAdd (u m)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsAdmissibleOrderData (Bary : ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) (d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.OrderData) : Prop :=
  ∀ (M : Type u) [CommMonoid M], T M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor Bary d M 1 = 0 ∧
    (∃ L : Finset (M × M), L.Nonempty ∧ ∀ u : M →* Multiplicative ℕ,
      (∀ p ∈ L, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor Bary d M u : ℤ) ≤
        ((Multiplicative.toAdd (u p.1) : ℕ) : ℤ) - ((Multiplicative.toAdd (u p.2) : ℕ) : ℤ)) ∧
      ∃ p ∈ L, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor Bary d M u : ℤ) =
        ((Multiplicative.toAdd (u p.1) : ℕ) : ℤ) - ((Multiplicative.toAdd (u p.2) : ℕ) : ℤ)) ∧
    (∃ s : Finset M, (↑s ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor Bary d M)) ∧ ∀ k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor Bary d M), ∃ i ∈ s, ∃ p : M, k = i * p) ∧
    ∀ k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor Bary d M), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor Bary d M)) k) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.orderFloor Bary d M)) k)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
