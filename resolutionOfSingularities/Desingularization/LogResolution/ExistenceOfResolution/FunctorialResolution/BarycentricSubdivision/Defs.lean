import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
open scoped BigOperators

universe u

section

noncomputable section

variable {M : Type u} [CommMonoid M]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (u : M →* Multiplicative ℕ) (m : M) : ℕ := Multiplicative.toAdd (u m)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace (F : Submonoid M) : Prop := ∃ u : M →* Multiplicative ℕ, MonoidHom.mker u = F

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom (a : M →* Multiplicative ℕ) : Prop :=
  a ≠ 1 ∧ ∀ v w : M →* Multiplicative ℕ, a = v * w → v = 1 ∨ w = 1

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (F : Submonoid M) : M →* Multiplicative ℕ :=
  ∏ᶠ (a : M →* Multiplicative ℕ) (_ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsAtom a ∧ F ≤ MonoidHom.mker a), a

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness (b : Submonoid M → (M →* Multiplicative ℕ)) : Prop :=
  ∀ F, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace F → F ≠ ⊤ → MonoidHom.mker (b F) = F

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel (F : Submonoid M) : ℕ := Set.ncard {G : Submonoid M | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤ ∧ F ≤ G}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains : Set (Finset (Submonoid M)) :=
  {s | (∀ F ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace F ∧ F ≠ ⊤) ∧ ∀ F ∈ s, ∀ G ∈ s, F ≤ G ∨ G ≤ F}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval (b : Submonoid M → (M →* Multiplicative ℕ)) (s : Finset (Submonoid M)) (m : M) : ℕ → ℤ :=
  ∑ F ∈ s, Pi.single (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℤ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_one (b : Submonoid M → (M →* Multiplicative ℕ)) (s : Finset (Submonoid M)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s 1 = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_mul (b : Submonoid M → (M →* Multiplicative ℕ)) (s : Finset (Submonoid M)) (m n : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s (m * n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s n := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [map_mul, toAdd_mul, Nat.cast_add, Pi.single_add]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEvalHom (b : Submonoid M → (M →* Multiplicative ℕ)) (s : Finset (Submonoid M)) : M →* Multiplicative (ℕ → ℤ) where
  toFun m := Multiplicative.ofAdd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m)
  map_one' := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_one]; rfl
  map_mul' m n := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_mul]; rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone (b : Submonoid M → (M →* Multiplicative ℕ)) (s : Finset (Submonoid M)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone :=
  ⟨s.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel, AddSubgroup.closure (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s))⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition (b : Submonoid M → (M →* Multiplicative ℕ)) (u : M →* Multiplicative ℕ)
    (p : Finset (Submonoid M) × (ℕ → ℚ)) : Prop :=
  p.1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains ∧ p.2 ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b p.1).positiveOrthant ∧ (∀ j ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b p.1).support, 0 < p.2 j) ∧
    ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m : ℚ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b p.1).support (fun j => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b p.1 m j : ℤ) : ℚ)) p.2

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition (b : Submonoid M → (M →* Multiplicative ℕ)) (u : M →* Multiplicative ℕ) :
    Finset (Submonoid M) × (ℕ → ℚ) :=
  if h : ∃ p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p then h.choose else (∅, 0)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf (b : Submonoid M → (M →* Multiplicative ℕ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEvalHom b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas (M : Type u) [CommMonoid M] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (M := M))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.BarycenterIsFaceWitness : Prop := ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter (M := M))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.UniqueDecomposition : Prop := ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → ∀ b : Submonoid M → (M →* Multiplicative ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b →
  ∀ u : M →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.AtlasWellFormed : Prop := ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → ∀ b : Submonoid M → (M →* Multiplicative ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b →
  (∀ u : M →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) → (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf b).IsAdmissible

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.AtlasProjective : Prop := ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → ∀ b : Submonoid M → (M →* Multiplicative ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b →
  (∀ u : M →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) → (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf b).IsProjective

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.DecompositionIsoInvariant : Prop :=
  ∀ (M M' : Type u) [CommMonoid M] [CommMonoid M'], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M' →
    (∀ u : M →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter u p) → (∀ u : M' →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter u p) →
    ∀ e : M ≃* M', ∀ u' : M' →* Multiplicative ℕ,
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M').locate u').2 = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M).locate (u'.comp e.toMonoidHom)).2 ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M').cone ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M').locate u').1 = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M).cone ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M).locate (u'.comp e.toMonoidHom)).1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.DecompositionFaceQuotientInvariant : Prop :=
  ∀ (M M' : Type u) [CommMonoid M] [CommMonoid M'], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M' →
    (∀ u : M →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter u p) → (∀ u : M' →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycenter u p) →
    ∀ q : M →* M', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsFaceQuotient q → ∀ u' : M' →* Multiplicative ℕ,
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M').locate u').2 = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M).locate (u'.comp q)).2 ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M').cone ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M').locate u').1 = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M).cone ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.barycentricAtlas M).locate (u'.comp q)).1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
