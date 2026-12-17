import Mathlib
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Desingularization.FunctorialResolution.FlatPullbacks

def ChartIndex (r : ℕ) : Type := {S : Finset (Fin r) // S.Nonempty}

instance instPreorderChartIndex (r : ℕ) : Preorder (ChartIndex r) where
  le S T := T.1 ⊆ S.1
  le_refl S := Finset.Subset.refl _
  le_trans _ _ _ h1 h2 := h2.trans h1

def ChartIndex.union {r : ℕ} (S T : ChartIndex r) : ChartIndex r := ⟨S.1 ∪ T.1, S.2.mono Finset.subset_union_left⟩

variable {K : Type u} [Field K]

def IsCoveredByBasicOpens (A C : Subring K) : Prop :=
  A ≤ C ∧ ∃ (m : ℕ) (g c : Fin m → K), (∀ l, g l ∈ A) ∧ (∀ l, c l ∈ C) ∧ ∑ l, c l * g l = 1 ∧
    ∀ y ∈ C, ∀ l, ∃ n : ℕ, g l ^ n * y ∈ A

structure AffineChartSystem (K : Type u) [Field K] (r : ℕ) where
  subring : ChartIndex r → Subring K
  covered_by_basic_opens : ∀ S T : ChartIndex r, S ≤ T → IsCoveredByBasicOpens (subring T) (subring S)
  sup : ∀ S T : ChartIndex r, subring (S.union T) = subring S ⊔ subring T

namespace AffineChartSystem

variable {r : ℕ} (c : AffineChartSystem K r)

lemma subring_le_of_le {S T : ChartIndex r} (h : S ≤ T) : c.subring T ≤ c.subring S := by
  exact (c.covered_by_basic_opens S T h).1

noncomputable def chartFunctor : ChartIndex r ⥤ Scheme.{u} where
  obj S := Spec (CommRingCat.of (c.subring S))
  map {S T} h := Spec.map (CommRingCat.ofHom (Subring.inclusion (c.subring_le_of_le h.le)))
  map_id S := by
    have : CommRingCat.ofHom (Subring.inclusion (c.subring_le_of_le (𝟙 S).le)) = 𝟙 _ := by ext; rfl
    rw [this, Spec.map_id]
  map_comp {S T U} f g := by
    rw [← Spec.map_comp]; rfl

noncomputable abbrev gluedScheme [∀ {S T : ChartIndex r} (h : S ⟶ T), IsOpenImmersion (c.chartFunctor.map h)]
    [(c.chartFunctor ⋙ Scheme.forget).IsLocallyDirected] : Scheme.{u} := colimit c.chartFunctor

end AffineChartSystem

noncomputable def sectionsInFunctionField (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U] : Subring X.functionField :=
  (X.germToFunctionField U).hom.range

def FlatPreimmersionStalkIso : Prop := ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [Flat j] [IsPreimmersion j] (x : X), IsIso (j.stalkMap x)

end Desingularization.FunctorialResolution.FlatPullbacks
