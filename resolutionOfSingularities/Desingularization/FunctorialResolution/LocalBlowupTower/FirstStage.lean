import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.LocalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

variable {k : Type u} [Field k] {j : ℕ}

def FirstStage (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) (𝔞 : Ideal Γ(W.scheme, ⊤)) (Nj Z : Scheme.{u})
    (ν : Nj ⟶ (R.T W).stage j) (σ : Z ⟶ Nj) (K2 KK₀ : Nj.IdealSheafData) (n' : ℕ) (c0 : Γ(W.scheme, ⊤)) : Prop :=
  IsNormalization ν ∧ IsNormalizedBlowup (ν ≫ (R.T W).toBase j) (Scheme.IdealSheafData.ofIdealTop 𝔞) ∧
  IsNormalizedBlowup σ K2 ∧ K2 = ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ (R.T W).toBase j)) ^ n' * KK₀ ∧
  (KK₀.support : Set Nj) ⊆ ((Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).comap (ν ≫ (R.T W).toBase j)).support ∧
  c0 ∈ nonZeroDivisors Γ(W.scheme, ⊤) ∧ (0 < n' → c0 ∈ 𝔞) ∧ c0 ∈ singularLocusIdeal R W ∧
  (∀ z : Z, (σ ≫ ν ≫ (R.T W).toBase j) z ⤳ w → IsRegularLocalRing (Z.presheaf.stalk z) ∧
    ∃ t ∈ nonZeroDivisors (Z.presheaf.stalk z),
      (singularLocusIdeal R W).map ((σ ≫ ν ≫ (R.T W).toBase j).appTop ≫ Z.presheaf.germ ⊤ z trivial).hom = Ideal.span {t}) ∧
  ∀ s : ℕ, R.IsInvariantLocalCenter W w (localizedPushforwardIdeal R W w ν K2 s)

end Desingularization.FunctorialResolution.LocalBlowupTower
