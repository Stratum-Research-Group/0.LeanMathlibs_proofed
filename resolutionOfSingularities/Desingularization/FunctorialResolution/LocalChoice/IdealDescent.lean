import Desingularization.FunctorialResolution.FunctorialBlowupTower.FaithfullyFlatLocalMaps
import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

lemma comap_map_of_descent_datum (hKF : Ingredients.KernelFlatBaseChangeAffine.{u}) {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g]
    [IsAffineHom g] (I : S'.IdealSheafData)
    (h : I.comap (pullback.fst g g) = I.comap (pullback.snd g g)) : (I.map g).comap g = I := by
  refine le_antisymm (Scheme.IdealSheafData.comap_map_le I g) ?_
  
  have hbase : (I.map g).comap g = Scheme.Hom.ker (pullback.snd (I.subschemeι ≫ g) g) := by
    rw [Scheme.IdealSheafData.map]
    exact hKF _ _ _ (I.subschemeι ≫ g) g
  
  have hsnd : pullback.snd (I.subschemeι ≫ g) g =
      (pullbackRightPullbackFstIso g g I.subschemeι).inv ≫
        pullback.snd I.subschemeι (pullback.fst g g) ≫ pullback.snd g g := by
    rw [pullbackRightPullbackFstIso_inv_snd_snd]
  have hker : Scheme.Hom.ker (pullback.snd I.subschemeι (pullback.fst g g)) =
      I.comap (pullback.fst g g) := by
    rw [Scheme.IdealSheafData.comap, ← pullbackSymmetry_hom_comp_fst,
      Scheme.Hom.ker_comp_of_isIso]
  rw [hbase, hsnd, Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_comp, hker, h]
  exact Scheme.IdealSheafData.le_map_comap _ _

namespace LocalChoice

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

def PairPullbackEquality : Prop :=
  ∀ (X Y : Desingularization.Functorial.Variety k) (b : SmoothMorphism Y X) (y : Y.scheme) (ξ : X.scheme) (hb : b.f y = ξ), R.IsGenericSingularPoint Y y → R.IsGenericSingularPoint X ξ →
    ∀ I : (R.localScheme Y y).IdealSheafData, R.IsResolvingLocalCenter Y y I →
    (∀ (Z : Desingularization.Functorial.Variety k) (z : Z.scheme), R.IsGenericSingularPoint Z z → ∀ (c d : SmoothMorphism Z Y) (hc : c.f z = y) (hd : d.f z = y),
      c.f ≫ b.f = d.f ≫ b.f → I.comap (R.localSchemeMapOfEq c z y hc) = I.comap (R.localSchemeMapOfEq d z y hd)) →
    I.comap (pullback.fst (R.localSchemeMapOfEq b y ξ hb) (R.localSchemeMapOfEq b y ξ hb)) =
      I.comap (pullback.snd (R.localSchemeMapOfEq b y ξ hb) (R.localSchemeMapOfEq b y ξ hb))

theorem tower_ideal_descent_of_pair_equality (hKF : Ingredients.KernelFlatBaseChangeAffine.{u}) (hPE : PairPullbackEquality R) : TowerIdealDescent R := by
  intro X Y b y ξ hb hY hX I hI hpair
  subst hb
  have hpe := hPE X Y b y _ rfl hY hX I hI hpair
  have : Flat (R.localSchemeMapOfEq b y (b.f y) rfl) := R.flat_localMap b y
  have : Surjective (R.localSchemeMapOfEq b y (b.f y) rfl) := R.surjective_localMap b y
  have : IsAffineHom (R.localSchemeMapOfEq b y (b.f y) rfl) := R.isAffineHom_localMap b y
  exact comap_map_of_descent_datum hKF _ I hpe

end LocalChoice

namespace Ingredients

def PairPullbackEquality : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j),
    LocalChoice.PairPullbackEquality R

end Ingredients

end Desingularization.FunctorialResolution
