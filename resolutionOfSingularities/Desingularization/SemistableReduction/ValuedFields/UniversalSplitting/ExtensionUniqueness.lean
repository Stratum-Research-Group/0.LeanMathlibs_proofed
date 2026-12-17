import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.Elimination
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FrobeniusUniqueness
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LinearSubstitution
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TransformedBasis
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes

section
variable {K R : Type u} [Field K] [CommRing R] {N m p : ℕ} [Fact p.Prime] [CharP R p]

theorem hom_unique (Ψ₁ Ψ₂ : K →+* MvPowerSeries (Fin N) R) (τ : Fin m → K)
    (hspan : ∀ g, ∃ a : (Fin m → Fin p) → K, g = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial τ I * a I ^ p)
    (hc : ∀ g, constantCoeff (Ψ₁ g) = constantCoeff (Ψ₂ g)) (hτ : ∀ i, Ψ₁ (τ i) = Ψ₂ (τ i)) :
    Ψ₁ = Ψ₂ := by
  have hall : ∀ M g, BoxEquiv p M (Ψ₁ g) (Ψ₂ g) := by
    intro M
    induction M with
    | zero =>
      intro g I hI
      have : I = 0 := Finsupp.ext fun i => by have := hI i; simp at this; simp [this]
      subst this
      simpa [coeff_zero_eq_constantCoeff_apply] using hc g
    | succ M ih =>
      intro g
      obtain ⟨a, rfl⟩ := hspan g
      simp only [map_sum, map_mul, map_pow]
      refine BoxEquiv.sum _ fun I _ => BoxEquiv.mul ?_ (ih (a I)).frobenius
      have : Ψ₁ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial τ I) = Ψ₂ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial τ I) := by simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial, map_prod, map_pow, hτ]
      rw [this]; exact BoxEquiv.refl _ _ _
  ext g I
  exact hall (I.degree + 1) g I (boxBound_degree p (Fact.out : p.Prime).two_le I)

noncomputable def thetaHom {J : ℕ} (T' : K →+* MvPowerSeries (Fin J) R) (ψ : Fin J → MvPowerSeries (Option (Fin J)) R)
    (hs : HasSubst ψ) : K →+* MvPowerSeries (Fin (J + 1)) R :=
  ((renameEquiv R (finSuccEquiv J).symm).toAlgHom.comp (substAlgHom hs)).toRingHom.comp T'

lemma thetaHom_apply {J : ℕ} (T' : K →+* MvPowerSeries (Fin J) R) (ψ : Fin J → MvPowerSeries (Option (Fin J)) R)
    (hs : HasSubst ψ) (x : K) : thetaHom T' ψ hs x = rename (finSuccEquiv J).symm (subst ψ (T' x)) := by
  simp [thetaHom, coe_substAlgHom]

theorem flow_unique {J : ℕ} (T' : K →+* MvPowerSeries (Fin J) R) (u : Fin J → K) (c : Fin J → R)
    (hu : ∀ l, T' (u l) = C (c l) + X l)
    (tt : Fin m → K) (hspan : ∀ g, ∃ a : (Fin m → Fin p) → K, g = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial tt I * a I ^ p)
    (ψ₁ ψ₂ : Fin J → MvPowerSeries (Option (Fin J)) R) (h1 : ∀ l, constantCoeff (ψ₁ l) = 0)
    (h2 : ∀ l, constantCoeff (ψ₂ l) = 0) (ht : ∀ i, subst ψ₁ (T' (tt i)) = subst ψ₂ (T' (tt i))) :
    ψ₁ = ψ₂ := by
  have hs1 : HasSubst ψ₁ := hasSubst_of_constantCoeff_zero h1
  have hs2 : HasSubst ψ₂ := hasSubst_of_constantCoeff_zero h2
  have key := hom_unique (thetaHom T' ψ₁ hs1) (thetaHom T' ψ₂ hs2) tt hspan (fun x => by
      rw [thetaHom_apply, thetaHom_apply, constantCoeff_rename, constantCoeff_rename,
        Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution.constantCoeff_subst_of_constantCoeff_zero h1, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LinearSubstitution.constantCoeff_subst_of_constantCoeff_zero h2])
    (fun i => by rw [thetaHom_apply, thetaHom_apply, ht])
  funext l
  have h3 := congrArg (fun F => F (u l)) key
  simp only [thetaHom_apply] at h3
  have h4 := (rename_injective (R := R) (finSuccEquiv J).symm.toEmbedding) h3
  rw [hu, ← coe_substAlgHom hs1, ← coe_substAlgHom hs2, map_add, map_add,
    coe_substAlgHom, coe_substAlgHom, subst_X hs1, subst_X hs2, MvPowerSeries.subst_C, MvPowerSeries.subst_C] at h4
  exact add_left_cancel h4
end

section
variable {k P : Type u} [Field k] [NormedField P] [Algebra k P]

abbrev extensionComp (E₀ : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FieldExtensionData k P) (E : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FieldExtensionData k E₀.Q) : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FieldExtensionData k P where
  Q := E.Q
  big := E.big
  i := E.i.comp E₀.i
  iso := fun x => by rw [AlgHom.comp_apply, E.iso, E₀.iso]

lemma extension_comp_inclusion (E₀ : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FieldExtensionData k P) (E : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FieldExtensionData k E₀.Q) (x : P) :
    (extensionComp E₀ E).i x = E.i (E₀.i x) := rfl

abbrev extensionId (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : LargeAction k Q) :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FieldExtensionData k Q where
  Q := Q
  big := hQ
  i := AlgHom.id k Q
  iso := fun _ => rfl
end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
