import Desingularization.LogResolution.PolydiscSubstitutions.SumFinZeroRename
import Desingularization.LogResolution.UniformizationStates.PowerSeriesAlgHomExt
import Desingularization.LogResolution.ContractionFlows.ScaledLineSubstitution
import Desingularization.LogResolution.ContractionFlows.NormalFormPBasis
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {K R : Type u} [Field K] [CommRing R] {N m p : ℕ} [Fact p.Prime] [CharP R p]

theorem ringHom_eq_of_constantCoeff_eq_of_pBasis (Ψ₁ Ψ₂ : K →+* MvPowerSeries (Fin N) R) (τ : Fin m → K)
    (hspan : ∀ g, ∃ a : (Fin m → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p)
    (hc : ∀ g, constantCoeff (Ψ₁ g) = constantCoeff (Ψ₂ g)) (hτ : ∀ i, Ψ₁ (τ i) = Ψ₂ (τ i)) :
    Ψ₁ = Ψ₂ := by
  have hall : ∀ M g, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox p M (Ψ₁ g) (Ψ₂ g) := by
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
      refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.sum _ fun I _ => Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.mul ?_ (ih (a I)).pow_char
      have : Ψ₁ (evalMonomial τ I) = Ψ₂ (evalMonomial τ I) := by simp [evalMonomial, map_prod, map_pow, hτ]
      rw [this]; exact Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.refl _ _ _
  ext g I
  exact hall (I.degree + 1) g I (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.isInBox_degree_add_one p (Fact.out : p.Prime).two_le I)

noncomputable def substRenameSucc {J : ℕ} (T' : K →+* MvPowerSeries (Fin J) R) (ψ : Fin J → MvPowerSeries (Option (Fin J)) R)
    (hs : HasSubst ψ) : K →+* MvPowerSeries (Fin (J + 1)) R :=
  ((renameEquiv R (finSuccEquiv J).symm).toAlgHom.comp (substAlgHom hs)).toRingHom.comp T'

lemma substRenameSucc_apply {J : ℕ} (T' : K →+* MvPowerSeries (Fin J) R) (ψ : Fin J → MvPowerSeries (Option (Fin J)) R)
    (hs : HasSubst ψ) (x : K) : substRenameSucc T' ψ hs x = rename (finSuccEquiv J).symm (subst ψ (T' x)) := by
  simp [substRenameSucc, coe_substAlgHom]

theorem eq_of_subst_pBasis_eq {J : ℕ} (T' : K →+* MvPowerSeries (Fin J) R) (u : Fin J → K) (c : Fin J → R)
    (hu : ∀ l, T' (u l) = C (c l) + X l)
    (tt : Fin m → K) (hspan : ∀ g, ∃ a : (Fin m → Fin p) → K, g = ∑ I, evalMonomial tt I * a I ^ p)
    (ψ₁ ψ₂ : Fin J → MvPowerSeries (Option (Fin J)) R) (h1 : ∀ l, constantCoeff (ψ₁ l) = 0)
    (h2 : ∀ l, constantCoeff (ψ₂ l) = 0) (ht : ∀ i, subst ψ₁ (T' (tt i)) = subst ψ₂ (T' (tt i))) :
    ψ₁ = ψ₂ := by
  have hs1 : HasSubst ψ₁ := hasSubst_of_constantCoeff_zero h1
  have hs2 : HasSubst ψ₂ := hasSubst_of_constantCoeff_zero h2
  have key := ringHom_eq_of_constantCoeff_eq_of_pBasis (substRenameSucc T' ψ₁ hs1) (substRenameSucc T' ψ₂ hs2) tt hspan (fun x => by
      rw [substRenameSucc_apply, substRenameSucc_apply, constantCoeff_rename, constantCoeff_rename,
        Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero h1, Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero h2])
    (fun i => by rw [substRenameSucc_apply, substRenameSucc_apply, ht])
  funext l
  have h3 := congrArg (fun F => F (u l)) key
  simp only [substRenameSucc_apply] at h3
  have h4 := (rename_injective (R := R) (finSuccEquiv J).symm.toEmbedding) h3
  rw [hu, ← coe_substAlgHom hs1, ← coe_substAlgHom hs2, map_add, map_add,
    coe_substAlgHom, coe_substAlgHom, subst_X hs1, subst_X hs2, subst_C, subst_C] at h4
  exact add_left_cancel h4
end

section
variable {k P : Type u} [Field k] [NormedField P] [Algebra k P]

abbrev extensionComp (E₀ : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k P) (E : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k E₀.Q) : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k P where
  Q := E.Q
  big := E.big
  i := E.i.comp E₀.i
  iso := fun x => by rw [AlgHom.comp_apply, E.iso, E₀.iso]

lemma extensionComp_embedding (E₀ : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k P) (E : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k E₀.Q) (x : P) :
    (extensionComp E₀ E).i x = E.i (E₀.i x) := rfl

abbrev extensionId (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) :
    Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k Q where
  Q := Q
  big := hQ
  i := AlgHom.id k Q
  iso := fun _ => rfl
end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
