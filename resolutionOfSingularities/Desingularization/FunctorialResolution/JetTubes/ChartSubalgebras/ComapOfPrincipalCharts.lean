import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.Defs
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

section

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] (Ψ : K →ₐ[k] L)

theorem away_le_comap {A : Subalgebra k K} {R' : Subalgebra k L} (hA : A ≤ R'.comap Ψ) {f : K}
    (hf : (Ψ f)⁻¹ ∈ R') : Desingularization.SemistableReduction.BirationalAlgebra.away A f ≤ R'.comap Ψ := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · exact hA hx
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    show Ψ f⁻¹ ∈ R'
    rw [map_inv₀]
    exact hf

theorem normalize_le_comap {A : Subalgebra k K} {R' : Subalgebra k L} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R')
    (hA : A ≤ R'.comap Ψ) : Desingularization.LogRegularModels.normalization A ≤ R'.comap Ψ := by
  refine Algebra.adjoin_le ?_
  intro x hx
  show Ψ x ∈ R'
  apply hR'
  let φ : A →+* R' :=
    { toFun := fun a => ⟨Ψ a, hA a.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  exact IsIntegral.map_of_comp_eq φ Ψ.toRingHom (by ext a; rfl) hx

theorem normalizedBlowupChart_le_comap {A : Subalgebra k K} {R' : Subalgebra k L} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R') (hA : A ≤ R'.comap Ψ)
    {Sg : Set K} {s : K} (hS : ∀ f ∈ Sg, Ψ f / Ψ s ∈ R') : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A Sg s ≤ R'.comap Ψ := by
  apply normalize_le_comap Ψ hR'
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact hA hx
  · show Ψ (f / s) ∈ R'
    rw [map_div₀]
    exact hS f hf

end

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

theorem chart_le_comap_of_principal {L : Type u} [Field L] [Algebra k L] (Ψ : S.AmbientFunctionField →ₐ[k] L) (D : S.PatchAtlas) (a : Fin D.numPatches)
    {R' : Subalgebra k L} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R') (hD0 : D.blowupChart a ≤ R'.comap Ψ) {δ : L} (hδ : δ ≠ 0)
    (hT : Ψ S.tCoordinate ≠ 0) (β : Fin (D.numFittingGenerators a) → L) (ν : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a) → L)
    (hβ : ∀ j, β j ∈ R') (hν : ∀ e, ν e ∈ R')
    (hj : ∀ j, Ψ (D.fittingGenerator a j) = δ * β j) (hn : ∀ e, Ψ (D.mixedGenerator a e) = Ψ S.tCoordinate ^ S.M * δ * ν e)
    (j₀ : Fin (D.numFittingGenerators a)) (e₀ : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) (hβ₀ : (β j₀)⁻¹ ∈ R') (hν₀ : (ν e₀)⁻¹ ∈ R') :
    D.affineChart (Sigma.mk a (j₀, e₀) : D.ChartIndex) ≤ R'.comap Ψ := by
  have hmix : ∀ y ∈ D.mixedSet a, ∃ e, D.mixedGenerator a e = y := by
    rintro y (hy | hy)
    · obtain ⟨i, rfl⟩ := hy
      exact ⟨Sum.inl i, rfl⟩
    · obtain ⟨c, hc, z, ⟨j, rfl⟩, rfl⟩ := Set.mem_mul.mp hy
      rw [Set.mem_singleton_iff] at hc
      subst hc
      exact ⟨Sum.inr j, rfl⟩
  have hc : Ψ S.tCoordinate ^ S.M * δ * δ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hT) hδ) hδ
  have hc' : Ψ S.tCoordinate ^ S.M * δ ≠ 0 := mul_ne_zero (pow_ne_zero _ hT) hδ
  have key : ∀ j e, Ψ (D.fittingGenerator a j * D.mixedGenerator a e) =
      Ψ S.tCoordinate ^ S.M * δ * δ * (β j * ν e) := by
    intro j e
    rw [map_mul, hj, hn]
    ring
  refine away_le_comap Ψ (normalizedBlowupChart_le_comap Ψ hR' hD0 ?_) ?_
  · intro f hf
    obtain ⟨x, ⟨j, rfl⟩, y, hy, rfl⟩ := Set.mem_mul.mp hf
    obtain ⟨e, rfl⟩ := hmix y hy
    rw [key, key, mul_div_mul_left _ _ hc, div_eq_mul_inv, mul_inv]
    exact mul_mem (mul_mem (hβ j) (hν e)) (mul_mem hβ₀ hν₀)
  · show (Ψ (S.tCoordinate ^ S.M * D.fittingGenerator a j₀ / D.mixedGenerator a e₀))⁻¹ ∈ R'
    rw [map_div₀, map_mul, map_pow, hj, hn, inv_div,
      show Ψ S.tCoordinate ^ S.M * (δ * β j₀) = Ψ S.tCoordinate ^ S.M * δ * β j₀ by ring,
      mul_div_mul_left _ _ hc', div_eq_mul_inv]
    exact mul_mem (hν e₀) hβ₀

theorem map_chart_mem_of_principal {L : Type u} [Field L] [Algebra k L] (Ψ : S.AmbientFunctionField →ₐ[k] L) (D : S.PatchAtlas) (a : Fin D.numPatches)
    {R' : Subalgebra k L} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R') (hD0 : ∀ x ∈ D.blowupChart a, Ψ x ∈ R') {δ : L} (hδ : δ ≠ 0)
    (hT : Ψ S.tCoordinate ≠ 0) (β : Fin (D.numFittingGenerators a) → L) (ν : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a) → L)
    (hβ : ∀ j, β j ∈ R') (hν : ∀ e, ν e ∈ R')
    (hj : ∀ j, Ψ (D.fittingGenerator a j) = δ * β j) (hn : ∀ e, Ψ (D.mixedGenerator a e) = Ψ S.tCoordinate ^ S.M * δ * ν e)
    (j₀ : Fin (D.numFittingGenerators a)) (e₀ : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) (hβ₀ : (β j₀)⁻¹ ∈ R') (hν₀ : (ν e₀)⁻¹ ∈ R') :
    ∀ x ∈ D.affineChart (Sigma.mk a (j₀, e₀) : D.ChartIndex), Ψ x ∈ R' := by
  intro x hx
  exact chart_le_comap_of_principal Ψ D a hR' (fun y hy => hD0 y hy) hδ hT β ν hβ hν hj hn j₀ e₀ hβ₀ hν₀ hx

end Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras
