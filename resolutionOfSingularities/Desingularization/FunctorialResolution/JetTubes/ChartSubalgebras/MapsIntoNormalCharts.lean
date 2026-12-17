import Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.IntegralClosureOfSpans
import Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.ComapOfPrincipalCharts
import Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.NormalLocalizations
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

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_normalize (B : Subalgebra k K) : B ≤ Desingularization.LogRegularModels.normalization B := by
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral B x from isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))

end

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

theorem parameter_mem_base (D : S.PatchAtlas) (a : Fin D.numPatches) : S.tCoordinate ∈ D.blowupChart a := by
  have h0 : S.tCoordinate ∈ S.baseAlgebra :=
    Algebra.subset_adjoin (Or.inl ⟨Sum.inr (Sum.inl ()), rfl⟩)
  have h1 : S.tCoordinate ∈ D.patchRing a :=
    le_away _ _ (le_away _ _ (le_normalize _ h0))
  exact le_normalize _ (Algebra.subset_adjoin (Or.inl h1))

theorem selected_mem_base (D : S.PatchAtlas) (hG : D.IsAdmissible) (a : Fin D.numPatches) (e : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) :
    D.mixedGenerator a e ∈ D.blowupChart a := by
  rcases e with e | j
  · exact hG.weightedFittingGenerator_mem a e
  · exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (parameter_mem_base D a) _) (hG.fittingGenerator_mem a j)

theorem selected_ne_zero (D : S.PatchAtlas) (hG : D.IsAdmissible) (hT : S.tCoordinate ≠ 0) (a : Fin D.numPatches) (e : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) :
    D.mixedGenerator a e ≠ 0 := by
  rcases e with e | j
  · exact hG.weightedFittingGenerator_ne_zero a e
  · exact mul_ne_zero (pow_ne_zero _ hT) (hG.fittingGenerator_ne_zero a j)

theorem chart_maps_into_normal_of_principal_ideals {L : Type u} [Field L] [Algebra k L] (Ψ : S.AmbientFunctionField →ₐ[k] L) (D : S.PatchAtlas) (hG : D.IsAdmissible) (a : Fin D.numPatches)
    {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) (hft : Algebra.FiniteType k R) (hD0 : ∀ x ∈ D.blowupChart a, Ψ x ∈ R)
    (hT : Ψ S.tCoordinate ≠ 0) (δ : R)
    (hJT : ∃ n : ℕ, (⟨Ψ S.tCoordinate, hD0 _ (parameter_mem_base D a)⟩ : R) ^ n ∈
      Ideal.span (Set.range fun j => (⟨Ψ (D.fittingGenerator a j), hD0 _ (hG.fittingGenerator_mem a j)⟩ : R)))
    (hNT : ∃ n : ℕ, (⟨Ψ S.tCoordinate, hD0 _ (parameter_mem_base D a)⟩ : R) ^ n ∈
      Ideal.span (Set.range fun e => (⟨Ψ (D.mixedGenerator a e), hD0 _ (selected_mem_base D hG a e)⟩ : R)))
    (hδT : ∃ n : ℕ, (⟨Ψ S.tCoordinate, hD0 _ (parameter_mem_base D a)⟩ : R) ^ n ∈ Ideal.span {δ})
    (hvJ : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ y : HahnArc k κ R ⟨Ψ S.tCoordinate, hD0 _ (parameter_mem_base D a)⟩,
        supNorm y (Ideal.span (Set.range fun j => (⟨Ψ (D.fittingGenerator a j), hD0 _ (hG.fittingGenerator_mem a j)⟩ : R)) : Set R) =
          supNorm y (Ideal.span {δ} : Set R))
    (hvN : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ y : HahnArc k κ R ⟨Ψ S.tCoordinate, hD0 _ (parameter_mem_base D a)⟩,
        supNorm y (Ideal.span (Set.range fun e => (⟨Ψ (D.mixedGenerator a e), hD0 _ (selected_mem_base D hG a e)⟩ : R)) : Set R) =
          supNorm y (Ideal.span {(⟨Ψ S.tCoordinate, hD0 _ (parameter_mem_base D a)⟩ : R) ^ S.M * δ} : Set R)) :
    ∃ (β : Fin (D.numFittingGenerators a) → R) (ν : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a) → R),
      (∀ j, Ψ (D.fittingGenerator a j) = δ * β j) ∧ (∀ e, Ψ (D.mixedGenerator a e) = Ψ S.tCoordinate ^ S.M * δ * ν e) ∧
      Ideal.span (Set.range fun x : Fin (D.numFittingGenerators a) × (Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) => β x.1 * ν x.2) = ⊤ ∧
      ∀ j₀ e₀, (β j₀ : L) * ν e₀ ≠ 0 ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (Desingularization.SemistableReduction.BirationalAlgebra.away R ((β j₀ : L) * ν e₀)) ∧
        ∀ x ∈ D.affineChart (Sigma.mk a (j₀, e₀) : D.ChartIndex), Ψ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away R ((β j₀ : L) * ν e₀) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsIntegrallyClosed R := isIntegrallyClosed_of_normal hR
  set T : R := ⟨Ψ S.tCoordinate, hD0 _ (parameter_mem_base D a)⟩ with hTdef
  have hT0 : T ≠ 0 := fun h => hT (congrArg Subtype.val h)
  have hTnz : T ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hT0
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := hδT
    rw [Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hn
    exact hT0 (pow_eq_zero_iff'.mp hn).1
  have hMδ0 : T ^ S.M * δ ≠ 0 := mul_ne_zero (pow_ne_zero _ hT0) hδ0
  have hJ := eq_span_of_supNorm_eq hft T hTnz _ δ hJT hδT hvJ
  have hN := eq_span_of_supNorm_eq hft T hTnz _ (T ^ S.M * δ) hNT
    (by
      obtain ⟨n, hn⟩ := hδT
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
      refine ⟨n + S.M, Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩⟩
      rw [pow_add, ← hc]
      ring) hvN
  obtain ⟨β, hβ, hβtop⟩ := exists_factor_of_span_eq_span_singleton hδ0 hJ
  obtain ⟨ν, hν, hνtop⟩ := exists_factor_of_span_eq_span_singleton hMδ0 hN
  have hΨinj : Function.Injective Ψ := Ψ.toRingHom.injective
  have hβeq : ∀ j, Ψ (D.fittingGenerator a j) = (δ : L) * β j := fun j => by
    have := congrArg Subtype.val (hβ j)
    simpa using this
  have hνeq : ∀ e, Ψ (D.mixedGenerator a e) = Ψ S.tCoordinate ^ S.M * δ * ν e := fun e => by
    have := congrArg Subtype.val (hν e)
    simpa [hTdef] using this
  refine ⟨β, ν, hβeq, hνeq, span_range_mul_eq_top hβtop hνtop, ?_⟩
  intro j₀ e₀
  have hβ0 : (β j₀ : L) ≠ 0 := by
    intro h
    have h' : Ψ (D.fittingGenerator a j₀) = 0 := by rw [hβeq, h, mul_zero]
    exact hG.fittingGenerator_ne_zero a j₀ (hΨinj (h'.trans (map_zero Ψ).symm))
  have htA : S.tCoordinate ≠ 0 := fun h => hT (by rw [h, map_zero])
  have hν0 : (ν e₀ : L) ≠ 0 := by
    intro h
    have h' : Ψ (D.mixedGenerator a e₀) = 0 := by rw [hνeq, h, mul_zero]
    exact selected_ne_zero D hG htA a e₀ (hΨinj (h'.trans (map_zero Ψ).symm))
  have hprod0 : (β j₀ : L) * ν e₀ ≠ 0 := mul_ne_zero hβ0 hν0
  have hprodR : (β j₀ : L) * ν e₀ ∈ R := R.mul_mem (β j₀).2 (ν e₀).2
  have hnorm : IsNormal (away R ((β j₀ : L) * ν e₀)) := normal_away hR hprodR
  refine ⟨hprod0, hnorm, ?_⟩
  have hinv := inv_mem_away R ((β j₀ : L) * ν e₀)
  have hβinv : (β j₀ : L)⁻¹ ∈ away R ((β j₀ : L) * ν e₀) := by
    have : (β j₀ : L)⁻¹ = (ν e₀ : L) * ((β j₀ : L) * ν e₀)⁻¹ := by
      field_simp
    rw [this]
    exact Subalgebra.mul_mem _ (le_away R _ (ν e₀).2) hinv
  have hνinv : (ν e₀ : L)⁻¹ ∈ away R ((β j₀ : L) * ν e₀) := by
    have : (ν e₀ : L)⁻¹ = (β j₀ : L) * ((β j₀ : L) * ν e₀)⁻¹ := by
      field_simp
    rw [this]
    exact Subalgebra.mul_mem _ (le_away R _ (β j₀).2) hinv
  exact map_chart_mem_of_principal Ψ D a hnorm (fun x hx => le_away R _ (hD0 x hx))
    (δ := (δ : L)) (fun h => hδ0 (Subtype.ext h)) hT (fun j => (β j : L)) (fun e => (ν e : L))
    (fun j => le_away R _ (β j).2) (fun e => le_away R _ (ν e).2) hβeq hνeq j₀ e₀ hβinv hνinv

end Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras
