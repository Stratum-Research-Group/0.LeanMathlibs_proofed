import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleOfDifferentials
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.SpanningDifferentials
open KaehlerDifferential TensorProduct MvPolynomial

universe u

section

variable {Q : Type*} [CommRing Q] {σ : Type*}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.span_differentials_eq_top_of_formallyUnramified {C : Type*} [CommRing C] [Algebra Q C]
    [Algebra (MvPolynomial σ Q) C] [IsScalarTower Q (MvPolynomial σ Q) C]
    [Algebra.FormallyUnramified (MvPolynomial σ Q) C] :
    Submodule.span C (Set.range fun i => D Q C (algebraMap (MvPolynomial σ Q) C (X i))) = ⊤ := by
  have hs : Function.Surjective (mapBaseChange Q (MvPolynomial σ Q) C) := fun x =>
    (exact_mapBaseChange_map Q (MvPolynomial σ Q) C x).mp (Subsingleton.elim _ _)
  rw [eq_top_iff, ← LinearMap.range_eq_top.mpr hs, LinearMap.range_eq_map,
    ← ((mvPolynomialBasis Q σ).baseChange C).span_eq, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨i, ?_⟩
  simp [mapBaseChange_tmul, mvPolynomialBasis_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.span_differentials_eq_top_of_formallyUnramified_algHom {C : Type*} [CommRing C] [Algebra Q C]
    (β : MvPolynomial σ Q →ₐ[Q] C) (hβ : (β : MvPolynomial σ Q →+* C).FormallyUnramified) :
    Submodule.span C (Set.range fun i => D Q C (β (X i))) = ⊤ := by
  letI := (β : MvPolynomial σ Q →+* C).toAlgebra
  haveI : IsScalarTower Q (MvPolynomial σ Q) C :=
    IsScalarTower.of_algebraMap_eq' β.comp_algebraMap.symm
  haveI : Algebra.FormallyUnramified (MvPolynomial σ Q) C := hβ
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.span_differentials_eq_top_of_formallyUnramified

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.formallyEtale_of_span_differentials_of_formallyEtale [Fintype σ] {L : Type*} [CommRing L] [Algebra Q L]
    (ψ φ : MvPolynomial σ Q →ₐ[Q] L) (hψ : (ψ : MvPolynomial σ Q →+* L).FormallyEtale)
    (hφ : Submodule.span L (Set.range fun i => D Q L (φ (X i))) = ⊤) :
    (φ : MvPolynomial σ Q →+* L).FormallyEtale := by
  have key : Algebra.FormallySmooth Q L ∧ Nonempty (Module.Basis σ L Ω[L⁄Q]) := by
    letI := (ψ : MvPolynomial σ Q →+* L).toAlgebra
    haveI : IsScalarTower Q (MvPolynomial σ Q) L :=
      IsScalarTower.of_algebraMap_eq' ψ.comp_algebraMap.symm
    haveI : Algebra.FormallyEtale (MvPolynomial σ Q) L := hψ
    exact ⟨Algebra.FormallySmooth.comp Q (MvPolynomial σ Q) L,
      ⟨((mvPolynomialBasis Q σ).baseChange L).map
        (tensorKaehlerEquivOfFormallyEtale Q (MvPolynomial σ Q) L)⟩⟩
  obtain ⟨hsm, ⟨b⟩⟩ := key
  letI := (φ : MvPolynomial σ Q →+* L).toAlgebra
  haveI : IsScalarTower Q (MvPolynomial σ Q) L :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.formallyEtale_of_span_differentials_basis b hφ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.SpanningDifferentials
