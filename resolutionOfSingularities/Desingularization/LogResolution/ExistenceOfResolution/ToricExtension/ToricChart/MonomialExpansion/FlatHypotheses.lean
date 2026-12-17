import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.FlatHypotheses
open scoped BigOperators
section
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomialIdeal_addMonoidAlgebra_eq_span (E : Set (Fin r → ℤ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (AddMonoidAlgebra k Q) E =
    Ideal.span (AddMonoidAlgebra.of' k Q '' {q : Q | (q : Fin r → ℤ) ∈ E}) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial
  congr 1
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_of_single_mul_mem [IsDomain k] (p : k) (hp : p ≠ 0) (E : Set (Fin r → ℤ)) (x : AddMonoidAlgebra k Q)
    (h : AddMonoidAlgebra.single 0 p * x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (AddMonoidAlgebra k Q) E) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (AddMonoidAlgebra k Q) E := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomialIdeal_addMonoidAlgebra_eq_span, AddMonoidAlgebra.mem_ideal_span_of'_image] at h ⊢
  intro m hm
  apply h m
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single_zero_mul]
  exact mul_ne_zero hp (Finsupp.mem_support_iff.1 hm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomialIdeal_eq_map (M : Type u) [CommRing M] [Algebra (AddMonoidAlgebra k Q) M] (E : Set (Fin r → ℤ)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q M E = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (AddMonoidAlgebra k Q) E).map (algebraMap (AddMonoidAlgebra k Q) M) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_of_const_mul_mem_of_flat [IsDomain k] (p : k) (hp : p ≠ 0) (E : Set (Fin r → ℤ)) (M : Type u) [CommRing M]
    [Algebra (AddMonoidAlgebra k Q) M] [Module.Flat (AddMonoidAlgebra k Q) M] (x : M)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q M p * x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q M E) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q M E := by
  set B := AddMonoidAlgebra k Q
  set J := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q B E
  set p' : B := AddMonoidAlgebra.single 0 p
  let f : (B ⧸ J) →ₗ[B] (B ⧸ J) := LinearMap.lsmul B (B ⧸ J) p'
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have : Ideal.Quotient.mk J (p' * b) = 0 := by
      rw [map_mul, ← smul_eq_mul]; exact hy
    rw [Ideal.Quotient.eq_zero_iff_mem] at this ⊢
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_of_single_mul_mem p hp E b this
  have hg := Module.Flat.rTensor_preserves_injective_linearMap (M := M) f hf
  have key : ∀ y : M, y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q M E ↔ (Submodule.Quotient.mk y : M ⧸ (J • (⊤ : Submodule B M))) = 0 := by
    intro y
    rw [Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.monomialIdeal_eq_map]
  have h1 : TensorProduct.quotTensorEquivQuotSMul M J (Ideal.Quotient.mk J p' ⊗ₜ[B] x) = 0 := by
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, ← key, Algebra.smul_def]; exact h
  have h2 : Ideal.Quotient.mk J p' ⊗ₜ[B] x = 0 := by
    rw [← (TensorProduct.quotTensorEquivQuotSMul M J).map_zero] at h1
    exact (TensorProduct.quotTensorEquivQuotSMul M J).injective h1
  have h3 : (1 : B ⧸ J) ⊗ₜ[B] x = 0 := by
    apply hg
    rw [map_zero, LinearMap.rTensor_tmul]
    convert h2 using 2
    show p' • (1 : B ⧸ J) = _
    rw [Algebra.smul_def, mul_one]; rfl
  rw [key]
  have h4 := congrArg (TensorProduct.quotTensorEquivQuotSMul M J) h3
  rw [← map_one (Ideal.Quotient.mk J), TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul,
    (TensorProduct.quotTensorEquivQuotSMul M J).map_zero] at h4
  exact h4
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.flatHypothesesOfEtaleHypotheses_of_regular (k : Type u) [CommRing k] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsRegularOfEtale k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FlatHypothesesOfEtaleHypotheses k := by
  intro r Q c p S _ _ _ z _ FF h
  have := h.dom; have := h.noethk; have := h.tower; have := h.etale
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 h.toric.1
  have : IsNoetherianRing (AddMonoidAlgebra k Q) := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) := inferInstance
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S
  have : Module.Flat (AddMonoidAlgebra k Q) S := Module.Flat.trans _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S
  exact ⟨h.dom, h.noethk, h.p0, h.pmax, h.toric, inferInstance, inferInstance, h.FFz, h.bdry, h.sub_const_mem_monomialIdeal,
    fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_monomialIdeal_of_const_mul_mem_of_flat p h.p0 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) x hx, (hR Q c p S z FF h).1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.FlatHypotheses
