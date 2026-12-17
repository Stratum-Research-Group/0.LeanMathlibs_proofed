import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.QuotientLocalRing
open IsLocalRing TensorProduct RingTheory.Sequence
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace MiracleFlatness

theorem flat_quotient_span_singleton_of_isSMulRegular (hLC : LocalFlatnessCriterion.{u,u,u}) {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (f : B) (hf : IsSMulRegular (B ⧸ (maximalIdeal A).map (algebraMap A B)) f) :
    Module.Flat A (B ⧸ Ideal.span {f}) := by
  refine hLC A B (B ⧸ Ideal.span {f}) (maximalIdeal A) ?_ ?_ (injective_lift_lsmul_of_isSMulRegular _ f hf)
  · exact Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit (algebraMap A B) x hx
  · letI := Ideal.Quotient.field (maximalIdeal A)
    exact Module.Flat.of_free

theorem ker_mkQ_smul_top_comp_mkQ {B : Type u} [CommRing B] (J : Ideal B) (f : B) :
    LinearMap.ker ((f • (⊤ : Submodule B (B ⧸ J))).mkQ ∘ₗ J.mkQ) = J ⊔ Ideal.span {f} := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, -, hw⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hw
    refine Submodule.mem_sup.2 ⟨x - f • w, ?_, f • w, ?_, by abel⟩
    · have := J.neg_mem hw; simpa using this
    · exact Ideal.mem_span_singleton'.2 ⟨w, by simp [mul_comm]⟩
  · intro hx
    obtain ⟨j, hj, s, hs, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    refine ⟨Submodule.Quotient.mk (c : B), trivial, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have : f • c - (j + c * f) = -j := by simp [smul_eq_mul, mul_comm]
    rw [this]; exact J.neg_mem hj

theorem mk_mk_eq_zero_iff {B : Type u} [CommRing B] (K : Ideal B) (L : Ideal (B ⧸ K)) (x : B) :
    Ideal.Quotient.mk L (Ideal.Quotient.mk K x) = 0 ↔ x ∈ L.comap (Ideal.Quotient.mk K) := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]

theorem flat_quotient_ofList_of_isWeaklyRegular_of_length_eq (hLC : LocalFlatnessCriterion.{u,u,u}) (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∀ (n : ℕ) (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
      [IsLocalHom (algebraMap A B)] [Module.Flat A B] (f : List B), f.length = n → (∀ x ∈ f, x ∈ maximalIdeal B) →
      IsWeaklyRegular (B ⧸ (maximalIdeal A).map (algebraMap A B)) f → Module.Flat A (B ⧸ Ideal.ofList f) := by
  intro n
  induction n with
  | zero =>
    intro B _ _ _ _ _ _ f hl _ _
    obtain rfl := List.length_eq_zero_iff.1 hl
    refine Module.Flat.of_linearEquiv (equivOfSurjectiveOfKerEq (Ideal.Quotient.mkₐ A (Ideal.ofList ([] : List B))).toLinearMap
      LinearMap.id (Ideal.Quotient.mkₐ_surjective A _) Function.surjective_id ?_)
    ext x
    simp [Ideal.Quotient.eq_zero_iff_mem]
  | succ n ih =>
    intro B _ _ _ _ _ _ l hl hm hreg
    cases l with
    | nil => simp at hl
    | cons f rest =>
    obtain ⟨hf, hrest⟩ := (isWeaklyRegular_cons_iff _ f rest).1 hreg
    have hfm : f ∈ maximalIdeal B := hm f (by simp)
    have hK : Ideal.span {f} ≤ maximalIdeal B := (Ideal.span_singleton_le_iff_mem _).2 hfm
    letI := isLocalRing_quotient_of_le_maximalIdeal _ hK
    haveI := isLocalHom_algebraMap_quotient (A := A) _ hK
    haveI := flat_quotient_span_singleton_of_isSMulRegular hLC f hf
    let mk := Ideal.Quotient.mk (Ideal.span {f})
    have hm' : ∀ x ∈ rest.map mk, x ∈ maximalIdeal (B ⧸ Ideal.span {f}) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact mk_mem_maximalIdeal_quotient _ hK (hm y (List.mem_cons_of_mem _ hy))
    set J := (maximalIdeal A).map (algebraMap A B)
    set J' := (maximalIdeal A).map (algebraMap A (B ⧸ Ideal.span {f}))
    have hJ' : J' = J.map mk := by
      simp only [J', J, Ideal.map_map]
      rw [IsScalarTower.algebraMap_eq A B (B ⧸ Ideal.span {f})]
      rfl
    have hk2 : LinearMap.ker (Algebra.linearMap B ((B ⧸ Ideal.span {f}) ⧸ J')) = J ⊔ Ideal.span {f} := by
      ext x
      rw [LinearMap.mem_ker, Algebra.linearMap_apply, IsScalarTower.algebraMap_apply B (B ⧸ Ideal.span {f}),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, mk_mk_eq_zero_iff, hJ',
        Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    have hs2 : Function.Surjective (Algebra.linearMap B ((B ⧸ Ideal.span {f}) ⧸ J')) := by
      intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨y, by rw [Algebra.linearMap_apply, IsScalarTower.algebraMap_apply B (B ⧸ Ideal.span {f}),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq]⟩
    have hs1 : Function.Surjective ((f • (⊤ : Submodule B (B ⧸ J))).mkQ ∘ₗ J.mkQ) :=
      (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
    let e1 := equivOfSurjectiveOfKerEq _ _ hs1 hs2 ((ker_mkQ_smul_top_comp_mkQ J f).trans hk2.symm)
    have hreg' : IsWeaklyRegular ((B ⧸ Ideal.span {f}) ⧸ J') (rest.map mk) := by
      have h1 := (e1.isWeaklyRegular_congr rest).1 hrest
      have h2 := (isWeaklyRegular_map_algebraMap_iff (B ⧸ Ideal.span {f}) ((B ⧸ Ideal.span {f}) ⧸ J') rest).2 h1
      rwa [Ideal.Quotient.algebraMap_eq] at h2
    haveI := ih (B ⧸ Ideal.span {f}) (rest.map mk) (by simp at hl ⊢; omega) hm' hreg'
    let q : B →ₗ[A] (B ⧸ Ideal.span {f}) ⧸ Ideal.ofList (rest.map mk) :=
      ((Ideal.Quotient.mkₐ A _).comp (Ideal.Quotient.mkₐ A (Ideal.span {f}))).toLinearMap
    have hq : Function.Surjective q := (Ideal.Quotient.mkₐ_surjective A _).comp (Ideal.Quotient.mkₐ_surjective A _)
    refine Module.Flat.of_linearEquiv (equivOfSurjectiveOfKerEq (Ideal.Quotient.mkₐ A (Ideal.ofList (f :: rest))).toLinearMap q
      (Ideal.Quotient.mkₐ_surjective A _) hq ?_)
    ext x
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, q, AlgHom.comp_apply]
    rw [mk_mk_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_ofList,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, Ideal.ofList_cons, sup_comm]

theorem flatQuotientOfWeaklyRegularClosedFiber_of_localFlatnessCriterion (hLC : LocalFlatnessCriterion.{u,u,u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.FlatQuotientOfWeaklyRegularClosedFiber.{u} := by
  intro A B _ _ _ _ _ _ _ _ _ f hm hreg
  exact flat_quotient_ofList_of_isWeaklyRegular_of_length_eq hLC A f.length B f rfl hm hreg

end MiracleFlatness
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
