import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.DegreeCoefficients
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange
import Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.DescendedIdeals
import Desingularization.FunctorialResolution.SmoothPairIndependence.AdjoiningInverses
import Desingularization.FunctorialResolution.SmoothPairIndependence.IntegrallyClosedSpans
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.IntegralClosureIdeals
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

open TensorProduct
open scoped nonZeroDivisors

noncomputable section

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosureIdeal_span_map_eq_of_smooth [Algebra.Smooth A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ)) (X' : Subalgebra A K)
    (hN : IsNoetherianRing X') (JG : Set K) (hJG : JG ⊆ X')
    (hJ : _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.span {f : X' | (f : K) ∈ JG}) = (Ideal.span {f : X' | (f : K) ∈ JG} : Set X')) :
    _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.span {z : Algebra.adjoin B (φ '' (X' : Set K)) | (z : KB) ∈ φ '' JG}) =
      (Ideal.span {z : Algebra.adjoin B (φ '' (X' : Set K)) | (z : KB) ∈ φ '' JG} : Set _) := by
  classical
  have := hN
  have : Algebra.Smooth X' (X' ⊗[A] B) := ⟨inferInstance, inferInstance⟩
  let _ : Algebra A KB := ((algebraMap B KB).comp (algebraMap A B)).toAlgebra
  have hφa : ∀ a : A, φ (algebraMap A K a) = algebraMap A KB a := fun a => congrArg (fun f => f a) hφ
  let fK : K →ₐ[A] KB := { φ with commutes' := hφa }
  let gB : B →ₐ[A] KB := { algebraMap B KB with commutes' := fun _ => rfl }
  let βK : K ⊗[A] B →ₐ[A] KB := Algebra.TensorProduct.lift fK gB (fun _ _ => Commute.all _ _)
  let β : X' ⊗[A] B →ₐ[A] KB := βK.comp (Algebra.TensorProduct.map X'.val (AlgHom.id A B))
  have hβt : ∀ (a : X') (b : B), β (a ⊗ₜ b) = φ a * algebraMap B KB b := fun a b => rfl
  have hβKinj : Function.Injective βK := by
    let cm := Algebra.TensorProduct.comm A B K
    let ψ : B ⊗[A] K →+* KB := βK.toRingHom.comp cm.toRingEquiv.toRingHom
    have hψ : Function.Injective ψ := by
      have hψe : ∀ t, ψ t = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]
        | tmul b x =>
          show βK (cm (b ⊗ₜ x)) = _
          rw [Algebra.TensorProduct.comm_tmul, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField_tmul]
          show φ x * algebraMap B KB b = _
          rw [mul_comm]
        | add s t hs ht => rw [map_add, map_add, hs, ht]
      intro s t hst
      exact hinj ((hψe s).symm.trans (hst.trans (hψe t)))
    intro x x' h
    apply cm.symm.injective
    apply hψ
    show βK (cm (cm.symm x)) = βK (cm (cm.symm x'))
    rw [cm.apply_symm_apply, cm.apply_symm_apply, h]
  have hβinj : Function.Injective β := by
    have hfl := Module.Flat.rTensor_preserves_injective_linearMap (M := B) (X'.val.toLinearMap)
      Subtype.val_injective
    have key : ∀ t, Algebra.TensorProduct.map X'.val (AlgHom.id A B) t =
        LinearMap.rTensor B X'.val.toLinearMap t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro s t hst
    apply hfl
    rw [← key, ← key]
    exact hβKinj hst
  set Cs := Algebra.adjoin B (φ '' (X' : Set K)) with hCs
  have hR : ∀ t, β t ∈ Cs := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a b =>
      rw [hβt]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨a, a.2, rfl⟩) (Subalgebra.algebraMap_mem _ b)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hsurj : ∀ x ∈ Cs, ∃ t, β t = x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨x', hx', rfl⟩ := hx
      refine ⟨(⟨x', hx'⟩ : X') ⊗ₜ (1 : B), ?_⟩
      rw [hβt, map_one, mul_one]
    | algebraMap b =>
      refine ⟨(1 : X') ⊗ₜ b, ?_⟩
      rw [hβt]
      show φ 1 * _ = _
      rw [map_one, one_mul]
    | add x y _ _ hx hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨c', rfl⟩ := hy
      exact ⟨c + c', map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨c', rfl⟩ := hy
      exact ⟨c * c', map_mul _ _ _⟩
  let e0 : X' ⊗[A] B →+* Cs := β.toRingHom.codRestrict Cs hR
  have he0 : Function.Bijective e0 := by
    refine ⟨fun s t h => hβinj (congrArg Subtype.val h), fun r => ?_⟩
    obtain ⟨t, ht⟩ := hsurj r r.2
    exact ⟨t, Subtype.ext ht⟩
  let e := RingEquiv.ofBijective e0 he0
  have he : ∀ t, ((e t : Cs) : KB) = β t := fun _ => rfl
  set J' := Ideal.span {f : X' | (f : K) ∈ JG} with hJ'
  set JT := J'.map (algebraMap X' (X' ⊗[A] B)) with hJT
  have hT : _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal JT = (JT : Set (X' ⊗[A] B)) := by
    ext x
    constructor
    · intro hx
      have h1 : x ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet JT := (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.mem_integralClosureIdeal_iff JT x).1 hx
      have h2 := _root_.Desingularization.FunctorialResolution.integral_closure_ideal_smooth_base_change X' (X' ⊗[A] B) J'
      have h3 : x ∈ (Ideal.span (algebraMap X' (X' ⊗[A] B) '' _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet J') : Set (X' ⊗[A] B)) := by
        rw [h2]; exact h1
      have h4 : Ideal.span (algebraMap X' (X' ⊗[A] B) '' _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet J') ≤ JT := by
        rw [Ideal.span_le]
        rintro _ ⟨y, hy, rfl⟩
        apply Ideal.mem_map_of_mem
        have : y ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal J' := (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.mem_integralClosureIdeal_iff _ y).2 hy
        rw [← SetLike.mem_coe, ← hJ]
        exact this
      exact h4 h3
    · intro hx; exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_integralClosureIdeal_of_mem _ hx
  have hval : ∀ f : X', ((e (algebraMap X' (X' ⊗[A] B) f) : Cs) : KB) = φ f := by
    intro f
    rw [he]
    show β (f ⊗ₜ 1) = _
    rw [hβt, map_one, mul_one]
  have hJC : JT.map (e : X' ⊗[A] B →+* Cs) = Ideal.span {z : Cs | (z : KB) ∈ φ '' JG} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, hJT, Ideal.map_le_iff_le_comap, hJ', Ideal.span_le]
      intro f hf
      apply Ideal.subset_span
      show ((e (algebraMap X' (X' ⊗[A] B) f) : Cs) : KB) ∈ φ '' JG
      rw [hval]
      exact ⟨f, hf, rfl⟩
    · rw [Ideal.span_le]
      rintro z ⟨g, hg, hgz⟩
      have hz : z = e (algebraMap X' (X' ⊗[A] B) ⟨g, hJG hg⟩) := by
        apply Subtype.ext
        rw [hval]
        exact hgz.symm
      rw [hz]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span hg))
  have := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.span_integrallyClosed_map_ringEquiv e JT hT
  rw [hJC] at this
  exact this

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosureIdeal_span_map_eq_of_localization [Algebra.Smooth A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ)) (X' : Subalgebra A K)
    (hN : IsNoetherianRing X') (JG : Set K) (hJG : JG ⊆ X')
    (hJ : _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.span {f : X' | (f : K) ∈ JG}) = (Ideal.span {f : X' | (f : K) ∈ JG} : Set X'))
    (D : Subalgebra B KB) (hCD : Algebra.adjoin B (φ '' (X' : Set K)) ≤ D) {u w : KB}
    (hu : u ∈ Algebra.adjoin B (φ '' (X' : Set K))) (hw : w ∈ D) (huw : u * w = 1)
    (hloc : ∀ d ∈ D, ∃ N : ℕ, u ^ N * d ∈ Algebra.adjoin B (φ '' (X' : Set K))) :
    _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.span {z : D | (z : KB) ∈ φ '' JG}) = (Ideal.span {z : D | (z : KB) ∈ φ '' JG} : Set D) :=
  _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.span_integrallyClosed_of_localization _ D hCD hu hw huw hloc (φ '' JG)
    (by rintro _ ⟨g, hg, rfl⟩; exact Algebra.subset_adjoin ⟨g, hJG hg, rfl⟩)
    (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosureIdeal_span_map_eq_of_smooth φ hφ hinj X' hN JG hJG hJ)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosureIdeal_span_map_eq_of_adjoin_inv [Algebra.Smooth A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ)) (X' : Subalgebra A K)
    (hN : IsNoetherianRing X') (JG : Set K) (hJG : JG ⊆ X')
    (hJ : _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.span {f : X' | (f : K) ∈ JG}) = (Ideal.span {f : X' | (f : K) ∈ JG} : Set X'))
    (D : Subalgebra B KB) {u w : KB} (hu : u ∈ Algebra.adjoin B (φ '' (X' : Set K))) (huw : u * w = 1)
    (hD : D = Algebra.adjoin B ((Algebra.adjoin B (φ '' (X' : Set K)) : Set KB) ∪ {w})) :
    _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.span {z : D | (z : KB) ∈ φ '' JG}) = (Ideal.span {z : D | (z : KB) ∈ φ '' JG} : Set D) := by
  subst hD
  exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosureIdeal_span_map_eq_of_localization φ hφ hinj X' hN JG hJG hJ _ (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hu
    (Algebra.subset_adjoin (Or.inr rfl)) huw (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_pow_mul_mem_of_mem_adjoin_inv _ hu huw)

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.IntegralClosureIdeals
