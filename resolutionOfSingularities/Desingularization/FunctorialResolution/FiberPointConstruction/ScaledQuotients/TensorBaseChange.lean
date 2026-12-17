import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.DegreeCoefficients
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.NormalizationBaseChange.NormalizationUnderSmoothBaseChange
import Desingularization.FunctorialResolution.SmoothPairIndependence.AdjoiningInverses
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.TensorBaseChange
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

open Polynomial TensorProduct
open scoped nonZeroDivisors

noncomputable section

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B]

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom (φ : K →+* KB) (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (A₀ : Subalgebra A K) : A₀ ⊗[A] B →+* KB :=
  (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ).comp ((Algebra.TensorProduct.comm A K B).toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.map A₀.val (AlgHom.id A B)).toRingHom)

lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom_tmul (φ : K →+* KB) (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (A₀ : Subalgebra A K) (a : A₀) (b : B) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom φ hφ A₀ (a ⊗ₜ b) = φ a * algebraMap B KB b := by
  show _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ (Algebra.TensorProduct.comm A K B ((a : K) ⊗ₜ b)) = _
  rw [Algebra.TensorProduct.comm_tmul, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField_tmul, mul_comm]

private theorem tensorBaseChangeHom_injective [Module.Flat A B] (φ : K →+* KB) (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ)) (A₀ : Subalgebra A K) : Function.Injective (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom φ hφ A₀) := by
  have hfl := Module.Flat.rTensor_preserves_injective_linearMap (M := B) (A₀.val.toLinearMap)
    Subtype.val_injective
  have key : ∀ t, Algebra.TensorProduct.map A₀.val (AlgHom.id A B) t =
      LinearMap.rTensor B A₀.val.toLinearMap t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro s t hst
  apply hfl
  rw [← key, ← key]
  exact (Algebra.TensorProduct.comm A K B).injective (hinj hst)

private theorem exists_injective_tensor_integralClosure_hom [Algebra.Smooth A B] (φ : K →+* KB) (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ)) (A₀ : Subalgebra A K) [IsLocalization (nonZeroDivisors A₀) K] :
    ∃ Θ : (A₀ ⊗[A] B) ⊗[A₀] integralClosure A₀ (FractionRing A₀) →+* KB, Function.Injective Θ ∧
      ∀ (b₀ : A₀ ⊗[A] B) (q : integralClosure A₀ (FractionRing A₀)), Θ (b₀ ⊗ₜ q) =
        _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom φ hφ A₀ b₀ * φ (IsLocalization.algEquiv (nonZeroDivisors A₀) (FractionRing A₀) K (q : FractionRing A₀)) := by
  let eK : FractionRing A₀ ≃ₐ[A₀] K := IsLocalization.algEquiv (nonZeroDivisors A₀) (FractionRing A₀) K
  let _ : Algebra A₀ KB := (φ.comp (algebraMap A₀ K)).toAlgebra
  let β₀ : A₀ ⊗[A] B →ₐ[A₀] KB :=
    { _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom φ hφ A₀ with
      commutes' := fun a => by
        show _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom φ hφ A₀ (algebraMap A₀ (A₀ ⊗[A] B) a) = φ (a : K)
        rw [Algebra.TensorProduct.algebraMap_apply, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom_tmul]
        simp }
  let γF : FractionRing A₀ →ₐ[A₀] KB :=
    { φ.comp (eK : FractionRing A₀ →+* K) with
      commutes' := fun a => by
        show φ (eK (algebraMap A₀ (FractionRing A₀) a)) = φ (a : K)
        rw [eK.commutes]
        rfl }
  let ΘF : (A₀ ⊗[A] B) ⊗[A₀] FractionRing A₀ →ₐ[A₀] KB :=
    Algebra.TensorProduct.lift β₀ γF (fun _ _ => Commute.all _ _)
  let Θ : (A₀ ⊗[A] B) ⊗[A₀] integralClosure A₀ (FractionRing A₀) →ₐ[A₀] KB :=
    ΘF.comp (Algebra.TensorProduct.map (AlgHom.id A₀ (A₀ ⊗[A] B)) (integralClosure A₀ (FractionRing A₀)).val)
  refine ⟨Θ.toRingHom, ?_, fun _ _ => rfl⟩
  have hΘFinj : Function.Injective ΘF := by
    refine _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.injective_tensor_localization (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom φ hφ A₀) (tensorBaseChangeHom_injective φ hφ hinj A₀) ΘF.toRingHom (fun b => ?_)
    show _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom φ hφ A₀ b * φ (eK 1) = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom φ hφ A₀ b
    rw [map_one, map_one, mul_one]
  have hfl := Module.Flat.lTensor_preserves_injective_linearMap (M := A₀ ⊗[A] B)
    ((integralClosure A₀ (FractionRing A₀)).val.toLinearMap) Subtype.val_injective
  have key : ∀ t, Algebra.TensorProduct.map (AlgHom.id A₀ (A₀ ⊗[A] B))
      (integralClosure A₀ (FractionRing A₀)).val t =
      LinearMap.lTensor (A₀ ⊗[A] B) ((integralClosure A₀ (FractionRing A₀)).val.toLinearMap) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b a => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro s t hst
  apply hfl
  rw [← key, ← key]
  exact hΘFinj hst

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mem_adjoin_map_integralClosure_of_isIntegral [Algebra.Smooth A B] [IsReduced K] [IsArtinianRing KB] (φ : K →+* KB) (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ)) (A₀ : Subalgebra A K)
    (hN : IsNoetherianRing A₀) (hL : IsLocalization (nonZeroDivisors A₀) K)
    (hrat : ∀ y : KB, ∃ a ∈ Algebra.adjoin B (φ '' ((integralClosure A₀ K).restrictScalars A : Set K)), ∃ s ∈ Algebra.adjoin B (φ '' ((integralClosure A₀ K).restrictScalars A : Set K)), IsUnit s ∧ y * s = a)
    (y : KB) (hy : IsIntegral (Algebra.adjoin B (φ '' ((integralClosure A₀ K).restrictScalars A : Set K))) y) : y ∈ Algebra.adjoin B (φ '' ((integralClosure A₀ K).restrictScalars A : Set K)) := by
  classical
  have := hL
  have : IsReduced A₀ := isReduced_of_injective (algebraMap A₀ K) Subtype.val_injective
  have := hN
  have : Algebra.Smooth A₀ (A₀ ⊗[A] B) := ⟨inferInstance, inferInstance⟩
  have hC : IsIntegrallyClosed ((A₀ ⊗[A] B) ⊗[A₀] integralClosure A₀ (FractionRing A₀)) :=
    _root_.Desingularization.FunctorialResolution.NormalizationBaseChange.normalization_smooth_base_change A₀ (A₀ ⊗[A] B)
  refine (exists_injective_tensor_integralClosure_hom φ hφ hinj A₀).elim fun Θ hΘ => ?_
  have hΘinj := hΘ.1
  have hΘt := hΘ.2
  let eK : FractionRing A₀ ≃ₐ[A₀] K := IsLocalization.algEquiv (nonZeroDivisors A₀) (FractionRing A₀) K
  set X' : Subalgebra A K := (integralClosure A₀ K).restrictScalars A with hX'
  have hA₀X' : ∀ a : A₀, (a : K) ∈ X' := fun a => isIntegral_algebraMap (R := A₀) (A := K) (x := a)
  have hβR : ∀ b₀, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom φ hφ A₀ b₀ ∈ Algebra.adjoin B (φ '' (X' : Set K)) := by
    intro b₀
    induction b₀ using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a b =>
      rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom_tmul]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨a, hA₀X' a, rfl⟩) (Subalgebra.algebraMap_mem _ b)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hR : ∀ x, x ∈ Algebra.adjoin B (φ '' (X' : Set K)) ↔ ∃ c, Θ c = x := by
    intro x
    constructor
    · intro hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨x', hx', rfl⟩ := hx
        have hint : IsIntegral A₀ (eK.symm x') := (show IsIntegral A₀ x' from hx').map eK.symm.toAlgHom
        refine ⟨(1 : A₀ ⊗[A] B) ⊗ₜ ⟨eK.symm x', hint⟩, ?_⟩
        rw [hΘt, map_one, one_mul]
        show φ (eK (eK.symm x')) = φ x'
        rw [eK.apply_symm_apply]
      | algebraMap b =>
        refine ⟨((1 : A₀) ⊗ₜ b) ⊗ₜ 1, ?_⟩
        rw [hΘt, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorBaseChangeHom_tmul]
        show φ 1 * algebraMap B KB b * φ (eK 1) = _
        simp only [map_one, one_mul, mul_one]
      | add x y _ _ hx hy =>
        obtain ⟨c, rfl⟩ := hx
        obtain ⟨c', rfl⟩ := hy
        exact ⟨c + c', map_add _ _ _⟩
      | mul x y _ _ hx hy =>
        obtain ⟨c, rfl⟩ := hx
        obtain ⟨c', rfl⟩ := hy
        exact ⟨c * c', map_mul _ _ _⟩
    · rintro ⟨c, rfl⟩
      induction c using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul b₀ q =>
        rw [hΘt]
        refine Subalgebra.mul_mem _ (hβR b₀) (Algebra.subset_adjoin ⟨eK q, ?_, rfl⟩)
        exact (show IsIntegral A₀ (q : FractionRing A₀) from q.2).map eK.toAlgHom
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
  exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mem_of_isIntegral_of_closed_embedding Θ hΘinj _ hR hrat y hy

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.integralClosure_blowupChart_map_of_smooth [Algebra.Smooth A B] [IsReduced K] [IsArtinianRing KB] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ)) (X G : Set K) (g : K)
    (hN : IsNoetherianRing (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)))
    (hL : IsLocalization (nonZeroDivisors (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))) K)
    (hrat : ∀ y : KB, ∃ a ∈ Algebra.adjoin B (φ '' (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) X G g : Set K)), ∃ s ∈ Algebra.adjoin B (φ '' (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) X G g : Set K)), IsUnit s ∧ y * s = a) :
    Algebra.adjoin B (φ '' (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) X G g : Set K)) =
      (integralClosure (Algebra.adjoin B (φ '' (X ∪ (fun n => n * Ring.inverse g) '' G))) KB).restrictScalars B ∧
    ∀ y : KB, IsIntegral (Algebra.adjoin B (φ '' (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) X G g : Set K))) y →
      y ∈ Algebra.adjoin B (φ '' (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) X G g : Set K)) := by
  have hcl := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mem_adjoin_map_integralClosure_of_isIntegral (B := B) φ hφ hinj (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) hN hL hrat
  refine ⟨le_antisymm ?_ ?_, hcl⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨x', hx', rfl⟩
    refine _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.isIntegral_map_of_subalgebra φ _ _ (fun a ha => ?_) hx'
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      have : φ (algebraMap A K r) = algebraMap B KB (algebraMap A B r) := congrArg (fun f => f r) hφ
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  · intro y hy
    apply hcl
    refine _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.isIntegral_of_subset _ _ (fun x hx => ?_) (show IsIntegral _ y from hy)
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨s, hs, rfl⟩
    exact Algebra.subset_adjoin ⟨s, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.adjoin_le_normalizedBlowup X G g (Algebra.subset_adjoin hs), rfl⟩

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.TensorBaseChange
