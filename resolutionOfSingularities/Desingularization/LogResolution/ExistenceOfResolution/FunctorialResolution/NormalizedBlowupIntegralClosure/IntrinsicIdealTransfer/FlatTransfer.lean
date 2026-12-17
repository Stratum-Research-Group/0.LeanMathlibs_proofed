import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IntegralDependenceOverIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IntrinsicSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.BaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.FlatTransfer
universe u

open Polynomial TensorProduct
open scoped nonZeroDivisors

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  ∀ (I₀ K : Ideal A) (s d : ℕ),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections (I₀.map f) (K.map f) s d = ((Ideal.span (f '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections I₀ K s d) : Ideal B) : Set B)

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.algebraMap_mem_nonZeroDivisors_of_flat [Module.Flat A B] {a : A} (ha : a ∈ A⁰) : algebraMap A B a ∈ B⁰ := by
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) ha
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply h
  show a • x = a • (0 : B)
  rw [smul_zero, Algebra.smul_def, mul_comm, hx]

variable (A B) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap [Module.Flat A B] : FractionRing A →ₐ[A] FractionRing B :=
  IsLocalization.liftAlgHom (M := A⁰) (f := Algebra.ofId A (FractionRing B)) fun y => by
    show IsUnit (algebraMap A (FractionRing B) y)
    rw [IsScalarTower.algebraMap_apply A B (FractionRing B)]
    exact IsLocalization.map_units (FractionRing B) (⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.algebraMap_mem_nonZeroDivisors_of_flat y.2⟩ : B⁰)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap_algebraMap [Module.Flat A B] (a : A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B (algebraMap A (FractionRing A) a) = algebraMap B (FractionRing B) (algebraMap A B a) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B (FractionRing B)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap_comp_algebraMap [Module.Flat A B] :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B : FractionRing A →ₐ[A] FractionRing B) : FractionRing A →+* FractionRing B).comp
      (algebraMap A (FractionRing A)) = (algebraMap B (FractionRing B)).comp (algebraMap A B) := by
  ext a
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap_algebraMap a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule_map_of_flat [Module.Flat A B]
    (hED : ∀ y : FractionRing B, IsIntegral B y → ∃ δ ∈ A⁰, ∃ e : B,
      algebraMap B (FractionRing B) (algebraMap A B δ) * y = algebraMap B (FractionRing B) e)
    (hIcl : ∀ J : Ideal A,
      (Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure J) : Set B) = {x | x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (J.map (algebraMap A B))})
    (J : Ideal A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule (FractionRing B) (J.map (algebraMap A B)) = Submodule.span B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule (FractionRing A) J) := by
  set φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B
  have hB : Function.Injective (algebraMap B (FractionRing B)) := IsLocalization.injective _ le_rfl
  apply le_antisymm
  · intro y hy
    have hyJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_integralClosureSubmodule_iff.1 hy
    obtain ⟨δ, hδ, e, he⟩ := hED y (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.isIntegral_of_isIntegralOverIdealInAlgebra hyJ)
    have he1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (K := B) (Ideal.span {algebraMap A B δ} * J.map (algebraMap A B)) e :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_mul_of_eq hB hyJ he
    have he2 : e ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((Ideal.span {δ} * J).map (algebraMap A B)) := by
      rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_self_iff _ _).1 he1
    have he3 : e ∈ Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (Ideal.span {δ} * J)) := by
      rw [← SetLike.mem_coe, hIcl]
      exact he2
    have hδK : IsUnit (algebraMap A (FractionRing A) δ) := IsLocalization.map_units _ ⟨δ, hδ⟩
    have hφδ : φ (algebraMap A (FractionRing A) δ) = algebraMap B (FractionRing B) (algebraMap A B δ) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap_algebraMap δ
    have hu : IsUnit (algebraMap B (FractionRing B) (algebraMap A B δ)) := by
      rw [← hφδ]
      exact hδK.map φ
    have hP : ∀ e' ∈ Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (Ideal.span {δ} * J)),
        ↑hu.unit⁻¹ * algebraMap B (FractionRing B) e' ∈ Submodule.span B (φ '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule (FractionRing A) J) := by
      intro e' he'
      induction he' using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨z, hz, rfl⟩ := hz
        have hzI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (K := A) (Ideal.span {δ} * J) z := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_self_iff _ _).2 hz
        have hx : algebraMap A (FractionRing A) δ * (↑hδK.unit⁻¹ * algebraMap A (FractionRing A) z) =
            algebraMap A (FractionRing A) z := by
          rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
        have hxM : (↑hδK.unit⁻¹ * algebraMap A (FractionRing A) z) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule (FractionRing A) J :=
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_integralClosureSubmodule_iff.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_of_mul_eq hzI hδK hx)
        refine Submodule.subset_span ⟨_, hxM, ?_⟩
        rw [Units.eq_inv_mul_iff_mul_eq, IsUnit.unit_spec, ← hφδ, ← map_mul, hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap_algebraMap]
      | zero => rw [map_zero, mul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add, mul_add]; exact Submodule.add_mem _ hx hy
      | smul b x _ hx =>
        rw [smul_eq_mul, map_mul, mul_left_comm, ← Algebra.smul_def]
        exact Submodule.smul_mem _ b hx
    have hy' : y = ↑hu.unit⁻¹ * algebraMap B (FractionRing B) e := by
      rw [Units.eq_inv_mul_iff_mul_eq, IsUnit.unit_spec, he]
    rw [hy']
    exact hP e he3
  · rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_integralClosureSubmodule_iff.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_map (φ : FractionRing A →+* FractionRing B) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap_comp_algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_integralClosureSubmodule_iff.1 hm))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.map_smul_span_fractionRingMap [Module.Flat A B] (I : Ideal A) (N : Submodule A (FractionRing A)) :
    (I.map (algebraMap A B)) • Submodule.span B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B '' N) = Submodule.span B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B '' ((I • N : Submodule A (FractionRing A)) : Set (FractionRing A))) := by
  set φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B
  apply le_antisymm
  · refine Submodule.smul_le.2 fun r hr z hz => ?_
    induction hr using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, ha, rfl⟩ := hw
      induction hz using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨n, hn, rfl⟩ := hv
        rw [algebraMap_smul, ← map_smul φ]
        exact Submodule.subset_span ⟨a • n, Submodule.smul_mem_smul ha hn, rfl⟩
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx
    | zero => rw [zero_smul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_smul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ c hx
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.smul_induction_on hx (fun a ha n hn => ?_) (fun x y hx hy => ?_)
    · rw [map_smul, ← algebraMap_smul B a (φ n)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) (Submodule.subset_span ⟨n, hn, rfl⟩)
    · rw [map_add]
      exact Submodule.add_mem _ hx hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_span_of_flat [Module.Flat A B] (N : Submodule A (FractionRing A)) (b : B)
    (hb : algebraMap B (FractionRing B) b ∈ Submodule.span B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B '' N)) :
    b ∈ Ideal.span (algebraMap A B '' {a | algebraMap A (FractionRing A) a ∈ N}) := by
  set φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B
  let ψ : B ⊗[A] FractionRing A →ₐ[B] FractionRing B :=
    Algebra.TensorProduct.lift (Algebra.ofId B (FractionRing B)) φ (fun _ _ => Commute.all _ _)
  have hψ : Function.Injective ψ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.tensor_localization_injective (IsLocalization.injective _ le_rfl) ψ
  have hψt : ∀ (c : B) (q : FractionRing A), ψ (c ⊗ₜ q) = algebraMap B (FractionRing B) c * φ q := by
    intro c q
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  let ι : B ⊗[A] N →ₗ[B] B ⊗[A] FractionRing A := AlgebraTensorModule.map LinearMap.id N.subtype
  have hιt : ∀ (c : B) (n : N), ι (c ⊗ₜ n) = c ⊗ₜ (n : FractionRing A) := fun c n => rfl
  let Θ : B ⊗[A] N →ₗ[B] FractionRing B := ψ.toLinearMap.comp ι
  have hle : Submodule.span B (φ '' N) ≤ LinearMap.range Θ := by
    rw [Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨1 ⊗ₜ ⟨n, hn⟩, ?_⟩
    show ψ (ι (1 ⊗ₜ ⟨n, hn⟩)) = φ n
    rw [hιt, hψt, map_one, one_mul]
  obtain ⟨t, ht⟩ := hle hb
  have h1 : ι t = b ⊗ₜ (1 : FractionRing A) := by
    apply hψ
    rw [hψt, map_one, mul_one]
    exact ht
  let P : Submodule A A := N.comap (Algebra.linearMap A (FractionRing A))
  let g : A →ₗ[A] FractionRing A ⧸ N := N.mkQ ∘ₗ Algebra.linearMap A (FractionRing A)
  have hex : Function.Exact P.subtype g := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    ext a
    simp [g, P, Submodule.Quotient.mk_eq_zero]
  have hex' := Module.Flat.lTensor_exact B hex
  have hz : ∀ t : B ⊗[A] N, LinearMap.lTensor B N.mkQ (ι t) = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c n =>
      rw [hιt, LinearMap.lTensor_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 n.2,
        tmul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have h2 : LinearMap.lTensor B g (b ⊗ₜ (1 : A)) = 0 := by
    rw [LinearMap.lTensor_tmul]
    show b ⊗ₜ N.mkQ (algebraMap A (FractionRing A) 1) = 0
    rw [map_one, ← LinearMap.lTensor_tmul, ← h1, hz]
  obtain ⟨t', ht'⟩ := (hex' _).1 h2
  have hrid : ∀ t' : B ⊗[A] P, TensorProduct.rid A B (LinearMap.lTensor B P.subtype t') ∈
      Ideal.span (algebraMap A B '' {a | algebraMap A (FractionRing A) a ∈ N}) := by
    intro t'
    induction t' using TensorProduct.induction_on with
    | zero => simp
    | tmul c p =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
      exact Ideal.mul_mem_left _ c (Ideal.subset_span ⟨p, p.2, rfl⟩)
    | add x y hx hy => rw [map_add, map_add]; exact Ideal.add_mem _ hx hy
  have := hrid t'
  rwa [ht', TensorProduct.rid_tmul, one_smul] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_flat [Module.Flat A B]
    (hED : ∀ y : FractionRing B, IsIntegral B y → ∃ δ ∈ A⁰, ∃ e : B,
      algebraMap B (FractionRing B) (algebraMap A B δ) * y = algebraMap B (FractionRing B) e)
    (hIcl : ∀ J : Ideal A,
      (Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure J) : Set B) = {x | x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (J.map (algebraMap A B))}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (algebraMap A B) := by
  intro I₀ K s d
  set N := (I₀ ^ s) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule (FractionRing A) (K ^ d)
  have hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections I₀ K s d = {a | algebraMap A (FractionRing A) a ∈ N} := by
    ext a
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_intrinsicSections_iff I₀ K s d a
  have hB : ∀ x : B, x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.intrinsicSections (I₀.map (algebraMap A B)) (K.map (algebraMap A B)) s d ↔
      algebraMap B (FractionRing B) x ∈ Submodule.span B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B '' N) := by
    intro x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_intrinsicSections_iff, ← Ideal.map_pow, ← Ideal.map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.integralClosureSubmodule_map_of_flat hED hIcl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.map_smul_span_fractionRingMap]
  ext x
  rw [hB, hA, SetLike.mem_coe]
  constructor
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.mem_span_of_flat N x
  · intro hx
    have hle : Ideal.span (algebraMap A B '' {a | algebraMap A (FractionRing A) a ∈ N}) ≤
        Submodule.comap (Algebra.linearMap B (FractionRing B)) (Submodule.span B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B '' N)) := by
      rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Algebra.linearMap_apply]
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap_algebraMap]
      exact Submodule.subset_span ⟨_, ha, rfl⟩
    exact hle hx

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.FlatTransfer
