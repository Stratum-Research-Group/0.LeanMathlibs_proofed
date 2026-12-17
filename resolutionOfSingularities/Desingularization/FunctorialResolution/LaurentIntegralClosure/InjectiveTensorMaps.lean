import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.RingHom.Flat
namespace Desingularization.FunctorialResolution.LaurentIntegralClosure.InjectiveTensorMaps
universe u

section

open TensorProduct

noncomputable section

variable {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K]
  {K' : Type u} [Field K'] (φ : K →+* K') {A'' : Type u} [CommRing A''] [Algebra A A'']
  (j : A'' →+* K')

section

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a)) : K ⊗[A] A'' →+ K' :=
  TensorProduct.liftAddHom ((AddMonoidHom.mul.comp φ.toAddMonoidHom).compl₂ j.toAddMonoidHom) (by
    intro a m n
    simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply, AddMonoidHom.mul_apply,
      Algebra.smul_def]
    show φ (algebraMap A K a * m) * j n = φ m * j (algebraMap A A'' a * n)
    rw [map_mul, map_mul, hj]
    ring)

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap_tmul (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a)) (x : K) (y : A'') :
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap φ j hj (x ⊗ₜ y) = φ x * j y := rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_eq_mk'_tmul (w : K ⊗[A] A'') :
    ∃ (s : nonZeroDivisors A) (y : A''), w = IsLocalization.mk' K (1 : A) s ⊗ₜ[A] y := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, by rw [tmul_zero]⟩
  | tmul x y =>
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    refine ⟨s, a • y, ?_⟩
    rw [← smul_tmul, IsLocalization.smul_mk', mul_one]
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨s, y, rfl⟩ := h₁
    obtain ⟨t, z, rfl⟩ := h₂
    refine ⟨s * t, (t : A) • y + (s : A) • z, ?_⟩
    rw [tmul_add, ← smul_tmul, ← smul_tmul, IsLocalization.smul_mk', IsLocalization.smul_mk']
    congr 2
    · rw [IsLocalization.mk'_eq_iff_eq]; simp only [mul_one, Submonoid.coe_mul, map_mul]; try ring
    · rw [IsLocalization.mk'_eq_iff_eq]; simp only [mul_one, Submonoid.coe_mul, map_mul]; try ring

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap_injective (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a))
    (hji : Function.Injective j) : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap φ j hj) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨s, y, rfl⟩ := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_eq_mk'_tmul (K := K) w
  rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap_tmul] at hw
  have hs : IsLocalization.mk' K (1 : A) s ≠ 0 := by
    intro h0
    have := IsLocalization.mk'_spec K (1 : A) s
    rw [h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hy : j y = 0 := (mul_eq_zero.mp hw).resolve_left ((map_ne_zero φ).mpr hs)
  rw [hji (hy.trans (map_zero j).symm), tmul_zero]

variable (r : ℕ)

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r ⊗[A] A'' →+ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r :=
  TensorProduct.liftAddHom ((AddMonoidHom.mul.comp (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ).toAddMonoidHom).compl₂
    (AddMonoidAlgebra.singleZeroRingHom.comp j).toAddMonoidHom) (by
    intro a f n
    simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply, AddMonoidHom.mul_apply, Algebra.smul_def]
    show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) a * f) *
        AddMonoidAlgebra.singleZeroRingHom (j n) =
      AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ f * AddMonoidAlgebra.singleZeroRingHom (j (algebraMap A A'' a * n))
    have h1 : AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) a) =
        AddMonoidAlgebra.singleZeroRingHom (j (algebraMap A A'' a)) := by
      rw [← hj]; exact AddMonoidAlgebra.mapRingHom_single _ _ _
    rw [map_mul, map_mul, map_mul, h1]; ring)

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap_tmul (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a)) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (y : A'') :
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap φ j r hj (f ⊗ₜ y) = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ f * AddMonoidAlgebra.single 0 (j y) := rfl

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeffEquiv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r ⊗[A] A'' ≃ₗ[A] (Fin r → ℤ) →₀ (K ⊗[A] A'') :=
  (TensorProduct.congr (AddMonoidAlgebra.coeffLinearEquiv A) (LinearEquiv.refl A A'')).trans
    (TensorProduct.finsuppLeft A A K A'' (Fin r → ℤ))

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_tensorMap (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a)) (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r ⊗[A] A'')
    (n : Fin r → ℤ) : (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap φ j r hj z).coeff n = _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap φ j hj (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeffEquiv (A'' := A'') r z n) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finsupp.zero_apply]; rfl
  | tmul f y =>
    simp only [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap_tmul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeffEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      TensorProduct.finsuppLeft_apply_tmul_apply, AddMonoidAlgebra.coeffLinearEquiv_apply, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap_tmul,
      AddMonoidAlgebra.coeff_mul_single_zero, AddMonoidAlgebra.coeff_mapRingHom]
  | add z w hz hw =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hz, hw, map_add, Finsupp.add_apply, map_add]

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap_injective (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a))
    (hji : Function.Injective j) : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap φ j r hj) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h : _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeffEquiv (A'' := A'') r z = 0 := by
    ext n
    refine _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.scalarTensorMap_injective φ j hj hji ?_
    rw [Finsupp.zero_apply, map_zero, ← _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeff_tensorMap, hz]
    rfl
  exact (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coeffEquiv r).injective (h.trans (map_zero _).symm)

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_injective_tensor_map (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a)) (hji : Function.Injective j)
    [Module.Flat A A''] (R' : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    ∃ Ψ : R' ⊗[A] A'' →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r, Function.Injective Ψ ∧
      ∀ x y, Ψ (x ⊗ₜ y) = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single 0 (j y) := by
  let _ : Algebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) :=
    ((AddMonoidAlgebra.singleZeroRingHom.comp j).comp (algebraMap A A'')).toAlgebra
  let ψ₀ : R' →ₐ[A] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r :=
    { toRingHom := (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ).comp R'.val.toRingHom
      commutes' := fun a => by
        show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (AddMonoidAlgebra.single 0 (algebraMap A K a)) =
          AddMonoidAlgebra.single 0 (j (algebraMap A A'' a))
        rw [AddMonoidAlgebra.mapRingHom_single, hj] }
  let j₀ : A'' →ₐ[A] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r :=
    { toRingHom := AddMonoidAlgebra.singleZeroRingHom.comp j
      commutes' := fun _ => rfl }
  let Ψ := Algebra.TensorProduct.lift ψ₀ j₀ (fun _ _ => Commute.all _ _)
  have hΨ : ∀ z, Ψ z = _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap φ j r hj (R'.val.toLinearMap.rTensor A'' z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rw [Algebra.TensorProduct.lift_tmul, LinearMap.rTensor_tmul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap_tmul]; rfl
    | add z w hz hw => rw [map_add, map_add, map_add, hz, hw]
  refine ⟨Ψ.toRingHom, fun z w h => ?_, fun x y => ?_⟩
  · have h' : _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap φ j r hj (R'.val.toLinearMap.rTensor A'' z) = _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap φ j r hj (R'.val.toLinearMap.rTensor A'' w) :=
      (hΨ z).symm.trans (h.trans (hΨ w))
    exact Module.Flat.rTensor_preserves_injective_linearMap R'.val.toLinearMap Subtype.val_injective
      (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.tensorMap_injective φ j r hj hji h')
  · exact (hΨ _).trans rfl

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.flat_of_tensor_description (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a)) (hji : Function.Injective j)
    [Module.Flat A A''] (r : ℕ) (R' : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {R₀ S₀ : Type u} [CommRing R₀] [CommRing S₀]
    (ι₀ : R₀ →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hι : Function.Injective ι₀) (hιr : ∀ x, x ∈ R' ↔ ∃ y, ι₀ y = x)
    (σ : S₀ →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) (hσ : Function.Injective σ)
    (hσ1 : ∀ s, σ s ∈ Subring.closure ((AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ) '' (R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
      Set.range (fun y => AddMonoidAlgebra.single 0 (j y))))
    (hσ2 : ∀ x ∈ R', ∃ s, σ s = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ x)
    (hσ3 : ∀ y, ∃ s, σ s = AddMonoidAlgebra.single 0 (j y))
    (ψ : R₀ →+* S₀) (hψ : ∀ x, σ (ψ x) = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (ι₀ x)) : ψ.Flat := by
  refine (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_injective_tensor_map φ j r hj hji R').elim fun Ψ hΨ => ?_
  have hone : ∀ x : R', Ψ (x ⊗ₜ 1) = AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ x := fun x => by
    rw [hΨ.2, map_one, ← AddMonoidAlgebra.one_def, mul_one]
  have hone' : ∀ y, Ψ (1 ⊗ₜ y) = AddMonoidAlgebra.single 0 (j y) := fun y => by
    rw [hΨ.2, OneMemClass.coe_one, map_one, one_mul]
  have hback : ∀ s, σ s ∈ Ψ.range := fun s => (Subring.closure_le.mpr (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨⟨x, hx⟩ ⊗ₜ 1, hone ⟨x, hx⟩⟩
      · exact ⟨1 ⊗ₜ y, hone' y⟩)) (hσ1 s)
  have hfwd : ∀ z, ∃ s, σ s = Ψ z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | tmul x y =>
      obtain ⟨s1, h1⟩ := hσ2 x x.2
      obtain ⟨s2, h2⟩ := hσ3 y
      exact ⟨s1 * s2, by rw [map_mul, h1, h2, hΨ.2]⟩
    | add z w hz hw =>
      obtain ⟨s1, h1⟩ := hz
      obtain ⟨s2, h2⟩ := hw
      exact ⟨s1 + s2, by rw [map_add, h1, h2, map_add]⟩
  let σ' : S₀ →+* Ψ.range := σ.codRestrict Ψ.range hback
  have hσ' : Function.Bijective σ' := ⟨fun a b h => hσ (congrArg Subtype.val h), fun ⟨z, hz⟩ => by
    obtain ⟨w, rfl⟩ := hz
    obtain ⟨s, hs⟩ := hfwd w
    exact ⟨s, Subtype.ext hs⟩⟩
  let e₁ : R₀ →+* R' := ι₀.codRestrict R' (fun y => (hιr _).2 ⟨y, rfl⟩)
  have he₁ : Function.Bijective e₁ := ⟨fun a b h => hι (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
    obtain ⟨y, rfl⟩ := (hιr x).1 hx
    exact ⟨y, rfl⟩⟩
  have h1 : (algebraMap R' (R' ⊗[A] A'')).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  let ρ : R' →+* Ψ.range := Ψ.rangeRestrict.comp (algebraMap R' (R' ⊗[A] A''))
  have hρ : ρ.Flat :=
    h1.comp (RingHom.Flat.of_bijective ⟨fun a b h => hΨ.1 (congrArg Subtype.val h), Ψ.rangeRestrict_surjective⟩)
  have heq : σ'.comp ψ = ρ.comp e₁ := by
    refine RingHom.ext fun x => Subtype.ext ?_
    change σ (ψ x) = Ψ ((⟨ι₀ x, (hιr _).2 ⟨x, rfl⟩⟩ : R') ⊗ₜ 1)
    rw [hψ, hone]
  exact (RingHom.Flat.comp_iff_of_bijective_left hσ').mp (heq ▸ (RingHom.Flat.of_bijective he₁).comp hρ)

end

end

end Desingularization.FunctorialResolution.LaurentIntegralClosure.InjectiveTensorMaps
