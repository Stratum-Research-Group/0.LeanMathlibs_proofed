import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Smooth.Locus
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.TangentVectors
open TensorProduct IsLocalRing KaehlerDifferential Algebra

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.dualNumberHom {X K : Type*} [CommRing X] [CommRing K] (ρ : X →+* K) (δ : X →+ K)
    (hδ : ∀ a b, δ (a * b) = ρ a * δ b + ρ b * δ a) : X →+* TrivSqZeroExt K K where
  toFun x := TrivSqZeroExt.inl (ρ x) + TrivSqZeroExt.inr (δ x)
  map_one' := by
    have h1 := hδ 1 1
    simp only [mul_one, map_one, one_mul] at h1
    have h0 : δ 1 = 0 := by linear_combination -h1
    ext <;> simp [h0]
  map_mul' a b := by
    ext
    · simp
    · simp [hδ, MulOpposite.smul_eq_mul_unop]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.dualNumberHom_fst {X K : Type*} [CommRing X] [CommRing K] (ρ : X →+* K) (δ : X →+ K)
    (hδ : ∀ a b, δ (a * b) = ρ a * δ b + ρ b * δ a) (x : X) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.dualNumberHom ρ δ hδ x).fst = ρ x := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.dualNumberHom]

@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.dualNumberHom_snd {X K : Type*} [CommRing X] [CommRing K] (ρ : X →+* K) (δ : X →+ K)
    (hδ : ∀ a b, δ (a * b) = ρ a * δ b + ρ b * δ a) (x : X) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.dualNumberHom ρ δ hδ x).snd = δ x := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.dualNumberHom]

section

variable {k : Type*} {A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [IsLocalRing B]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.TangentVectorsExtend (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing B] : Prop :=
  ∀ f : A →+* TrivSqZeroExt (ResidueField B) (ResidueField B),
    (∀ a, (f a).fst = algebraMap B (ResidueField B) (algebraMap A B a)) →
    ∃ g : B →+* TrivSqZeroExt (ResidueField B) (ResidueField B),
      (∀ b, (g b).fst = algebraMap B (ResidueField B) b) ∧ ∀ a, g (algebraMap A B a) = f a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.injective_of_tangentVectorsExtend (htv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.TangentVectorsExtend A B) :
    Function.Injective ((mapBaseChange k A B).lTensor (ResidueField B)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  refine (Module.forall_dual_apply_eq_zero_iff (ResidueField B) z).1 (fun φ => ?_)
  let ρ : A →+* (ResidueField B) := (algebraMap B (ResidueField B)).comp (algebraMap A B)
  have hφB : ∀ (b : B) (v : (ResidueField B) ⊗[B] (B ⊗[A] Ω[A⁄k])),
      φ (b • v) = algebraMap B (ResidueField B) b * φ v := by
    intro b v
    rw [← algebraMap_smul (ResidueField B) b v, map_smul, smul_eq_mul]
  have h1 : ∀ (a : A) (ω : Ω[A⁄k]), (1 : (ResidueField B)) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] (a • ω)) =
      (algebraMap A B a) • ((1 : (ResidueField B)) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] ω)) := by
    intro a ω
    rw [TensorProduct.tmul_smul, ← algebraMap_smul B a ((1 : B) ⊗ₜ[A] ω), TensorProduct.tmul_smul]
  let δ : A →+ (ResidueField B) :=
    { toFun := fun a => φ ((1 : (ResidueField B)) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] D k A a))
      map_zero' := by simp
      map_add' := fun a b => by simp [tmul_add] }
  have hδ : ∀ a b, δ (a * b) = ρ a * δ b + ρ b * δ a := by
    intro a b
    simp only [δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Derivation.leibniz, tmul_add, map_add, h1, hφB, ρ,
      RingHom.comp_apply]
  obtain ⟨g, hg1, hg2⟩ := htv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.dualNumberHom ρ δ hδ) (fun a => by simp [ρ])
  have hgk : ∀ c : k, g (algebraMap k B c) = TrivSqZeroExt.inl (algebraMap k (ResidueField B) c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k A B, hg2]
    ext
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.dualNumberHom_fst, TrivSqZeroExt.fst_inl]
      simp only [ρ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    · simp [δ]
  let δ' : Derivation k B (ResidueField B) :=
    { toFun := fun b => (g b).snd
      map_add' := fun a b => by simp
      map_smul' := fun c b => by
        simp only [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hgk, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.snd_inl, smul_zero, add_zero, RingHom.id_apply, Algebra.algebraMap_self]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        simp only [map_mul, TrivSqZeroExt.snd_mul, hg1, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
        ring }
  have hδ' : ∀ a : A, δ' (algebraMap A B a) = δ a := by
    intro a
    change (g (algebraMap A B a)).snd = δ a
    rw [hg2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.dualNumberHom_snd]
  let μ : (ResidueField B) ⊗[B] Ω[B⁄k] →ₗ[(ResidueField B)] (ResidueField B) :=
    LinearMap.liftBaseChange (ResidueField B) δ'.liftKaehlerDifferential
  have hΩ : ∀ ω : Ω[A⁄k], φ ((1 : (ResidueField B)) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] ω)) =
      δ'.liftKaehlerDifferential (KaehlerDifferential.map k k A B ω) := by
    intro ω
    have hω : ω ∈ Submodule.span A (Set.range (D k A)) := by
      rw [span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D, hδ']
      rfl
    | zero => simp
    | add x y _ _ hx hy => simp only [tmul_add, map_add, hx, hy]
    | smul a x _ hx =>
      rw [h1, hφB, hx, map_smul, LinearMap.map_smul_of_tower, Algebra.smul_def,
        IsScalarTower.algebraMap_apply A B (ResidueField B)]
  have hall : ∀ v, φ v = μ ((mapBaseChange k A B).lTensor (ResidueField B) v) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul c y =>
      rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul]
      have hc : c ⊗ₜ[B] y = c • ((1 : ResidueField B) ⊗ₜ[B] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, map_smul, smul_eq_mul, smul_eq_mul]
      congr 1
      clear hc
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [tmul_add, map_add, hx, hy, map_add, map_add]
      | tmul b ω =>
        have hb : b ⊗ₜ[A] ω = b • ((1 : B) ⊗ₜ[A] ω) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hb, TensorProduct.tmul_smul, hφB, hΩ, map_smul, mapBaseChange_tmul, one_smul, map_smul,
          Algebra.smul_def]
  rw [hall, hz, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.formallySmooth_of_injective_cotangent [Algebra.FormallySmooth k B] [Module.Finite A Ω[A⁄k]] [Module.Finite B Ω[B⁄k]]
    (hinj : Function.Injective ((mapBaseChange k A B).lTensor (ResidueField B))) :
    Algebra.FormallySmooth A B := by
  have : Module.Free B Ω[B⁄k] := Module.free_of_flat_of_isLocalRing
  obtain ⟨l', hl'⟩ :=
    (IsLocalRing.split_injective_iff_lTensor_residueField_injective (mapBaseChange k A B)).2 hinj
  have hl : Function.Injective (mapBaseChange k A B) := by
    intro x y h
    have := congrArg l' h
    rwa [← LinearMap.comp_apply, hl', ← LinearMap.comp_apply, hl', LinearMap.id_apply,
      LinearMap.id_apply] at this
  have hfree : Module.Free B Ω[B⁄A] :=
    Module.free_of_lTensor_residueField_injective _ _ (KaehlerDifferential.map_surjective k A B)
      (exact_mapBaseChange_map k A B) hinj
  refine ⟨inferInstance, ⟨fun x y => ?_⟩⟩
  suffices h0 : ∀ z : H1Cotangent A B, z = 0 by rw [h0 x, h0 y]
  intro z
  have h1 : mapBaseChange k A B (H1Cotangent.δ k A B z) = 0 :=
    (H1Cotangent.exact_δ_mapBaseChange k A B).apply_apply_eq_zero z
  have h2 : H1Cotangent.δ k A B z = 0 := hl (by rw [h1, map_zero])
  obtain ⟨y, rfl⟩ := ((H1Cotangent.exact_map_δ k A B) z).1 h2
  rw [Subsingleton.elim y 0, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.formallySmooth_of_tangentVectorsExtend [Algebra.FormallySmooth k B] [Module.Finite A Ω[A⁄k]] [Module.Finite B Ω[B⁄k]]
    (htv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.TangentVectorsExtend A B) : Algebra.FormallySmooth A B :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.formallySmooth_of_injective_cotangent (k := k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.injective_of_tangentVectorsExtend htv)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.TangentVectors
