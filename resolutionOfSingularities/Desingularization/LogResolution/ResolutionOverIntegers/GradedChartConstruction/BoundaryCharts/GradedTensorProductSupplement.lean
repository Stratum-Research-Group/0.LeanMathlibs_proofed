import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedTensorProduct
namespace Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedTensorProductSupplement
section

open TensorProduct

section
variable {R A B T : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing T] [Algebra R A]
  [Algebra R B]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.tensorProductLift (f : A →+* T) (g : B →+* T)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) : A ⊗[R] B →+* T :=
  letI : Algebra R T := (f.comp (algebraMap R A)).toAlgebra
  (Algebra.TensorProduct.lift (S := R) (⟨f, fun _ => rfl⟩ : A →ₐ[R] T)
    (⟨g, fun r => (RingHom.congr_fun h r).symm⟩ : B →ₐ[R] T) (fun _ _ => Commute.all _ _)).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.tensorProductLift_tmul (f : A →+* T) (g : B →+* T)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) (x : A) (y : B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.tensorProductLift f g h (x ⊗ₜ y) = f x * g y := by
  let _ : Algebra R T := (f.comp (algebraMap R A)).toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ _ x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.ringHom_ext_tensorProduct {φ ψ : A ⊗[R] B →+* T} (h1 : ∀ x : A, φ (x ⊗ₜ 1) = ψ (x ⊗ₜ 1))
    (h2 : ∀ y : B, φ (1 ⊗ₜ y) = ψ (1 ⊗ₜ y)) : φ = ψ := by
  refine RingHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have e : (x ⊗ₜ[R] y : A ⊗[R] B) = (x ⊗ₜ 1) * (1 ⊗ₜ y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e, map_mul, map_mul, h1, h2]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.algebraMap_tmul_one (r : R) :
    (algebraMap R A r) ⊗ₜ[R] (1 : B) = (1 : A) ⊗ₜ[R] algebraMap R B r := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end

section
variable {R S E : Type*} [CommRing R] [CommRing S] [CommRing E] [Algebra R S] [Algebra R E]
variable {σ : Type*}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.formallyEtale_and_essFiniteType_eval₂Hom_tensorProduct (κ : MvPolynomial σ R →+* E) (hκ : κ.comp MvPolynomial.C = algebraMap R E)
    (he : κ.FormallyEtale) (hf : κ.EssFiniteType) :
    (MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : S →ₐ[R] E ⊗[R] S).toRingHom
      (fun i => Algebra.TensorProduct.includeLeftRingHom (κ (MvPolynomial.X i)))).FormallyEtale ∧
    (MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : S →ₐ[R] E ⊗[R] S).toRingHom
      (fun i => Algebra.TensorProduct.includeLeftRingHom (κ (MvPolynomial.X i)))).EssFiniteType := by
  set φ := MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : S →ₐ[R] E ⊗[R] S).toRingHom
      (fun i => Algebra.TensorProduct.includeLeftRingHom (κ (MvPolynomial.X i))) with hφ
  let iP : Algebra (MvPolynomial σ R) E := κ.toAlgebra
  let iQ : Algebra (MvPolynomial σ R) (MvPolynomial σ S) :=
    (MvPolynomial.map (algebraMap R S)).toAlgebra
  have hamQ : ∀ p, algebraMap (MvPolynomial σ R) (MvPolynomial σ S) p =
      MvPolynomial.map (algebraMap R S) p := fun _ => rfl
  have hamE : ∀ p, algebraMap (MvPolynomial σ R) E p = κ p := fun _ => rfl
  have hκC : ∀ r, κ (MvPolynomial.C r) = algebraMap R E r := fun r => RingHom.congr_fun hκ r
  have hu : φ.comp (algebraMap (MvPolynomial σ R) (MvPolynomial σ S)) =
      (Algebra.TensorProduct.includeLeftRingHom (R := R) (B := S)).comp
        (algebraMap (MvPolynomial σ R) E) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, hamQ, hamE, MvPolynomial.map_C, hφ, MvPolynomial.eval₂Hom_C,
        hκC, Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.algebraMap_tmul_one a).symm
    · intro i
      simp only [RingHom.comp_apply, hamQ, hamE, MvPolynomial.map_X, hφ, MvPolynomial.eval₂Hom_X']
  let u := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.tensorProductLift φ (Algebra.TensorProduct.includeLeftRingHom (R := R) (B := S)) hu
  have hw : (Algebra.TensorProduct.includeRight : E →ₐ[MvPolynomial σ R]
      MvPolynomial σ S ⊗[MvPolynomial σ R] E).toRingHom.comp (algebraMap R E) =
      ((Algebra.TensorProduct.includeLeftRingHom (R := MvPolynomial σ R) (B := E)).comp
        MvPolynomial.C).comp (algebraMap R S) := by
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [← hκC, ← hamE, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.algebraMap_tmul_one, hamQ, MvPolynomial.map_C]
  let w := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.tensorProductLift (R := R) _ _ hw
  have hwt : ∀ (x : E) (y : S), w (x ⊗ₜ y) =
      (MvPolynomial.C y) ⊗ₜ[MvPolynomial σ R] x := by
    intro x y
    simp only [w, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.tensorProductLift_tmul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, RingHom.comp_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
  have hut : ∀ (q : MvPolynomial σ S) (x : E), u (q ⊗ₜ x) = φ q * (x ⊗ₜ 1) := by
    intro q x
    simp only [u, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.tensorProductLift_tmul, Algebra.TensorProduct.includeLeftRingHom_apply]
  have hwφ : w.comp φ = Algebra.TensorProduct.includeLeftRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, hφ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, hwt,
        Algebra.TensorProduct.includeLeftRingHom_apply]
      try rfl
    · intro i
      simp only [RingHom.comp_apply, hφ, MvPolynomial.eval₂Hom_X',
        Algebra.TensorProduct.includeLeftRingHom_apply, hwt, map_one]
      try rw [← hamE, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.algebraMap_tmul_one, hamQ, MvPolynomial.map_X]
  have h1 : u.comp w = RingHom.id _ := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.ringHom_ext_tensorProduct (fun x => ?_) (fun y => ?_)
    · simp only [RingHom.comp_apply, hwt, map_one, hut, RingHom.id_apply, one_mul]
    · simp only [RingHom.comp_apply, hwt, hut, RingHom.id_apply, hφ,
        MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply]
      rw [← Algebra.TensorProduct.one_def, mul_one]
  have h2 : w.comp u = RingHom.id _ := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.ringHom_ext_tensorProduct (fun q => ?_) (fun x => ?_)
    · simp only [RingHom.comp_apply, hut, map_mul, RingHom.id_apply]
      rw [← RingHom.comp_apply w φ, hwφ, hwt, Algebra.TensorProduct.includeLeftRingHom_apply,
        MvPolynomial.C_1, ← Algebra.TensorProduct.one_def, mul_one]
    · simp only [RingHom.comp_apply, hut, map_one, one_mul, hwt, RingHom.id_apply]
  let eR : (MvPolynomial σ S ⊗[MvPolynomial σ R] E) ≃+* E ⊗[R] S := RingEquiv.ofRingHom u w h1 h2
  let _ : Algebra (MvPolynomial σ S) (E ⊗[R] S) := φ.toAlgebra
  let eA : (MvPolynomial σ S ⊗[MvPolynomial σ R] E) ≃ₐ[MvPolynomial σ S] E ⊗[R] S :=
    AlgEquiv.ofRingEquiv (f := eR) (fun q => by
      show u (q ⊗ₜ 1) = φ q
      rw [hut, ← Algebra.TensorProduct.one_def, mul_one])
  have : Algebra.FormallyEtale (MvPolynomial σ R) E := he
  have : Algebra.EssFiniteType (MvPolynomial σ R) E := hf
  exact ⟨Algebra.FormallyEtale.of_equiv eA, Algebra.EssFiniteType.of_surjective eA.toAlgHom eA.surjective⟩

end

section
variable {ι S : Type*} [DecidableEq ι] [AddCommMonoid ι] [CommRing S] (𝒜 : ι → AddSubgroup S)
  [GradedRing 𝒜]

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.algebraDegreeZero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.mem_gradeSubmodule (i : ι) (x : S) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.gradeSubmodule 𝒜 i ↔ x ∈ 𝒜 i := Iff.rfl

end

section
variable {ι R B : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing R] [CommRing B] [Algebra R B]
  (ℬ : ι → Submodule R B) [GradedAlgebra ℬ]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.toGradedRing : GradedRing (fun i => (ℬ i).toAddSubgroup) where
  one_mem := SetLike.GradedOne.one_mem (A := ℬ)
  mul_mem := fun _ _ _ _ ha hb => SetLike.GradedMul.mul_mem (A := ℬ) ha hb
  decompose' := DirectSum.decompose ℬ
  left_inv := DirectSum.Decomposition.left_inv (ℳ := ℬ)
  right_inv := DirectSum.Decomposition.right_inv (ℳ := ℬ)

end

end

section

open TensorProduct

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.exists_graded_tensorProduct_etale : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedEtaleBaseChange.{u} := by
  intro l nB S E _ _ 𝒜 _ κ he hf
  let _ : Algebra (𝒜 0) S := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.algebraDegreeZero 𝒜
  let _ : Algebra (𝒜 0) E := (κ.comp MvPolynomial.C).toAlgebra
  refine ⟨E ⊗[𝒜 0] S, inferInstance, fun w => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.gradeSubmodule 𝒜 w).baseChange E).toAddSubgroup,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.toGradedRing (fun w => (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.gradeSubmodule 𝒜 w).baseChange E),
    (Algebra.TensorProduct.includeRight : S →ₐ[𝒜 0] E ⊗[𝒜 0] S).toRingHom,
    Algebra.TensorProduct.includeLeftRingHom, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w s hs
    exact Submodule.tmul_mem_baseChange_of_mem (1 : E) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.mem_gradeSubmodule 𝒜 w s).2 hs)
  · intro x
    exact Submodule.tmul_mem_baseChange_of_mem x (SetLike.GradedOne.one_mem (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.gradeSubmodule 𝒜))
  · intro a
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.algebraMap_tmul_one (A := E) (B := S) a
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.formallyEtale_and_essFiniteType_eval₂Hom_tensorProduct κ rfl he hf).1
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.formallyEtale_and_essFiniteType_eval₂Hom_tensorProduct κ rfl he hf).2
  · intro T _ f g hfg
    have hc : g.comp (algebraMap (𝒜 0) E) = f.comp (algebraMap (𝒜 0) S) :=
      RingHom.ext fun a => hfg a
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.tensorProductLift g f hc, RingHom.ext fun s => ?_, RingHom.ext fun x => ?_⟩
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.tensorProductLift_tmul]
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedBaseChange.tensorProductLift_tmul]
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul x y =>
      refine AddSubmonoid.subset_closure ⟨y, x, ?_⟩
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add a b ha hb => exact add_mem ha hb

end

end Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedTensorProductSupplement
