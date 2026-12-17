import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
section

open DirectSum

section
variable {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_one_component : ((AddMonoidAlgebra.singleAddHom 0 : A →+ AddMonoidAlgebra A ℤ).comp (𝒜 0).subtype)
    (@GradedMonoid.GOne.one ℤ (fun i => 𝒜 i) _ _) = 1 := by
  show AddMonoidAlgebra.single 0 (((@GradedMonoid.GOne.one ℤ (fun i => 𝒜 i) _ _) : 𝒜 0) : A) = 1
  rw [SetLike.coe_gOne, AddMonoidAlgebra.one_def]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_mul_components {i j : ℤ} (ai : 𝒜 i) (aj : 𝒜 j) :
    ((AddMonoidAlgebra.singleAddHom (i + j) : A →+ AddMonoidAlgebra A ℤ).comp (𝒜 (i + j)).subtype)
      (@GradedMonoid.GMul.mul ℤ (fun i => 𝒜 i) _ _ i j ai aj) =
    ((AddMonoidAlgebra.singleAddHom i : A →+ AddMonoidAlgebra A ℤ).comp (𝒜 i).subtype) ai *
      ((AddMonoidAlgebra.singleAddHom j : A →+ AddMonoidAlgebra A ℤ).comp (𝒜 j).subtype) aj := by
  show AddMonoidAlgebra.single (i + j) (((@GradedMonoid.GMul.mul ℤ (fun i => 𝒜 i) _ _ i j ai aj) : 𝒜 (i + j)) : A) =
    AddMonoidAlgebra.single i (ai : A) * AddMonoidAlgebra.single j (aj : A)
  rw [SetLike.coe_gMul, AddMonoidAlgebra.single_mul_single]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coactionOfDirectSum : (⨁ i, 𝒜 i) →+* AddMonoidAlgebra A ℤ :=
  DirectSum.toSemiring (fun i => (AddMonoidAlgebra.singleAddHom i : A →+ AddMonoidAlgebra A ℤ).comp (𝒜 i).subtype)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_one_component 𝒜) (fun ai aj => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_mul_components 𝒜 ai aj)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction : A →+* AddMonoidAlgebra A ℤ :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coactionOfDirectSum 𝒜).comp (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_apply (a : A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜 a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coactionOfDirectSum 𝒜 (decompose 𝒜 a) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem {a : A} {l : ℤ} (ha : a ∈ 𝒜 l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜 a = AddMonoidAlgebra.single l a := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_apply, decompose_of_mem 𝒜 ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coactionOfDirectSum, toSemiring_of]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_coeff (a : A) (j : ℤ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜 a).coeff j = (decompose 𝒜 a j : A) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_apply]
  induction (decompose 𝒜 a) using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coactionOfDirectSum, toSemiring_of]
    classical
    show (AddMonoidAlgebra.single i (y : A)).coeff j = _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, DirectSum.of_apply]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, dif_pos rfl]
    · rw [if_neg h, dif_neg h]; rfl
  | add x y hx hy => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, DirectSum.add_apply,
      AddSubgroup.coe_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.mem_of_coaction {a : A} {l : ℤ} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜 a = AddMonoidAlgebra.single l a) : a ∈ 𝒜 l := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_of_decompose_eq_zero 𝒜 fun j hj => ?_
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_coeff, h]
  classical
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hj)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_map {B : Type*} [CommRing B] (ℬ : ℤ → AddSubgroup B) [GradedRing ℬ] (φ : A →+* B)
    (hφ : ∀ m a, a ∈ 𝒜 m → φ a ∈ ℬ m) (a : A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction ℬ (φ a) = AddMonoidAlgebra.mapRingHom ℤ φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜 a) := by
  apply AddMonoidAlgebra.coeff_injective
  ext j
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_coeff, AddMonoidAlgebra.coeff_mapRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_coeff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.decompose_map_of_graded φ hφ a j]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
