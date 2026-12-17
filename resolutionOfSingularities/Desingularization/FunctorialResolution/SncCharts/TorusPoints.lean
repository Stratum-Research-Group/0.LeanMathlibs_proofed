import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.GroupoidPoints
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
namespace Desingularization.FunctorialResolution.SncCharts.TorusPoints
open TensorProduct

universe u

section

noncomputable section

variable {R : Type u} [CommRing R] [IsDomain R]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.laurentPolynomialRing_isSeparableOver (q : ℕ) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.IsSeparableOver R (AddMonoidAlgebra R (Fin q →₀ ℤ)) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact AddMonoidAlgebra.single_right_inj.1 hab
  · intro K' _ _ _
    let : Algebra R K' := ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
    let f : AddMonoidAlgebra R (Fin q →₀ ℤ) ⊗[R] K' →+* AddMonoidAlgebra K' (Fin q →₀ ℤ) :=
      (AddMonoidAlgebra.scalarTensorEquiv R K' (M := Fin q →₀ ℤ)).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.comm R (AddMonoidAlgebra R (Fin q →₀ ℤ)) K').toRingEquiv.toRingHom
    have hf : Function.Injective f := fun a b h =>
      (Algebra.TensorProduct.comm R (AddMonoidAlgebra R (Fin q →₀ ℤ)) K').injective
        ((AddMonoidAlgebra.scalarTensorEquiv R K' (M := Fin q →₀ ℤ)).injective h)
    exact isReduced_of_injective f hf

def _root_.Desingularization.FunctorialResolution.SncCharts.laurentVariableUnit (q : ℕ) (a : Fin q) : (AddMonoidAlgebra R (Fin q →₀ ℤ))ˣ where
  val := AddMonoidAlgebra.single (Finsupp.single a 1) 1
  inv := AddMonoidAlgebra.single (Finsupp.single a (-1)) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, mul_one]
    rfl
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, mul_one]
    rfl

def _root_.Desingularization.FunctorialResolution.SncCharts.laurentCharacter {D : Type u} [CommRing D] {q : ℕ} (u : Fin q → Dˣ) : Multiplicative (Fin q →₀ ℤ) →* D where
  toFun m := ((∏ a, u a ^ (Multiplicative.toAdd m a) : Dˣ) : D)
  map_one' := by simp
  map_mul' m n := by
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    congr 2
    funext a
    rw [toAdd_mul, Finsupp.add_apply, zpow_add]

end

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.torusPoints_lie_on_invariantHull : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.DiagonalTorusStability.{u} := by
  intro k _ R _ _ _ r q e I hI D _ u x hst hm
  let Lq := AddMonoidAlgebra R (Fin q →₀ ℤ)
  let t : Fin q → Lqˣ := _root_.Desingularization.FunctorialResolution.SncCharts.laurentVariableUnit q
  let M : Matrix (Fin r) (Fin r) Lq := Matrix.diagonal fun i => ((∏ a, t a ^ e i a : Lqˣ) : Lq)
  have hM : IsUnit M.det := by
    rw [Matrix.det_diagonal, ← Units.coe_prod]
    exact Units.isUnit _
  let uth : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing k R r →+* Lq := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.mkGroupoidPoint (algebraMap R Lq) M hM
  have hs : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource uth = algebraMap R Lq := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.source_mkGroupoidPoint _ _ _
  have ht : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget uth = algebraMap R Lq := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.target_mkGroupoidPoint _ _ _
  have hmu : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix uth = M := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.frameMatrix_mkGroupoidPoint _ _ _
  have hIu : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.IsPointOf I uth := hI Lq t uth (hs.trans ht.symm) hmu
  have hz : RingHom.ker uth ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.separableComponents k R r I :=
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.ker_mem_separableGenericPoints uth hIu (hs ▸ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.isSeparableHom_algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.laurentPolynomialRing_isSeparableOver q))
      (ht ▸ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.isSeparableHom_algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.laurentPolynomialRing_isSeparableOver q))
  let g : Lq →+* D := AddMonoidAlgebra.liftNCRingHom (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource x) (_root_.Desingularization.FunctorialResolution.SncCharts.laurentCharacter u) (fun _ _ => Commute.all _ _)
  have hgC : g.comp (algebraMap R Lq) = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource x := by
    ext a
    show g (AddMonoidAlgebra.single 0 a) = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource x a
    rw [AddMonoidAlgebra.liftNCRingHom_single, ofAdd_zero, map_one, mul_one]
  have hgt : ∀ a, Units.map (g : Lq →* D) (t a) = u a := by
    intro a
    ext
    show g (AddMonoidAlgebra.single (Finsupp.single a 1) 1) = (u a : D)
    rw [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
    show ((∏ b, u b ^ (Finsupp.single a (1 : ℤ) b) : Dˣ) : D) = (u a : D)
    rw [Finset.prod_eq_single a (fun b _ hb => by rw [Finsupp.single_eq_of_ne hb, zpow_zero])
      (fun h => absurd (Finset.mem_univ a) h), Finsupp.single_eq_same, zpow_one]
  have hx : x = g.comp uth := by
    apply _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.groupoidPoint_hom_ext
    · show _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource x = g.comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource uth)
      rw [hs, hgC]
    · show _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget x = g.comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget uth)
      rw [ht, hgC, hst]
    · rw [hm]
      show _ = (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.genericMatrix k R r).map (g.comp uth)
      change _ = (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix uth).map g
      rw [hmu, Matrix.diagonal_map (map_zero g)]
      congr 1
      funext i
      have h1 : g ((∏ a, t a ^ e i a : Lqˣ) : Lq) =
          ((Units.map (g : Lq →* D) (∏ a, t a ^ e i a) : Dˣ) : D) := rfl
      rw [h1, map_prod]
      simp only [map_zpow, hgt]
  intro a ha
  rw [RingHom.mem_ker, hx, RingHom.comp_apply, (sInf_le hz : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.separablePart k R r I ≤ _) ha, map_zero]

end

end Desingularization.FunctorialResolution.SncCharts.TorusPoints
