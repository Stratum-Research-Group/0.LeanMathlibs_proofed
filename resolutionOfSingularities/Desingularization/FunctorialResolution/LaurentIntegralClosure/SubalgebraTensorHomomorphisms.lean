import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentIntegralClosure.LaurentTensorHomomorphisms
import Desingularization.FunctorialResolution.LaurentIntegralClosure.PolynomialsInLaurentRings
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ReesAlgebras
import Mathlib.RingTheory.Smooth.IntegralClosure
namespace Desingularization.FunctorialResolution.LaurentIntegralClosure.SubalgebraTensorHomomorphisms
universe u

section

open TensorProduct Polynomial

noncomputable section

variable {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra A K] [IsFractionRing A K]
  {K' : Type u} [Field K'] (φ : K →+* K') {A'' : Type u} [CommRing A''] [Algebra A A'']
  (j : A'' →+* K') (hj : ∀ a : A, φ (algebraMap A K a) = j (algebraMap A A'' a)) (r : ℕ)

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom (R'' : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : R'' ⊗[A] A'' →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r :=
  (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r).comp (Algebra.TensorProduct.map R''.val (AlgHom.id A A'')).toRingHom

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom_tmul (R'' : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (x : R'') (y : A'') :
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r R'' (x ⊗ₜ y) = _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ⊗ₜ y) := rfl

def _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv (R'' : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : (R'' ⊗[A] A'') ⊗[R''] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r ≃+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r ⊗[A] A'' :=
  (Algebra.TensorProduct.comm R'' (R'' ⊗[A] A'') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange A R'' R'' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) A'').toRingEquiv

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv_tmul (R'' : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (x : R'') (y : A'') (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv (A'' := A'') r R'' ((x ⊗ₜ y) ⊗ₜ c) = ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * c) ⊗ₜ y := by
  simp [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
    Subalgebra.smul_def]

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_mem_range_mapRingHom (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r ⊗[A] A'') :
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r w ∈ (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj)).range := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul f y =>
    refine ⟨AddMonoidAlgebra.mapRingHom (Fin r → ℤ)
      (Algebra.TensorProduct.includeLeftRingHom (R := A) (B := A'')) f *
      AddMonoidAlgebra.single 0 (1 ⊗ₜ y), ?_⟩
    rw [map_mul, AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom_tmul, map_one, one_mul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_tmul]
    congr 1
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n => ?_)
    show (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj) (AddMonoidAlgebra.mapRingHom (Fin r → ℤ)
      (Algebra.TensorProduct.includeLeftRingHom (R := A) (B := A'')) f)).coeff n =
        (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ f).coeff n
    rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_mapRingHom,
      AddMonoidAlgebra.coeff_mapRingHom]
    show _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj (f.coeff n ⊗ₜ 1) = _
    rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom_tmul, map_one, mul_one]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_of_isIntegral_tensor [Algebra.Smooth A A''] (hji : Function.Injective j)
    (hnorm : ∀ c : K', (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj).IsIntegralElem c → c ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj).range)
    (R'' : Subalgebra A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {X : Type u} [CommRing X] [Algebra X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)]
    (hX : ∀ x : X, algebraMap X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) x ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r R'').range) (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) (hz : IsIntegral X z) :
    z ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r ((integralClosure R'' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars A)).range := by
  have hzB : z ∈ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r).range := by
    let _ : Algebra (K ⊗[A] A'') K' := (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.fractionTensorHom φ j hj).toAlgebra
    have hint : (AddMonoidAlgebra.mapRingHom (Fin r → ℤ)
        (algebraMap (K ⊗[A] A'') K')).IsIntegralElem z := by
      obtain ⟨p, hpm, hp⟩ := hz
      have hl : p.map (algebraMap X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∈
          Polynomial.lifts (AddMonoidAlgebra.mapRingHom (Fin r → ℤ)
            (algebraMap (K ⊗[A] A'') K')) := by
        refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
        rw [coeff_map]
        obtain ⟨w, hw⟩ := hX (p.coeff i)
        rw [← hw]
        exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_mem_range_mapRingHom φ j hj r _
      obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl (hpm.map _)
      exact ⟨q, hqm, by rw [← eval_map, hq, eval_map]; exact hp⟩
    exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mem_range_laurentTensorHom φ j hj r z fun n => hnorm _ (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.isIntegral_coeff_of_isIntegralElem z hint n)
  obtain ⟨w, rfl⟩ := hzB
  let Θ : (R'' ⊗[A] A'') ⊗[R''] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r :=
    (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r).comp (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv (A'' := A'') r R'').toRingHom
  have hΘ : Function.Injective Θ :=
    (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom_injective φ j hj r hji).comp (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv (A'' := A'') r R'').injective
  have hΘs : ∀ s : R'' ⊗[A] A'', Θ (algebraMap (R'' ⊗[A] A'') ((R'' ⊗[A] A'') ⊗[R''] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) s) =
      _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom φ j hj r R'' s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
    | tmul x y =>
      show _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv (A'' := A'') r R'' ((x ⊗ₜ y) ⊗ₜ 1)) = _
      rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv_tmul, mul_one, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.subalgebraTensorHom_tmul]
  have hrng : ∀ x : X, algebraMap X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) x ∈
      (Θ.comp (algebraMap (R'' ⊗[A] A'') _)).range := by
    intro x
    obtain ⟨s, hs⟩ := hX x
    exact ⟨s, (hΘs s).trans hs⟩
  have hw' : IsIntegral (R'' ⊗[A] A'') ((_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv (A'' := A'') r R'').symm w) :=
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.isIntegral_of_isIntegral_injective_map Θ hΘ hrng (by
      show IsIntegral X (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.laurentTensorHom φ j hj r (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv (A'' := A'') r R'' ((_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv (A'' := A'') r R'').symm w)))
      rw [RingEquiv.apply_symm_apply]
      exact hz)
  obtain ⟨v, hv⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R'')
    (S := R'' ⊗[A] A'') (B := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).2 ⟨_, hw'⟩
  have hv' : (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv (A'' := A'') r R'').symm w =
      Algebra.TensorProduct.map (AlgHom.id (R'' ⊗[A] A'') (R'' ⊗[A] A''))
        (integralClosure R'' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).val v :=
    (congrArg Subtype.val hv).symm
  have hw : w = _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv (A'' := A'') r R'' (Algebra.TensorProduct.map
      (AlgHom.id (R'' ⊗[A] A'') (R'' ⊗[A] A'')) (integralClosure R'' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).val v) := by
    rw [← hv', RingEquiv.apply_symm_apply]
  rw [hw]
  clear hw hv' hv hw'
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; exact zero_mem _
  | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add]; exact add_mem h₁ h₂
  | tmul s c =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    induction s using TensorProduct.induction_on with
    | zero => rw [zero_tmul, map_zero, map_zero]; exact zero_mem _
    | add s₁ s₂ h₁ h₂ => rw [add_tmul, map_add, map_add]; exact add_mem h₁ h₂
    | tmul x y =>
      rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.cancelTensorEquiv_tmul]
      exact ⟨⟨(x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * c, (isIntegral_algebraMap (x := x)).mul c.2⟩ ⊗ₜ y, rfl⟩

end

end

end Desingularization.FunctorialResolution.LaurentIntegralClosure.SubalgebraTensorHomomorphisms
