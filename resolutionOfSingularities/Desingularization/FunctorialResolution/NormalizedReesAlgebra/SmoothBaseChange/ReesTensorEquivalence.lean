import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.Denominators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ReesAlgebras
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.SpansOverBaseChange
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.TensorLocalization
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ReesTensorEquivalence
universe u

open TensorProduct Polynomial

section

variable {A B K KB : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing K] [Algebra A K] [CommRing KB]
  [Algebra B KB] [Algebra A KB] [IsScalarTower A B KB]

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorEquiv (N : Submodule A K) :
    ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) ⊗[_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N] K[X] ≃+* B ⊗[A] K[X] :=
  ((Algebra.TensorProduct.comm (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) K[X]).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) K[X] B).toRingEquiv).trans
  (Algebra.TensorProduct.comm A K[X] B).toRingEquiv

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorEquiv_tmul (N : Submodule A K) (r : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) (b : B) (c : K[X]) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorEquiv N ((r ⊗ₜ[A] b) ⊗ₜ[_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N] c) = b ⊗ₜ ((r : K[X]) * c) := by
  simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorEquiv, Algebra.TensorProduct.comm_tmul, Subalgebra.smul_def]

variable (B) in
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom (f : K →ₐ[A] KB) : B ⊗[A] K[X] →ₐ[B] KB[X] :=
  Algebra.TensorProduct.lift (Algebra.ofId B KB[X]) (Polynomial.mapAlgHom f) (fun _ _ => Commute.all _ _)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom_tmul (f : K →ₐ[A] KB) (b : B) (g : K[X]) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom B f (b ⊗ₜ g) = C (algebraMap B KB b) * g.map (f : K →+* KB) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom, Algebra.TensorProduct.lift_tmul]
  rfl

variable (B) in
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom (f : K →ₐ[A] KB) (N : Submodule A K) : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) ⊗[_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N] K[X] →+* KB[X] :=
  (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom B f).toRingHom.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorEquiv (B := B) N).toRingHom

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom_tmul (f : K →ₐ[A] KB) (N : Submodule A K) (r : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) (b : B) (c : K[X]) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom B f N ((r ⊗ₜ[A] b) ⊗ₜ[_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N] c) = C (algebraMap B KB b) * ((r : K[X]) * c).map (f : K →+* KB) := by
  change (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom B f) ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorEquiv (B := B) N) ((r ⊗ₜ[A] b) ⊗ₜ[_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N] c)) = _
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorEquiv_tmul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom_tmul]

section

variable (f : K →ₐ[A] KB) (ψ : B ⊗[A] K →ₐ[B] KB) (hψ : ∀ b x, ψ (b ⊗ₜ x) = algebraMap B KB b * f x)
include hψ

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom_injective (N : Submodule A K) (hψinj : Function.Injective ψ) : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom B f N) := by
  have hρ : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom B f) := by
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensor_polynomial_injective (ψ : B ⊗[A] K →+ KB) hψinj ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom B f).toRingHom : B ⊗[A] K[X] →+ KB[X]) ?_
    intro b g n
    show (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom B f (b ⊗ₜ g)).coeff n = ψ (b ⊗ₜ g.coeff n)
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialTensorHom_tmul, coeff_C_mul, coeff_map, hψ]
    rfl
  exact hρ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorEquiv (B := B) N).injective

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.monomial_one_mem_range_reesTensorHom (N : Submodule A K) (t : B ⊗[A] K) :
    monomial 1 (ψ t) ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom B f N).range := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul b x =>
    refine ⟨((1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗ₜ[A] b) ⊗ₜ[_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N] monomial 1 x, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom_tmul, OneMemClass.coe_one, one_mul, map_monomial, C_mul_monomial, hψ]
    rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra_mem_range (N : Submodule A K) (p : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N)) :
    algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N)) KB[X] p ∈
      ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom B f N).comp (algebraMap ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) (((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) ⊗[_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N] K[X]))).range := by
  set Rg := ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom B f N).comp (algebraMap ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) (((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) ⊗[_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N] K[X]))).range
  have hC : ∀ b : B, C (algebraMap B KB b) ∈ Rg := by
    intro b
    refine ⟨(1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗ₜ[A] b, ?_⟩
    rw [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom_tmul,
      OneMemClass.coe_one, one_mul, Polynomial.map_one, mul_one]
  have hmono : ∀ i, ∀ z ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N ^ i, monomial i z ∈ Rg := by
    intro i z hz
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_pow] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n, hn, rfl⟩ := hz
      refine ⟨(⟨monomial i n, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.monomial_mem_reesAlgebra.2 hn⟩ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗ₜ[A] (1 : B), ?_⟩
      rw [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom_tmul, map_one, map_one, one_mul, mul_one, map_monomial]
      rfl
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul b x _ hx =>
      rw [Algebra.smul_def, ← C_mul_monomial]
      exact mul_mem (hC b) hx
  show (p : KB[X]) ∈ Rg
  rw [(p : KB[X]).as_sum_support]
  exact sum_mem fun i _ => hmono i _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_reesAlgebra.1 p.2 i)

set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.coeff_one_mem_span (N : Submodule A K) [Algebra.Smooth A B]
    (v : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) ⊗[_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N] integralClosure (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) K[X]) :
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom B f N ((TensorProduct.toIntegralClosure (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) K[X] v : integralClosure _ _) :
      ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) ⊗[_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N] K[X])).coeff 1 ∈ Submodule.span B (f '' {x | _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x}) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add (TensorProduct.toIntegralClosure (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) K[X]) x y, Subalgebra.coe_add,
      map_add, coeff_add]
    exact add_mem hx hy
  | tmul x c =>
    have hc : IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) (c : K[X]) := c.2
    simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [add_tmul, RingHom.map_add, coeff_add]
      exact add_mem hx hy
    | tmul r b =>
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom_tmul, coeff_C_mul, coeff_map, ← Algebra.smul_def]
      refine Submodule.smul_mem _ b (Submodule.subset_span ⟨_, ?_, rfl⟩)
      exact (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.integralOverSubmodule_iff_isIntegral_monomial N _).2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.isIntegral_monomial_coeff N ((isIntegral_algebraMap (x := r)).mul hc) 1)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_span_of_integralOverSubmodule [Algebra.Smooth A B] (hψinj : Function.Injective ψ) (N : Submodule A K) {y : KB}
    (hy : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B f N) y) (hyr : y ∈ ψ.range) : y ∈ Submodule.span B (f '' {x | _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x}) := by
  obtain ⟨t, rfl⟩ := hyr
  obtain ⟨w, hw⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.monomial_one_mem_range_reesTensorHom f ψ hψ N t
  have hwi : IsIntegral ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) w := by
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.isIntegral_of_isIntegral_injective_map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom B f N) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesTensorHom_injective f ψ hψ N hψinj) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra_mem_range f ψ hψ N) ?_
    rw [hw]
    exact (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.integralOverSubmodule_iff_isIntegral_monomial _ _).1 hy
  obtain ⟨v, hv⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N)
    (S := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) ⊗[A] B) (B := K[X])).2 ⟨w, hwi⟩
  have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.coeff_one_mem_span f ψ hψ N v
  rw [hv] at this
  simpa [hw] using this

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ReesTensorEquivalence
