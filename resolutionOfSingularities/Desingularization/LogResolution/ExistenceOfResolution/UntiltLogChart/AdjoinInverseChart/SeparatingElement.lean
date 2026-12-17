import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.SeparatingElement
section

open Algebra TensorProduct

variable {R0 S S1 A1 : Type*} [CommRing R0] [CommRing S] [Algebra R0 S] [CommRing S1] [Algebra R0 S1]
  [CommRing A1] [Algebra R0 A1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.sub_includeLeft_mem_span (ψ : S →ₐ[R0] A1) (e : S ⊗[R0] S)
    (he : KaehlerDifferential.ideal R0 S = Ideal.span {e}) (d : A1 ⊗[R0] S) :
    d - includeLeft (R := R0) (S := R0) (productMap (AlgHom.id R0 A1) ψ d) ∈
      Ideal.span {Algebra.TensorProduct.map ψ (AlgHom.id R0 S) e} := by
  induction d using TensorProduct.induction_on with
  | zero => simp
  | tmul a s =>
    have hs : (1 : S) ⊗ₜ[R0] s - s ⊗ₜ[R0] (1 : S) ∈ Ideal.span {e} := by
      rw [← he]
      exact KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R0 s
    have hmap := Ideal.mem_map_of_mem (Algebra.TensorProduct.map ψ (AlgHom.id R0 S)) hs
    rw [Ideal.map_span, Set.image_singleton] at hmap
    have key : a ⊗ₜ[R0] s - includeLeft (R := R0) (S := R0)
        (productMap (AlgHom.id R0 A1) ψ (a ⊗ₜ[R0] s)) =
        (a ⊗ₜ[R0] (1 : S)) * Algebra.TensorProduct.map ψ (AlgHom.id R0 S)
          ((1 : S) ⊗ₜ[R0] s - s ⊗ₜ[R0] (1 : S)) := by
      simp [productMap_apply_tmul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul]
    rw [key]
    exact Ideal.mul_mem_left _ _ hmap
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hx hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.exists_separating_element [FormallyUnramified R0 S] [EssFiniteType R0 S] (σ1 : S1 →ₐ[R0] A1)
    (hσ1 : Function.Surjective σ1) (ψ : S →ₐ[R0] A1) :
    ∃ b : S1 ⊗[R0] S, productMap σ1 ψ b = 1 ∧ ∀ y, productMap σ1 ψ y = 0 →
      b * y ∈ (RingHom.ker σ1).map (includeLeft (R := R0) (S := R0) : S1 →ₐ[R0] S1 ⊗[R0] S) := by
  obtain ⟨e, he, hsp⟩ : ∃ e, IsIdempotentElem e ∧ KaehlerDifferential.ideal R0 S = Ideal.span {e} :=
    (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg R0 S)).mp <|
      (Ideal.cotangent_subsingleton_iff _).mp <| inferInstanceAs <| Subsingleton Ω[S⁄R0]
  let π1 := Algebra.TensorProduct.map σ1 (AlgHom.id R0 S)
  let θ := Algebra.TensorProduct.map ψ (AlgHom.id R0 S)
  let ρb := productMap (AlgHom.id R0 A1) ψ
  have hρ : ∀ y, productMap σ1 ψ y = ρb (π1 y) := by
    have hc : productMap σ1 ψ = ρb.comp π1 := by
      ext <;> simp [ρb, π1]
    intro y
    rw [hc]
    rfl
  have hρθ : ∀ x, ρb (θ x) = ψ (lmul' R0 x) := by
    have hc : ρb.comp θ = ψ.comp (lmul' R0) := by
      ext <;> simp [ρb, θ]
    intro x
    exact congrArg (fun f => f x) hc
  obtain ⟨eB, heB⟩ := Algebra.TensorProduct.map_surjective σ1 (AlgHom.id R0 S) hσ1
    Function.surjective_id (θ e)
  have hK : RingHom.ker π1 = (RingHom.ker σ1).map (includeLeft (R := R0) (S := R0) :
      S1 →ₐ[R0] S1 ⊗[R0] S) := Algebra.TensorProduct.rTensor_ker σ1 hσ1
  have he0 : lmul' R0 e = 0 := by
    have hm : e ∈ KaehlerDifferential.ideal R0 S := hsp ▸ Ideal.subset_span (Set.mem_singleton e)
    exact hm
  have hθe0 : ρb (θ e) = 0 := by rw [hρθ, he0, map_zero]
  refine ⟨1 - eB, ?_, ?_⟩
  · rw [map_sub, map_one, hρ, heB, hθe0, sub_zero]
  · intro y hy
    have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.sub_includeLeft_mem_span ψ e hsp (π1 y)
    rw [show productMap (AlgHom.id R0 A1) ψ (π1 y) = 0 by rw [← hρ, hy], map_zero, sub_zero] at hd
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hd
    obtain ⟨c', rfl⟩ := Algebra.TensorProduct.map_surjective σ1 (AlgHom.id R0 S) hσ1
      Function.surjective_id c
    have h1 : y - c' * eB ∈ RingHom.ker π1 := by
      rw [RingHom.mem_ker, map_sub, map_mul, heB]
      exact sub_eq_zero.mpr hc.symm
    have hidem : IsIdempotentElem (θ e) := he.map θ
    have h2 : (1 - eB) * eB ∈ RingHom.ker π1 := by
      rw [RingHom.mem_ker, map_mul, map_sub, map_one, heB, sub_mul, one_mul, hidem.eq, sub_self]
    rw [← hK]
    have hsplit : (1 - eB) * y = (1 - eB) * (y - c' * eB) + c' * ((1 - eB) * eB) := by ring
    rw [hsplit]
    exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.SeparatingElement
