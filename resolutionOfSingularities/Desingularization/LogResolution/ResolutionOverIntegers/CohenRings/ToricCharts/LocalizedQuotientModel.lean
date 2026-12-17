import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatAwayQuotientRelations
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace LocalizedQuotientPresentation
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

noncomputable abbrev LocalizedQuotientModel {T : Type u} [CommRing T] (Fi : Ideal T) (h g : T) : Type u :=
  Localization.Away (algebraMap (T ⧸ Fi) (Localization.Away (Ideal.Quotient.mk Fi h)) (Ideal.Quotient.mk Fi g))

set_option maxHeartbeats 800000 in
theorem exists_surjective_localizedQuotientModel_ker_eq_span {K T : Type u} [CommRing K] [CommRing T] [Algebra K T] (e0 : K)
    (A1 : Type u) [CommRing A1] (ψ1 : T →+* A1) (hψ1 : Function.Surjective ψ1) (hα1 : ψ1 (algebraMap K T e0) = 0)
    (Fi : Ideal T) (c W h0 : T) (hcL : ∀ x, ψ1 x = 0 → c * x ∈ Fi ⊔ Ideal.span {algebraMap K T e0})
    (hMulGeneratorEqZero : ∀ f ∈ Fi, ψ1 W * ψ1 f = 0) (v1 : T)
    (A2 : Type u) [CommRing A2] [Algebra A1 A2] [IsLocalization.Away (ψ1 (c * W * h0 * v1)) A2] :
    ∃ θ : LocalizedQuotientModel Fi h0 (c * W * v1) →+* A2, Function.Surjective θ ∧
      RingHom.ker θ = Ideal.span {algebraMap K (LocalizedQuotientModel Fi h0 (c * W * v1)) e0} ∧
      ∀ k, θ (algebraMap K (LocalizedQuotientModel Fi h0 (c * W * v1)) k) = algebraMap A1 A2 (ψ1 (algebraMap K T k)) := by
  classical
  have hv : IsUnit (algebraMap A1 A2 (ψ1 (c * W * h0 * v1))) := IsLocalization.Away.algebraMap_isUnit _
  have hWA : IsUnit (algebraMap A1 A2 (ψ1 W)) := by
    refine isUnit_of_mul_isUnit_left (y := algebraMap A1 A2 (ψ1 (c * h0 * v1))) ?_
    rw [← map_mul, ← map_mul, show W * (c * h0 * v1) = c * W * h0 * v1 by ring]; exact hv
  have hkill : Fi ≤ RingHom.ker ((algebraMap A1 A2).comp ψ1) := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply]
    exact (hWA.mul_right_eq_zero).mp (by rw [← map_mul, hMulGeneratorEqZero x hx, map_zero])
  let φB : T ⧸ Fi →+* A2 := Ideal.Quotient.lift _ ((algebraMap A1 A2).comp ψ1) fun a ha => hkill ha
  have hφB : ∀ t, φB (Ideal.Quotient.mk Fi t) = algebraMap A1 A2 (ψ1 t) := fun t => Ideal.Quotient.lift_mk _ _ _
  have hgh : Ideal.Quotient.mk Fi (c * W * v1) * Ideal.Quotient.mk Fi h0 = Ideal.Quotient.mk Fi (c * W * h0 * v1) := by
    rw [← map_mul, show c * W * v1 * h0 = c * W * h0 * v1 by ring]
  have hφv : IsUnit (φB (Ideal.Quotient.mk Fi (c * W * v1) * Ideal.Quotient.mk Fi h0)) := by
    rw [hgh, hφB]; exact hv
  have hunits : ∀ y : Submonoid.powers (Ideal.Quotient.mk Fi (c * W * v1) * Ideal.Quotient.mk Fi h0), IsUnit (φB y) := by
    rintro ⟨_, m, rfl⟩; rw [map_pow]; exact hφv.pow m
  let θ : LocalizedQuotientModel Fi h0 (c * W * v1) →+* A2 := IsLocalization.lift hunits
  have hθ : ∀ b, θ (algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) b) = φB b := fun b => IsLocalization.lift_eq hunits b
  have htowK : ∀ k, algebraMap K (LocalizedQuotientModel Fi h0 (c * W * v1)) k =
      algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi (algebraMap K T k)) := by
    intro k
    rw [IsScalarTower.algebraMap_apply K (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1))]
    rfl
  have hθK : ∀ k, θ (algebraMap K (LocalizedQuotientModel Fi h0 (c * W * v1)) k) = algebraMap A1 A2 (ψ1 (algebraMap K T k)) := fun k => by
    rw [htowK, hθ, hφB]
  have hLmap : ∀ y ∈ Fi ⊔ Ideal.span {algebraMap K T e0},
      algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi y) ∈
        Ideal.span {algebraMap K (LocalizedQuotientModel Fi h0 (c * W * v1)) e0} := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have e2 : algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi (s * algebraMap K T e0)) =
        algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi s) * algebraMap K (LocalizedQuotientModel Fi h0 (c * W * v1)) e0 := by
      rw [htowK, ← map_mul, ← map_mul]
    rw [map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, zero_add, e2]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hvv : IsUnit (algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi (c * W * h0 * v1))) := by
    rw [← hgh]; exact IsLocalization.Away.algebraMap_isUnit _
  have hc' : IsUnit (algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi c)) := by
    refine isUnit_of_mul_isUnit_left (y := algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi (W * h0 * v1))) ?_
    rw [← map_mul, ← map_mul, show c * (W * h0 * v1) = c * W * h0 * v1 by ring]; exact hvv
  refine ⟨θ, fun a => ?_, le_antisymm (fun x hx => ?_) ?_, hθK⟩
  · obtain ⟨⟨x, ⟨_, N, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers (ψ1 (c * W * h0 * v1))) a
    obtain ⟨t, rfl⟩ := hψ1 x
    refine ⟨IsLocalization.mk' (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi t)
      (⟨_, N, rfl⟩ : Submonoid.powers (Ideal.Quotient.mk Fi (c * W * v1) * Ideal.Quotient.mk Fi h0)), ?_⟩
    rw [IsLocalization.lift_mk'_spec, hφB, map_pow, hgh, hφB, ← map_pow, mul_comm]
    exact hx.symm
  · obtain ⟨⟨b, ⟨_, N, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective
      (Submonoid.powers (Ideal.Quotient.mk Fi (c * W * v1) * Ideal.Quotient.mk Fi h0)) x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [RingHom.mem_ker] at hx
    have h1 : algebraMap A1 A2 (ψ1 t) = 0 := by
      have := (IsLocalization.lift_mk'_spec (M := Submonoid.powers _) (S := LocalizedQuotientModel Fi h0 (c * W * v1)) hunits _ 0 _).mp hx
      rw [mul_zero, hφB] at this; exact this
    obtain ⟨⟨_, M', rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (ψ1 (c * W * h0 * v1))) A2 _).mp h1
    have hk1 : ψ1 ((c * W * h0 * v1) ^ M' * t) = 0 := by rw [map_mul, map_pow]; exact hm
    have hL := hcL _ hk1
    rw [IsLocalization.mk'_mem_iff]
    have hu1 : IsUnit (algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi (c * (c * W * h0 * v1) ^ M'))) := by
      have e1 : algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi (c * (c * W * h0 * v1) ^ M')) =
          algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi c) *
          (algebraMap (T ⧸ Fi) (LocalizedQuotientModel Fi h0 (c * W * v1)) (Ideal.Quotient.mk Fi (c * W * h0 * v1))) ^ M' := by
        rw [← map_pow, ← map_mul, ← map_pow, ← map_mul]
      rw [e1]; exact hc'.mul (hvv.pow M')
    rw [← Ideal.unit_mul_mem_iff_mem _ hu1, ← map_mul, ← map_mul,
      show c * (c * W * h0 * v1) ^ M' * t = c * ((c * W * h0 * v1) ^ M' * t) by ring]
    exact hLmap _ hL
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, hθK, hα1, map_zero]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem exists_flat_finiteType_surjection_ker_eq_span (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.KrullDimAssociatedGradedEq.{u}) (hFQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.FlatQuotientOfWeaklyRegularClosedFiber.{u}) (hFO : FlatLocusIsOpen.{u})
    (κ : Type u) [Field κ] (O : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (χ : Multiplicative Q →* O) (α : Q)
    (ht : IsToric Q) (hs : IsSharp Q) (hα0 : α ≠ 0)
    (haa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ ≤ maximalIdeal O) (hreg : IsRegularLocalRing (O ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ))
    (hdim : ringKrullDim O = (r : WithBot ℕ∞) + ringKrullDim (O ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ))
    [IsLocalRing (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})]
    (ρ : AddMonoidAlgebra κ Q →+* O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})
    (hρof : ∀ q, ρ (AddMonoidAlgebra.of κ Q q) = Ideal.Quotient.mk _ (χ q))
    {n : ℕ} (A1 : Type u) [CommRing A1] (ψ1 : MvPolynomial (Fin n) (AddMonoidAlgebra κ Q) →+* A1)
    (hψ1 : Function.Surjective ψ1) (ι : A1 →+* O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})
    (hψC : ∀ k, ι (ψ1 (algebraMap (AddMonoidAlgebra κ Q) _ k)) = ρ k)
    (hα1 : ψ1 (algebraMap (AddMonoidAlgebra κ Q) _ (AddMonoidAlgebra.single α 1)) = 0)
    (hloc1 : ∀ a, ∃ x y, IsUnit (ι y) ∧ a * ι y = ι x)
    (hloc2 : ∀ x, ι x = 0 → ∃ w, IsUnit (ι w) ∧ w * x = 0) :
    ∃ u0, IsUnit (ι (ψ1 u0)) ∧ ∀ v1, IsUnit (ι (ψ1 v1)) →
      ∀ (A2 : Type u) [CommRing A2] [Algebra A1 A2] [IsLocalization.Away (ψ1 (u0 * v1)) A2],
      ∃ (Rb : Type u) (_ : CommRing Rb) (_ : Algebra (AddMonoidAlgebra κ Q) Rb),
        Algebra.FiniteType (AddMonoidAlgebra κ Q) Rb ∧ Module.Flat (AddMonoidAlgebra κ Q) Rb ∧
        ∃ θ : Rb →+* A2, Function.Surjective θ ∧
          RingHom.ker θ = Ideal.span {algebraMap (AddMonoidAlgebra κ Q) Rb (AddMonoidAlgebra.single α 1)} ∧
          ∀ k, θ (algebraMap (AddMonoidAlgebra κ Q) Rb k) =
            algebraMap A1 A2 (ψ1 (algebraMap (AddMonoidAlgebra κ Q) _ k)) := by
  obtain ⟨k, F, c, W, h0, hc, hW, hh, hcL, hMulGeneratorEqZero, hflatB⟩ := exists_relations_flat_away_quotient hD hFQ hFO κ O Q χ α ht hs hα0 haa hreg hdim ρ
    hρof A1 ψ1 hψ1 ι hψC hloc1 hloc2
  refine ⟨c * W * h0, by rw [map_mul, map_mul, map_mul, map_mul]; exact (hc.mul hW).mul hh, fun v1 _ A2 _ _ _ => ?_⟩
  have hWF' : ∀ f ∈ Ideal.ofList (List.ofFn F), ψ1 W * ψ1 f = 0 := by
    intro f hf
    rw [Ideal.ofList] at hf
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hMulGeneratorEqZero i
    | zero => rw [map_zero, mul_zero]
    | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eq_mul, map_mul, mul_left_comm, hx, mul_zero]
  haveI := hflatB
  obtain ⟨θ, hθs, hθk, hθK⟩ := exists_surjective_localizedQuotientModel_ker_eq_span (K := AddMonoidAlgebra κ Q) (AddMonoidAlgebra.single α 1) A1 ψ1 hψ1 hα1
    (Ideal.ofList (List.ofFn F)) c W h0 hcL hWF' v1 A2
  exact ⟨LocalizedQuotientModel (Ideal.ofList (List.ofFn F)) h0 (c * W * v1), inferInstance, inferInstance, inferInstance, inferInstance,
    θ, hθs, hθk, hθK⟩

end LocalizedQuotientPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
