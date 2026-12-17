import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.ResidueFunction
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K')

theorem eq_of_forall_toExtensionField_eq {F : Type*} [CommRing F] (e e' : laurentSubalgebra (k := k) c v →+* F)
    (hup : ∀ a (hs : toExtensionField (K' := K') c a ∈ laurentSubalgebra (k := k) c v), e ⟨_, hs⟩ = e' ⟨_, hs⟩) (b : K')
    (hb : b ∈ Algebra.adjoin k (Set.range (toExtensionField (K' := K') c) ∪ {(toExtensionField (K' := K') c (boundaryMonomial c))⁻¹})) :
    e ⟨b, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v hb⟩ = e' ⟨b, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v hb⟩ := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | hx
    · exact hup a _
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      set x := toExtensionField (K' := K') c (boundaryMonomial c)
      have hx : x ∈ laurentSubalgebra (k := k) c v := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨boundaryMonomial c, rfl⟩)))
      have hxi : x⁻¹ ∈ laurentSubalgebra (k := k) c v := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr rfl)))
      by_cases hx0 : x = 0
      · have h0 : (⟨x⁻¹, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v (Algebra.subset_adjoin (Or.inr rfl))⟩ : laurentSubalgebra (k := k) c v) = 0 :=
          Subtype.ext (by simp [hx0])
        rw [h0, map_zero, map_zero]
      · have hm : (⟨x, hx⟩ : laurentSubalgebra (k := k) c v) * ⟨x⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
        have h1 := congrArg e hm
        have h2 := congrArg e' hm
        rw [map_mul, map_one] at h1 h2
        rw [show (⟨x⁻¹, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v (Algebra.subset_adjoin (Or.inr rfl))⟩ : laurentSubalgebra (k := k) c v) = ⟨x⁻¹, hxi⟩ from rfl]
        rw [hup (boundaryMonomial c) hx] at h1
        exact left_inv_eq_right_inv (by rw [mul_comm]; exact h1) h2
  | algebraMap r =>
    have hs : toExtensionField (K' := K') c (algebraMap k c.A r) ∈ laurentSubalgebra (k := k) c v :=
      Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩)))
    have h1 : (⟨algebraMap k K' r, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v (Subalgebra.algebraMap_mem _ r)⟩ : laurentSubalgebra (k := k) c v) = ⟨_, hs⟩ :=
      Subtype.ext (by simp only [toExtensionField]; exact IsScalarTower.algebraMap_apply k K K' r)
    rw [h1]; exact hup _ hs
  | add x y hx hy ihx ihy =>
    have h1 : (⟨x + y, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v (Subalgebra.add_mem _ hx hy)⟩ : laurentSubalgebra (k := k) c v) =
        ⟨x, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v hx⟩ + ⟨y, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v hy⟩ := rfl
    rw [h1, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have h1 : (⟨x * y, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v (Subalgebra.mul_mem _ hx hy)⟩ : laurentSubalgebra (k := k) c v) =
        ⟨x, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v hx⟩ * ⟨y, chartSubalgebraAwayMonomial_le_laurentSubalgebra c v hy⟩ := rfl
    rw [h1, map_mul, map_mul, ihx, ihy]

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}
variable {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}
  (S : PolydiscData V F₀ N X' P)
  {E : K' → LaurentPowerSeries p O S.c.n l} (hE : IsLaurentRepresentation S E) (hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v)
  (hEvS : ∀ q : PolydiscPoint p O S.c.n l, IsOpenUnitBallPoint V q.1 q.2.1 → ∀ ξ : WittVector p O, IsDistinguished V ξ →
    q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
    ∃ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e)
  (hd0 : IsDistinguished V ((constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h)))
include hE hEvS hd0

theorem exists_isEvalAt_evalLaurent (γ : Fin l → Oˣ) : ∃ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ((constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h)),
    IsEvalAt V S.c S.J S.vb X'.v (centerTorusPoint S.c.n γ) _ e ∧ ∀ a (ha : a ∈ S.chartRing),
      e ⟨a, hRaL ha⟩ = algebraMap (UntiltRing V ((constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h))) (UntiltField V ((constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h)))
        (Ideal.Quotient.mk _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.evalLaurent (E a) (centerTorusPoint S.c.n γ))) := by
  obtain ⟨e, he⟩ := hEvS (centerTorusPoint S.c.n γ) (isOpenUnitBallPoint_constantCoeffAlgHom V _) _ hd0 (Ideal.mem_span_singleton_self _)
  exact ⟨e, he, fun a ha => hE a ha (hRaL ha) _ (isOpenUnitBallPoint_constantCoeffAlgHom V _) _ hd0 (Ideal.mem_span_singleton_self _)
    e he⟩

theorem residueFunction_residueUnits (γ : Fin l → Oˣ) (a : K') :
    residueFunction V E a (residueUnits V γ) = wittResidue V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.evalLaurent (E a) (centerTorusPoint S.c.n γ)) :=
  (wittResidue_evalLaurent_eq_residueFunction V E a (centerTorusPoint S.c.n γ) (isOpenUnitBallPoint_constantCoeffAlgHom V _)).symm

omit hE hEvS hd0 in
theorem residueFunction_eq_wittResidue_liftResidueUnit (t : Fin l → (ResidueField V)ˣ) (a : K') :
    residueFunction V E a t = wittResidue V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.evalLaurent (E a) (centerTorusPoint S.c.n (fun i => liftResidueUnit V (t i)))) := by
  rw [wittResidue_evalLaurent_eq_residueFunction V E a (centerTorusPoint S.c.n (fun i => liftResidueUnit V (t i))) (isOpenUnitBallPoint_constantCoeffAlgHom V _)]
  show residueFunction V E a t = residueFunction V E a (residueUnits V (fun i => liftResidueUnit V (t i)))
  rw [residueUnits_liftResidueUnit]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
