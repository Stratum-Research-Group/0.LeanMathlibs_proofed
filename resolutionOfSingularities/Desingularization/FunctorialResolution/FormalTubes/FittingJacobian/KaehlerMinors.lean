import Desingularization.FunctorialResolution.FormalTubes.FittingJacobian.DerivativeRows
universe u

open Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.FormalTubes.FittingJacobian

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B}
  {A : Type u} [CommRing A] [Algebra k A] (E : EtaleCoordinateChart F A)

theorem relation_iff_mem_span_derivativeRows [Algebra k[X] B] (hX : ∀ p : k[X], algebraMap k[X] B p = aeval F.parameter p) (N : ℕ)
    (t : Fin E.numCoords → TruncatedRing F N) :
    (∑ i, t i • coordinateDifferential E N i = 0) ↔ t ∈ Submodule.span (TruncatedRing F N) (derivativeRows E N) := by
  refine ⟨relation_mem_span_derivativeRows E hX N t, fun ht => ?_⟩
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact derivativeVector_relation E hX N hg
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx, smul_zero]

theorem rowMinorsIdeal_derivativeRows_eq_map (N : ℕ) :
    rowMinorsIdeal (fun t => t ∈ derivativeRows E N) E.codim = (Ideal.span (E.jacobianDets N)).map (truncationHom E N) := by
  have hdet : ∀ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords),
      truncationHom E N (E.jacobianDet g J) =
        (Matrix.of fun a b => derivativeVector E N (g a) (J b)).det := by
    intro g J
    rw [EtaleCoordinateChart.jacobianDet, RingHom.map_det]
    congr 1
  unfold rowMinorsIdeal
  rw [Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨r, c, hr, rfl⟩
    choose g hg hgr using hr
    refine ⟨E.jacobianDet g c, ⟨g, hg, c, rfl⟩, ?_⟩
    rw [hdet]
    simp only [hgr]
  · rintro ⟨y, ⟨g, hg, J, rfl⟩, rfl⟩
    exact ⟨fun a => derivativeVector E N (g a), J, fun a => ⟨g a, hg a, rfl⟩, hdet g J⟩

end FittingJacobian

open FittingJacobian in
theorem fittingIdeal_kaehler_eq_jacobian_minors_mod_pow : FittingIdealEqJacobian.{u} := by
  intro k B A _ _ _ _ _ F E N
  letI := polynomialAlgebraOf (k := k) F.parameter
  have hX : ∀ p : k[X], algebraMap k[X] B p = aeval F.parameter p := fun _ => rfl
  haveI : Algebra.FiniteType k[X] B := F.finiteType
  have hbase : fittingIdeal (TruncatedRing F N) (TruncatedRing F N ⊗[B] KaehlerDifferential k[X] B)
      F.relativeDimension =
        (fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension).map
          (algebraMap B (TruncatedRing F N)) :=
    fittingIdeal_baseChange B (TruncatedRing F N) (KaehlerDifferential k[X] B) F.relativeDimension inferInstance
  have hgen : fittingIdeal (TruncatedRing F N) (TruncatedRing F N ⊗[B] KaehlerDifferential k[X] B)
      F.relativeDimension = minorsIdeal F.relativeDimension E.numCoords (coordinateDifferential E N) :=
    fittingIdeal_eq_minorsIdeal_of_span_eq_top _ _ F.relativeDimension E.numCoords _
      (span_coordinateDifferential_eq_top E hX N)
  have hmin : minorsIdeal (R := TruncatedRing F N) F.relativeDimension E.numCoords (coordinateDifferential E N) =
      (Ideal.span (E.jacobianDets N)).map (truncationHom E N) := by
    rw [minorsIdeal_eq_rowMinorsIdeal, ← rowMinorsIdeal_derivativeRows_eq_map]
    simp_rw [relation_iff_mem_span_derivativeRows E hX N]
    exact le_antisymm (rowMinorsIdeal_span_le _) (rowMinorsIdeal_mono fun t ht => Submodule.subset_span ht)
  have key : ∀ I : Ideal B, I ⊔ Ideal.span {F.parameter ^ N} =
      (I.map (Ideal.Quotient.mk (Ideal.span {F.parameter ^ N}))).comap
        (Ideal.Quotient.mk (Ideal.span {F.parameter ^ N})) := by
    intro I
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
  rw [key, key]
  congr 1
  have h1 : (fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension).map
      (Ideal.Quotient.mk (Ideal.span {F.parameter ^ N})) =
        (Ideal.span (E.jacobianDets N)).map (truncationHom E N) := by
    rw [← hmin, ← hgen, hbase]
    rfl
  rw [h1, truncationHom, ← Ideal.map_map]
  rfl

end Desingularization.FunctorialResolution.FormalTubes
