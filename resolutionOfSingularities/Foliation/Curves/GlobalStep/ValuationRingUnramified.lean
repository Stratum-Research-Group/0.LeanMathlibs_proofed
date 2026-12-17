import Foliation.Curves.GlobalStep.ValuationRingIntegralClosure

namespace Foliation.Curves.GlobalStep
open Polynomial IsLocalRing

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace DivisorialValuationCoordinates

variable (D : DivisorialValuationCoordinates k K)

instance algebraCoordinateValuationRingValuationSubalgebra : Algebra D.coordinateValuationRing D.valuationSubalgebra := (Subalgebra.inclusion D.coordinateValuationRing_le_valuationSubalgebra).toRingHom.toAlgebra

theorem coe_algebraMap_coordinateValuationRing_valuationSubalgebra (a : D.coordinateValuationRing) : ((algebraMap D.coordinateValuationRing D.valuationSubalgebra a : D.valuationSubalgebra) : K) = a := rfl

instance instIsScalarTowerCoordinateValuationRingValuationSubalgebra : IsScalarTower D.coordinateValuationRing D.valuationSubalgebra K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance instIsLocalHomCoordinateValuationRingValuationSubalgebra : IsLocalHom (algebraMap D.coordinateValuationRing D.valuationSubalgebra) where
  map_nonunit a ha := by
    rw [valSubalgebra_isUnit_iff_val_eq_zero D.μ ⊤ D.valuationSubalgebra D.mem_valuationSubalgebra_iff_mem_top] at ha
    exact (valSubalgebra_isUnit_iff_val_eq_zero D.μ D.coordinateField D.coordinateValuationRing D.mem_coordinateValuationRing a).mpr ha

theorem map_maximalIdeal_coordinateValuationRing : Ideal.map (algebraMap D.coordinateValuationRing D.valuationSubalgebra) (maximalIdeal D.coordinateValuationRing) = maximalIdeal D.valuationSubalgebra := by
  rw [valSubalgebra_maximalIdeal_eq_span_uniformizer D.μ D.s D.val_s_eq_one D.coordinateField D.s_mem_coordinateField D.coordinateValuationRing D.mem_coordinateValuationRing,
    valSubalgebra_maximalIdeal_eq_span_uniformizer D.μ D.s D.val_s_eq_one ⊤ IntermediateField.mem_top D.valuationSubalgebra D.mem_valuationSubalgebra_iff_mem_top, Ideal.map_span,
    Set.image_singleton]
  rfl

variable [CharZero k] [FiniteDimensional D.coordinateField K]

instance essFiniteType_valuationSubalgebra : Algebra.EssFiniteType D.coordinateValuationRing D.valuationSubalgebra := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := D.coordinateValuationRing) (M := D.valuationRingIntegralClosure)
  classical
  let σ : Finset D.valuationSubalgebra := S.image (fun b : D.valuationRingIntegralClosure => (⟨(b : K), D.val_nonneg_of_mem_valuationRingIntegralClosure b⟩ : D.valuationSubalgebra))
  have hmem : ∀ b : D.valuationRingIntegralClosure, (⟨(b : K), D.val_nonneg_of_mem_valuationRingIntegralClosure b⟩ : D.valuationSubalgebra) ∈ Algebra.adjoin D.coordinateValuationRing (σ : Set D.valuationSubalgebra) := by
    intro b
    have hb : b ∈ Submodule.span D.coordinateValuationRing (S : Set D.valuationRingIntegralClosure) := hS ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb =>
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
    | zero =>
      convert (Algebra.adjoin D.coordinateValuationRing (σ : Set D.valuationSubalgebra)).zero_mem using 1
    | add a b _ _ ha hb =>
      convert add_mem ha hb using 1
    | smul r b _ hb =>
      convert (Algebra.adjoin D.coordinateValuationRing (σ : Set D.valuationSubalgebra)).smul_mem hb r using 1
      exact Subtype.ext rfl
  rw [Algebra.essFiniteType_iff]
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨b, c, hc, hx⟩ := D.exists_div_valuationRingIntegralClosure_of_val_nonneg x x.2
  refine ⟨⟨c, D.val_nonneg_of_mem_valuationRingIntegralClosure c⟩, hmem c, (valSubalgebra_isUnit_iff_val_eq_zero D.μ ⊤ D.valuationSubalgebra D.mem_valuationSubalgebra_iff_mem_top _).mpr hc, ?_⟩
  convert hmem b using 1
  apply Subtype.ext
  show (x : K) * c = b
  rw [hx, div_mul_cancel₀ _ (D.ne_zero_of_val_eq_zero hc)]

instance instCharZeroResidueFieldCoordinateValuationRing : CharZero (ResidueField D.coordinateValuationRing) :=
  charZero_of_injective_algebraMap (algebraMap k (ResidueField D.coordinateValuationRing)).injective

instance isAlgebraic_residueField_valuationSubalgebra : Algebra.IsAlgebraic (ResidueField D.coordinateValuationRing) (ResidueField D.valuationSubalgebra) := by
  constructor
  intro r
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  have halg : IsAlgebraic D.coordinateField (x : K) := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨p, hp0, hp⟩ := halg
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image p.support (fun i => D.μ (p.coeff i : K))
    (Polynomial.support_nonempty.mpr hp0)
  set c := p.coeff i0 with hcdef
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.mp hi0
  have hcK : (c : K) ≠ 0 := fun h => hc0 (Subtype.ext h)
  obtain ⟨γ, hγ⟩ := val_exists_intCast_of_ne_zero D.μ _ hcK
  set q := C c⁻¹ * p with hqdef
  have hqc : ∀ i, 0 ≤ D.μ ((q.coeff i : D.coordinateField) : K) := by
    intro i
    rw [hqdef, coeff_C_mul, IntermediateField.coe_mul, IntermediateField.coe_inv, D.μ.map_mul,
      D.μ.map_inv, hγ]
    by_cases hi : i ∈ p.support
    · have := hmin i hi
      rw [hγ] at this
      obtain ⟨δ, hδ⟩ := val_exists_intCast_of_ne_zero D.μ _ (fun h => (Polynomial.mem_support_iff.mp hi) (Subtype.ext h))
      rw [hδ] at this ⊢
      have : γ ≤ δ := by exact_mod_cast this
      have h2 : (0 : ℤ) ≤ -γ + δ := by omega
      exact_mod_cast h2
    · rw [Polynomial.notMem_support_iff.mp hi]; simp
  have hlift : q ∈ Polynomial.lifts (algebraMap D.coordinateValuationRing D.coordinateField) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, D.mem_coordinateValuationRing_of_mem _ (q.coeff i).2 (hqc i)⟩, rfl⟩
  obtain ⟨q', hq'⟩ := hlift
  have hq1 : q.coeff i0 = 1 := by rw [hqdef, coeff_C_mul, ← hcdef, inv_mul_cancel₀ hc0]
  rw [Polynomial.coe_mapRingHom] at hq'
  have hq'1 : q'.coeff i0 = 1 := by
    have h := congrArg (fun f => f.coeff i0) hq'
    simp only [coeff_map, hq1] at h
    exact Subtype.ext (congrArg (fun w : D.coordinateField => (w : K)) h)
  refine ⟨q'.map (residue D.coordinateValuationRing), ?_, ?_⟩
  · intro h
    have := congrArg (fun f => f.coeff i0) h
    simp only [coeff_map, hq'1, _root_.map_one, coeff_zero] at this
    exact one_ne_zero this
  · have hzero : q'.eval₂ (algebraMap D.coordinateValuationRing D.valuationSubalgebra) x = 0 := by
      apply Subtype.val_injective
      have e1 := Polynomial.hom_eval₂ q' (algebraMap D.coordinateValuationRing D.valuationSubalgebra) D.valuationSubalgebra.val.toRingHom x
      have e2 : (D.valuationSubalgebra.val.toRingHom).comp (algebraMap D.coordinateValuationRing D.valuationSubalgebra) =
          (algebraMap D.coordinateField K).comp (algebraMap D.coordinateValuationRing D.coordinateField) := RingHom.ext fun _ => rfl
      change D.valuationSubalgebra.val.toRingHom (q'.eval₂ (algebraMap D.coordinateValuationRing D.valuationSubalgebra) x) = 0
      rw [e1, e2, ← Polynomial.eval₂_map, hq']
      change aeval (x : K) q = 0
      rw [hqdef, _root_.map_mul, hp, mul_zero]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e3 : (algebraMap (ResidueField D.coordinateValuationRing) (ResidueField D.valuationSubalgebra)).comp (residue D.coordinateValuationRing) =
        (residue D.valuationSubalgebra).comp (algebraMap D.coordinateValuationRing D.valuationSubalgebra) := RingHom.ext fun a => rfl
    rw [e3, ← Polynomial.hom_eval₂, hzero, _root_.map_zero]

instance instIsSeparableResidueFieldValuationSubalgebra : Algebra.IsSeparable (ResidueField D.coordinateValuationRing) (ResidueField D.valuationSubalgebra) :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

instance formallyUnramified_valuationSubalgebra : Algebra.FormallyUnramified D.coordinateValuationRing D.valuationSubalgebra :=
  Algebra.FormallyUnramified.of_map_maximalIdeal D.map_maximalIdeal_coordinateValuationRing

end DivisorialValuationCoordinates

end Foliation.Curves.GlobalStep
