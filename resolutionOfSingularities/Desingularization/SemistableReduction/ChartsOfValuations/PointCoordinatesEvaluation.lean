import Desingularization.SemistableReduction.ChartsOfValuations.PointCoordinatesRoot
open Polynomial Desingularization.SemistableReduction.LocalMonomialization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {C : MonomialChart w K} {θ : Ω} {G : (MvPolynomial C.CoordinateIndex k)[X]}
  {F : Type u} [Field F] [Algebra k F]

variable (C θ) in
abbrev adjoinThetaCoords : Subalgebra k Ω := Algebra.adjoin k (insert θ (Set.range C.coordinates))

variable (C θ) in
def coordsInAdjoin (i : C.CoordinateIndex) : adjoinThetaCoords C θ := ⟨C.coordinates i, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

variable (C θ) in
def thetaInAdjoin : adjoinThetaCoords C θ := ⟨θ, Algebra.subset_adjoin (Set.mem_insert _ _)⟩

variable (C θ) in
noncomputable def evalAdjoinHom : (MvPolynomial C.CoordinateIndex k)[X] →+* adjoinThetaCoords C θ :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval (coordsInAdjoin C θ)).toRingHom (thetaInAdjoin C θ)

theorem coe_evalAdjoinHom_apply (p : (MvPolynomial C.CoordinateIndex k)[X]) :
    ((evalAdjoinHom C θ p : adjoinThetaCoords C θ) : Ω) = (p.map (MvPolynomial.aeval C.coordinates).toRingHom).eval θ := by
  have e : (adjoinThetaCoords C θ).val.toRingHom.comp (MvPolynomial.aeval (R := k) (coordsInAdjoin C θ)).toRingHom =
      (MvPolynomial.aeval (R := k) C.coordinates).toRingHom := by
    refine RingHom.ext fun q => ?_
    change (adjoinThetaCoords C θ).val (MvPolynomial.aeval (coordsInAdjoin C θ) q) = MvPolynomial.aeval C.coordinates q
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  change (adjoinThetaCoords C θ).val.toRingHom (p.eval₂ _ (thetaInAdjoin C θ)) = _
  rw [hom_eval₂, e, eval_map]; rfl

theorem evalAdjoinHom_surjective : Function.Surjective (evalAdjoinHom C θ) := by
  rintro ⟨s, hs⟩
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · exact ⟨X, Subtype.ext (by rw [coe_evalAdjoinHom_apply]; simp)⟩
    · exact ⟨Polynomial.C (MvPolynomial.X i), Subtype.ext (by rw [coe_evalAdjoinHom_apply]; simp)⟩
  | algebraMap r =>
    exact ⟨Polynomial.C (MvPolynomial.C r), Subtype.ext (by rw [coe_evalAdjoinHom_apply]; simp)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨p, hp⟩ := ihx
    obtain ⟨q, hq⟩ := ihy
    exact ⟨p + q, by rw [map_add, hp, hq]; rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨p, hp⟩ := ihx
    obtain ⟨q, hq⟩ := ihy
    exact ⟨p * q, by rw [map_mul, hp, hq]; rfl⟩

theorem adjoinThetaCoords_le_localRing (h : C.IsStandardEtale θ G) : adjoinThetaCoords C θ ≤ C.R := by
  rw [h.2.2.2.2]; exact le_localizationAtCenterSubalgebra _

variable (v : Valuation F ℝ≥0) (P : C.R →ₐ[k] F) (T : C.CoordinateIndex → F) (Θ : F)

variable (C θ) in
noncomputable def evalHom : (MvPolynomial C.CoordinateIndex k)[X] →+* F :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval T).toRingHom Θ

theorem evalHom_apply (p : (MvPolynomial C.CoordinateIndex k)[X]) :
    evalHom C T Θ p = (p.map (MvPolynomial.aeval T).toRingHom).eval Θ := by
  rw [eval_map]; rfl

theorem ker_evalAdjoinHom_le_ker_evalHom (hind : AlgebraicIndependent k C.coordinates) (h : C.IsStandardEtale θ G)
    (hΘ : (G.map (MvPolynomial.aeval T).toRingHom).eval Θ = 0) :
    RingHom.ker (evalAdjoinHom C θ) ≤ RingHom.ker (evalHom C T Θ) := by
  intro p hp
  rw [RingHom.mem_ker] at hp ⊢
  have hp' : (p.map (MvPolynomial.aeval C.coordinates).toRingHom).eval θ = 0 := by
    rw [← coe_evalAdjoinHom_apply, hp]; rfl
  obtain ⟨q, rfl⟩ := dvd_of_eval_map_eq_zero hind h.2.1 h.1 h.2.2.1 hp'
  rw [map_mul, evalHom_apply T Θ G, hΘ, zero_mul]

theorem exists_algHom_coordsInChart_thetaInChart_eq (hind : AlgebraicIndependent k C.coordinates) (h : C.IsStandardEtale θ G) (hP1 : ∀ f, v (P f) ≤ 1)
    (hT : ∀ i, v (T i - P (coordsInChart C i)) < 1)
    (hΘ : (G.map (MvPolynomial.aeval T).toRingHom).eval Θ = 0) (hΘP : v (Θ - P (thetaInChart h)) < 1) :
    ∃ Q : C.R →ₐ[k] F, (∀ i, Q (coordsInChart C i) = T i) ∧ Q (thetaInChart h) = Θ := by
  have hk := valuation_algebraMap_le_one v P hP1
  let QS0 : adjoinThetaCoords C θ →+* F := (evalAdjoinHom C θ).liftOfSurjective evalAdjoinHom_surjective ⟨evalHom C T Θ, ker_evalAdjoinHom_le_ker_evalHom T Θ hind h hΘ⟩
  have hQS0 : ∀ p, QS0 (evalAdjoinHom C θ p) = evalHom C T Θ p := fun p =>
    (evalAdjoinHom C θ).liftOfSurjective_comp_apply evalAdjoinHom_surjective _ p
  have hcomm : ∀ c : k, QS0 (algebraMap k (adjoinThetaCoords C θ) c) = algebraMap k F c := fun c => by
    have e : algebraMap k (adjoinThetaCoords C θ) c = evalAdjoinHom C θ (Polynomial.C (MvPolynomial.C c)) :=
      Subtype.ext (by rw [coe_evalAdjoinHom_apply]; simp)
    rw [e, hQS0, evalHom_apply]; simp
  let QS : adjoinThetaCoords C θ →ₐ[k] F := { toRingHom := QS0, commutes' := hcomm }
  have hQt : ∀ i, QS (coordsInAdjoin C θ i) = T i := fun i => by
    have e : coordsInAdjoin C θ i = evalAdjoinHom C θ (Polynomial.C (MvPolynomial.X i)) :=
      Subtype.ext (by rw [coe_evalAdjoinHom_apply]; simp [coordsInAdjoin])
    change QS0 _ = _
    rw [e, hQS0, evalHom_apply]; simp
  have hQθ : QS (thetaInAdjoin C θ) = Θ := by
    have e : thetaInAdjoin C θ = evalAdjoinHom C θ X := Subtype.ext (by rw [coe_evalAdjoinHom_apply]; simp [thetaInAdjoin])
    change QS0 _ = _
    rw [e, hQS0, evalHom_apply]; simp
  let ψ : adjoinThetaCoords C θ →ₐ[k] F := P.comp (Subalgebra.inclusion (adjoinThetaCoords_le_localRing h))
  have hT1 : ∀ i, v (T i) ≤ 1 := fun i => by
    have e : T i = P (coordsInChart C i) + (T i - P (coordsInChart C i)) := by ring
    rw [e]; exact (v.map_add _ _).trans (max_le (hP1 _) (hT i).le)
  have hΘ1 : v Θ ≤ 1 := by
    have e : Θ = P (thetaInChart h) + (Θ - P (thetaInChart h)) := by ring
    rw [e]; exact (v.map_add _ _).trans (max_le (hP1 _) hΘP.le)
  have hgen := forall_mem_adjoin_sub_lt v QS ψ hk 1 one_pos (insert (thetaInAdjoin C θ) (Set.range (coordsInAdjoin C θ))) (by
    rintro _ (rfl | ⟨j, rfl⟩)
    · rw [hQθ]; exact ⟨hΘ1, hP1 _, hΘP⟩
    · rw [hQt]; exact ⟨hT1 j, hP1 _, hT j⟩)
  have hcl : ∀ s : adjoinThetaCoords C θ, v (QS s) ≤ 1 ∧ v (ψ s) ≤ 1 ∧ v (QS s - ψ s) < 1 := by
    intro s
    have e : insert θ (Set.range C.coordinates) = (adjoinThetaCoords C θ).val '' (insert (thetaInAdjoin C θ) (Set.range (coordsInAdjoin C θ))) := by
      rw [Set.image_insert_eq, ← Set.range_comp]; rfl
    have hs := s.2
    change (s : Ω) ∈ Algebra.adjoin k (insert θ (Set.range C.coordinates)) at hs
    rw [e, Algebra.adjoin_image] at hs
    obtain ⟨s', hs', hss⟩ := hs
    have : s' = s := Subtype.ext hss
    rw [← this]; exact hgen s' hs'
  have hu : ∀ s : adjoinThetaCoords C θ, w (s : Ω) = 1 → QS s ≠ 0 := fun s hs h0 => by
    have h1 : v (ψ s) = 1 := valuation_map_eq_one_of_eq_one v P hP1 _ hs
    have := (hcl s).2.2
    rw [h0, zero_sub, v.map_neg, h1] at this
    exact lt_irrefl _ this
  let _ : Algebra (adjoinThetaCoords C θ) C.R := (Subalgebra.inclusion (adjoinThetaCoords_le_localRing h)).toRingHom.toAlgebra
  let M : Submonoid (adjoinThetaCoords C θ) :=
    { carrier := {h | w (h : Ω) = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul, map_mul] at ha hb ⊢
        rw [ha, hb, one_mul]
      one_mem' := by simp }
  have hR : (C.R : Set Ω) = localizationAtCenterSubalgebra w (adjoinThetaCoords C θ) := by rw [h.2.2.2.2]
  have : IsLocalization M C.R := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · have hy : w ((y : adjoinThetaCoords C θ) : Ω) = 1 := y.2
      have h0 : ((y : adjoinThetaCoords C θ) : Ω) ≠ 0 := by intro h'; rw [h'] at hy; simp at hy
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : adjoinThetaCoords C θ) : Ω)⁻¹, C.inv_mem (adjoinThetaCoords_le_localRing h (y : adjoinThetaCoords C θ).2) hy⟩, ?_⟩
      apply Subtype.ext
      change ((y : adjoinThetaCoords C θ) : Ω) * ((y : adjoinThetaCoords C θ) : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · have hz : (z : Ω) ∈ localizationAtCenterSubalgebra w (adjoinThetaCoords C θ) := by rw [← SetLike.mem_coe, ← hR]; exact z.2
      obtain ⟨g, hg, h', hh, hh1, hz'⟩ := mem_localizationAtCenterSubalgebra.1 hz
      have h0 : h' ≠ 0 := by intro h''; rw [h''] at hh1; simp at hh1
      refine ⟨(⟨g, hg⟩, ⟨⟨h', hh⟩, hh1⟩), Subtype.ext ?_⟩
      change (z : Ω) * h' = g
      rw [hz', div_mul_cancel₀ _ h0]
    · have hxy' : ((algebraMap (adjoinThetaCoords C θ) C.R x : C.R) : Ω) = algebraMap (adjoinThetaCoords C θ) C.R y :=
        congrArg Subtype.val hxy
      have hxy'' : x = y := Subtype.ext hxy'
      rw [hxy'']
  have hunit : ∀ y : M, IsUnit ((QS : adjoinThetaCoords C θ →+* F) (y : adjoinThetaCoords C θ)) := fun y =>
    isUnit_iff_ne_zero.2 (hu _ y.2)
  let Q0 : C.R →+* F := IsLocalization.lift (M := M) (S := C.R) hunit
  have hQ0 : ∀ s : adjoinThetaCoords C θ, Q0 (Subalgebra.inclusion (adjoinThetaCoords_le_localRing h) s) = QS s := fun s =>
    IsLocalization.lift_eq hunit s
  refine ⟨{ toRingHom := Q0, commutes' := fun c => ?_ }, fun i => ?_, ?_⟩
  · have e : algebraMap k C.R c = Subalgebra.inclusion (adjoinThetaCoords_le_localRing h) (algebraMap k (adjoinThetaCoords C θ) c) :=
      Subtype.ext rfl
    change Q0 (algebraMap k C.R c) = _
    rw [e, hQ0, AlgHom.commutes]
  · change Q0 (coordsInChart C i) = T i
    rw [show coordsInChart C i = Subalgebra.inclusion (adjoinThetaCoords_le_localRing h) (coordsInAdjoin C θ i) from Subtype.ext rfl, hQ0, hQt]
  · change Q0 (thetaInChart h) = Θ
    rw [show thetaInChart h = Subalgebra.inclusion (adjoinThetaCoords_le_localRing h) (thetaInAdjoin C θ) from Subtype.ext rfl, hQ0, hQθ]

end Desingularization.SemistableReduction.Charts.ChartPolynomialRoot
