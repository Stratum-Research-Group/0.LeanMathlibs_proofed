import Desingularization.SemistableReduction.StableCharts.SeparableCoordinateAdjoin
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace FieldRangeTransport
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LawPowerSeries
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

noncomputable def coordinateAeval (A : FormalFlow L) : MvPolynomial (Fin A.D) k →ₐ[k] L := MvPolynomial.aeval fun i => A.tt i

theorem comp_coordinateAeval (A : FormalFlow L) (ψ : L →ₐ[k] Ω) :
    (ψ : L →+* Ω).comp (coordinateAeval A).toRingHom = (MvPolynomial.aeval fun i => ψ (A.tt i)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [coordinateAeval]
  · intro i; simp [coordinateAeval]

theorem apply_eval_coordinateAeval (A : FormalFlow L) (ψ : L →ₐ[k] Ω) (P : Polynomial (MvPolynomial (Fin A.D) k)) :
    ψ ((P.map (coordinateAeval A).toRingHom).eval A.θ) = (P.map (MvPolynomial.aeval fun i => ψ (A.tt i)).toRingHom).eval (ψ A.θ) := by
  have h := apply_eval_map P (coordinateAeval A).toRingHom (ψ : L →+* Ω) A.θ
  rw [comp_coordinateAeval] at h
  exact h

theorem eval_coordinateAeval_mem_localSubalgebra (A : FormalFlow L) (P : Polynomial (MvPolynomial (Fin A.D) k)) :
    (((P.map (coordinateAeval A).toRingHom).eval A.θ : L) : Ω) ∈ A.Sg := by
  have hr : ∀ x, coordinateAeval A x ∈ axisRing A := by
    intro x
    have hx : coordinateAeval A x ∈ (coordinateAeval A).range := ⟨x, rfl⟩
    rw [coordinateAeval, MvPolynomial.aeval_range] at hx
    refine (Algebra.adjoin_le ?_ : Algebra.adjoin k (Set.range fun i => A.tt i) ≤ axisRing A) hx
    rintro _ ⟨i, rfl⟩
    exact A.tt_mem i
  have hθ : A.θ ∈ axisRing A := etaleGen_mem_localSubalgebra A
  show _ ∈ axisRing A
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hr _) (pow_mem hθ _)

theorem etalePoly_eval_etaleGen_eq_zero (A : FormalFlow L) : (A.G.map (coordinateAeval A).toRingHom).eval A.θ = 0 := by
  apply Subtype.val_injective
  have h := apply_eval_coordinateAeval A L.val A.G
  exact h.trans A.G_root

theorem norm_derivative_etalePoly_eval_eq_one (A : FormalFlow L) : ‖((((Polynomial.derivative A.G).map (coordinateAeval A).toRingHom).eval A.θ : L) : Ω)‖ = 1 := by
  have h1 := apply_eval_coordinateAeval A L.val (Polynomial.derivative A.G)
  have h := A.G_unit
  rw [Polynomial.derivative_map] at h
  change ‖L.val _‖ = 1
  rw [h1]
  exact h

noncomputable def transportToFieldRange (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) (hlaw : ‖Q A.lawc‖ ≤ 1) :
    FormalFlow Q.fieldRange where
  τ := transportedSeriesMap Q A.τ
  τ0 := constantCoeff_transportedSeriesMap Q A.τ A.τ0
  cap := A.cap
  cap_pos := A.cap_pos
  cap_lt := A.cap_lt
  Sg := localizationAtCenterSubalgebra (normValuation Ω) (axisRingImage Q A)
  Sg_aff := by
    obtain ⟨B, hB, hS⟩ := A.Sg_aff
    exact ⟨_, isAffineModel_map_comap Q A hQ hB hS, coe_centerSubalgebra_axisRingImage Q A hQ hB hS⟩
  Sg_co := fun f e hf => powerSeriesCoeff_mem_centerSubalgebra _ (constantCoeff_transportedSeriesMap Q A.τ A.τ0) (axisRingImage Q A) (axisRingImage_subset_fieldRange Q A)
    (fun y hy e => powerSeriesCoeff_mem_centerSubalgebra_axisRingImage Q A y hy e) f hf e
  D := A.D
  tt := fun i => equivFieldRange Q (A.tt i)
  tt_mem := fun i => le_centerSubalgebra _ ⟨A.tt i, A.tt_mem i, rfl⟩
  sepAlg := isSeparable_adjoin_coord_equivFieldRange Q A
  θ := equivFieldRange Q A.θ
  G := A.G
  G_monic := A.G_monic
  G_root := by
    have h := apply_eval_coordinateAeval A Q A.G
    rw [etalePoly_eval_etaleGen_eq_zero, map_zero] at h
    exact h.symm
  G_unit := by
    rw [Polynomial.derivative_map]
    have h := apply_eval_coordinateAeval A Q (Polynomial.derivative A.G)
    change ‖(Polynomial.map (MvPolynomial.aeval fun i => Q (A.tt i)).toRingHom (Polynomial.derivative A.G)).eval (Q A.θ)‖ = 1
    rw [← h]
    exact norm_apply_eq_one_of_mem_localSubalgebra Q A hQ (eval_coordinateAeval_mem_localSubalgebra A _) (norm_derivative_etalePoly_eval_eq_one A)
  Sg_std := by
    have hB : (A.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) ((Algebra.adjoin k (insert A.θ (Set.range A.tt))).map L.val) := by
      rw [AlgHom.map_adjoin, Set.image_insert_eq, ← Set.range_comp]; exact A.Sg_std
    rw [← centerSubalgebra_map_eq_centerSubalgebra_axisRingImage Q A hQ _ hB]
    show localizationSetAtCenter (normValuation Ω) _ = localizationSetAtCenter (normValuation Ω) _
    rw [AlgHom.map_adjoin, Set.image_insert_eq, ← Set.range_comp]; rfl
  poly := fun i => by
    obtain ⟨d, hd⟩ := A.poly i
    refine ⟨d, fun e he => ?_⟩
    rw [powerSeriesCoeff_transportedSeriesMap]
    have h0 : PowerSeries.coeff e (A.τ (A.tt i)) = 0 := Subtype.val_injective (hd e he)
    rw [h0, map_zero]
  lawc := equivFieldRange Q A.lawc
  law_le := hlaw
  toPowerSeries_lawConst := by rw [transportedSeriesMap_equivFieldRange, A.toPowerSeries_lawConst, PowerSeries.map_C]; rfl
  law := powerSeriesCoeff_transportedSeriesMap_coeff_eq_sum Q A

end FieldRangeTransport
end Desingularization.SemistableReduction.FormalFlows
