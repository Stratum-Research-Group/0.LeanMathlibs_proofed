import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.NewtonApproximation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.PolynomialOverChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartNotions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c}
  [IsAlgClosed Ω] {hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)}

theorem shiftedPoint_complementCoord {b : Ω} (hb : ‖b‖ < 1) : shiftedPoint C hS j b ⟨C.x0, C.x0_mem.1⟩ = C.x0 := by
  have hx : ∀ i, shiftedPoint C hS j b ⟨C.x i, (C.x_mem i).1⟩ = C.x i := fun i => by
    have := shiftedPoint_coord (hS := hS) (j := j) hb (Sum.inl i)
    simpa [shiftedCoord, ValuationChart.coord] using this
  have hπ : (⟨C.x0, C.x0_mem.1⟩ : C.R) * ∏ i, (⟨C.x i, (C.x_mem i).1⟩ : C.R) =
      algebraMap (groundValuationRing k (ValuationAtlases.normValuation Ω)) C.R ⟨C.π, C.pi_lt.le⟩ := Subtype.ext (by
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
    exact C.prod_eq)
  have h := congrArg (shiftedPoint C hS j b) hπ
  rw [map_mul, map_prod, AlgHom.commutes] at h
  simp only [hx] at h
  have h0 : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.valIndep.1 i
  exact mul_right_cancel₀ h0 (h.trans C.prod_eq.symm)

theorem shiftedPoint_adjoin_induction {T : Set Ω} {p : (Ω → Ω) → Prop} (hT : ∀ x ∈ T, ∃ h : x ∈ C.R, p fun b => shiftedPoint C hS j b ⟨x, h⟩)
    (hc : ∀ c ∈ C.R, p fun _ => c) (hadd : ∀ F G, p F → p G → p fun b => F b + G b)
    (hmul : ∀ (x y : C.R), (p fun b => shiftedPoint C hS j b x) → (p fun b => shiftedPoint C hS j b y) →
      p fun b => shiftedPoint C hS j b x * shiftedPoint C hS j b y)
    {x : Ω} (hx : x ∈ Algebra.adjoin (groundValuationRing k (ValuationAtlases.normValuation Ω)) T) : ∃ h : x ∈ C.R, p fun b => shiftedPoint C hS j b ⟨x, h⟩ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c =>
    refine ⟨C.R.algebraMap_mem c, ?_⟩
    have e : (⟨algebraMap (groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω c, C.R.algebraMap_mem c⟩ : C.R) =
      algebraMap (groundValuationRing k (ValuationAtlases.normValuation Ω)) C.R c := rfl
    simp only [e, AlgHom.commutes]
    exact hc _ (C.R.algebraMap_mem c)
  | add x y _ _ ihx ihy =>
    obtain ⟨hx, px⟩ := ihx
    obtain ⟨hy, py⟩ := ihy
    refine ⟨add_mem hx hy, ?_⟩
    have e : (⟨x + y, add_mem hx hy⟩ : C.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    simp only [e, map_add]
    exact hadd _ _ px py
  | mul x y _ _ ihx ihy =>
    obtain ⟨hx, px⟩ := ihx
    obtain ⟨hy, py⟩ := ihy
    refine ⟨mul_mem hx hy, ?_⟩
    have e : (⟨x * y, mul_mem hx hy⟩ : C.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    simp only [e, map_mul]
    exact hmul _ _ px py

theorem norm_shiftedPoint_sub_le_of_mem_baseAlgebra {b : Ω} (hb : ‖b‖ < 1) {c : Ω} (hc : c ∈ C.baseAlgebra) :
    ‖shiftedPoint C hS j b ⟨c, ValuationCharts.RootsNearChartPoints.baseAlgebra_le_ring C hc⟩ - c‖ ≤ ‖b‖ := by
  have key : ∃ h : c ∈ C.R, ‖shiftedPoint C hS j b ⟨c, h⟩ - c‖ ≤ ‖b‖ := by
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · exact ⟨C.x0_mem.1, by rw [shiftedPoint_complementCoord hb, sub_self, norm_zero]; exact norm_nonneg _⟩
      · exact ⟨coord_mem_ring C i, by rw [shiftedPoint_coord hb]; exact norm_shiftedCoord_sub_coord_le C j b i⟩
    | algebraMap c =>
      refine ⟨C.R.algebraMap_mem c, ?_⟩
      have e : (⟨algebraMap (groundValuationRing k (ValuationAtlases.normValuation Ω)) Ω c, C.R.algebraMap_mem c⟩ : C.R) =
        algebraMap (groundValuationRing k (ValuationAtlases.normValuation Ω)) C.R c := rfl
      rw [e, AlgHom.commutes, sub_self, norm_zero]; exact norm_nonneg _
    | add x y _ _ ihx ihy =>
      obtain ⟨hx, px⟩ := ihx
      obtain ⟨hy, py⟩ := ihy
      refine ⟨add_mem hx hy, ?_⟩
      have e : (⟨x + y, add_mem hx hy⟩ : C.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e, map_add, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le px py)
    | mul x y _ _ ihx ihy =>
      obtain ⟨hx, px⟩ := ihx
      obtain ⟨hy, py⟩ := ihy
      refine ⟨mul_mem hx hy, ?_⟩
      have e : (⟨x * y, mul_mem hx hy⟩ : C.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      have e2 : shiftedPoint C hS j b ⟨x, hx⟩ * shiftedPoint C hS j b ⟨y, hy⟩ - x * y =
          shiftedPoint C hS j b ⟨x, hx⟩ * (shiftedPoint C hS j b ⟨y, hy⟩ - y) + (shiftedPoint C hS j b ⟨x, hx⟩ - x) * y := by ring
      rw [e, map_mul, e2]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_shiftedPoint_le_one hb _)).trans py
      · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_ring C hy)).trans px
  exact key.2

theorem isUniformLimitOfPolynomials_shiftedPoint_of_mem_adjoin {s₀ : ℝ} (hs : s₀ < 1) {T : Set Ω}
    (hT : ∀ x ∈ T, ∃ h : x ∈ C.R, IsUniformLimitOfPolynomials C.R s₀ fun b => shiftedPoint C hS j b ⟨x, h⟩)
    {x : Ω} (hx : x ∈ Algebra.adjoin (groundValuationRing k (ValuationAtlases.normValuation Ω)) T) :
    ∃ h : x ∈ C.R, IsUniformLimitOfPolynomials C.R s₀ fun b => shiftedPoint C hS j b ⟨x, h⟩ :=
  shiftedPoint_adjoin_induction (p := IsUniformLimitOfPolynomials C.R s₀) hT (fun _ hc => approx_const hc) (fun _ _ hF hG => approx_add hF hG)
    (fun x _ hx hy => isUniformLimitOfPolynomials_mul (fun _ hf => norm_le_one_of_mem_ring C hf) hs.le hx hy fun _ hb => norm_shiftedPoint_le_one (hb.trans_lt hs) x) hx

theorem isUniformLimitOfPolynomials_shiftedPoint_complementCoord {s₀ : ℝ} (hs : s₀ < 1) : IsUniformLimitOfPolynomials C.R s₀ fun b => shiftedPoint C hS j b ⟨C.x0, C.x0_mem.1⟩ :=
  approx_congr (approx_const (R := C.R) (s₀ := s₀) C.x0_mem.1) fun _ hb => shiftedPoint_complementCoord (hb.trans_lt hs)

theorem isUniformLimitOfPolynomials_shiftedPoint_coord {s₀ : ℝ} (hs : s₀ < 1) (i : C.CoordinateIndex) : IsUniformLimitOfPolynomials C.R s₀ fun b => shiftedPoint C hS j b ⟨C.coord i, coord_mem_ring C i⟩ := by
  have h : IsUniformLimitOfPolynomials C.R s₀ fun b => shiftedCoord C j b i := by
    by_cases h : i = Sum.inr (Sum.inl j)
    · simpa [shiftedCoord, h] using approx_add (approx_const (R := C.R) (s₀ := s₀) (coord_mem_ring C i)) approx_id
    · simpa [shiftedCoord, h] using approx_const (R := C.R) (s₀ := s₀) (coord_mem_ring C i)
  exact approx_congr h fun _ hb => shiftedPoint_coord (hb.trans_lt hs) i

theorem isUniformLimitOfPolynomials_shiftedPoint_of_mem_baseAlgebra {s₀ : ℝ} (hs : s₀ < 1) {c : Ω} (hc : c ∈ C.baseAlgebra) :
    IsUniformLimitOfPolynomials C.R s₀ fun b => shiftedPoint C hS j b ⟨c, ValuationCharts.RootsNearChartPoints.baseAlgebra_le_ring C hc⟩ :=
  (isUniformLimitOfPolynomials_shiftedPoint_of_mem_adjoin (hS := hS) (j := j) hs (T := insert C.x0 (Set.range C.coord)) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨_, isUniformLimitOfPolynomials_shiftedPoint_complementCoord hs⟩
    · exact ⟨_, isUniformLimitOfPolynomials_shiftedPoint_coord hs i⟩) hc).2

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : ValuationChart (ValuationAtlases.normValuation Ω) K} {j : Fin C.c}

variable {θ : Ω} {G : Polynomial Ω}

theorem adjoin_coord_complementCoord_le_ring (hstd : C.IsStandardEtalePresentation θ G) :
    Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) (insert θ (insert C.x0 (Set.range C.coord))) ≤ C.R := fun f hf => by
  rw [hstd.2.2.2.2.2, ValuationCharts.RootsNearChartPoints.baseAlgebra_sup_adjoin_eq C θ]
  exact le_centerSubalgebra _ hf

theorem mem_ring_of_isStandardEtalePresentation (hstd : C.IsStandardEtalePresentation θ G) : θ ∈ C.R := ValuationCharts.RootsNearChartPoints.theta_mem_ring hstd

noncomputable abbrev shiftedPoly [IsAlgClosed Ω] (hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)) (j : Fin C.c) (hstd : C.IsStandardEtalePresentation θ G)
    (b : Ω) : Polynomial Ω :=
  (ValuationCharts.RootsNearChartPoints.polyOverChartRing hstd).map (shiftedPoint C hS j b).toRingHom

theorem coeff_mem_ring_of_isStandardEtalePresentation (hstd : C.IsStandardEtalePresentation θ G) (i : ℕ) : G.coeff i ∈ C.R := ValuationCharts.RootsNearChartPoints.baseAlgebra_le_ring C (hstd.2.1 i)

theorem eval_derivative_mem_ring (hstd : C.IsStandardEtalePresentation θ G) : (derivative G).eval θ ∈ C.R :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.eval_mem_of_coeff_mem (fun i => by
    rw [coeff_derivative]; exact C.R.mul_mem (coeff_mem_ring_of_isStandardEtalePresentation hstd _) (by exact_mod_cast natCast_mem C.R (i + 1)))
    (mem_ring_of_isStandardEtalePresentation hstd)

theorem inv_eval_derivative_mem_ring (hstd : C.IsStandardEtalePresentation θ G) : ((derivative G).eval θ)⁻¹ ∈ C.R := by
  have h := eval_derivative_mem_ring hstd
  rw [hstd.2.2.2.2.2] at h ⊢
  exact inv_mem_centerSubalgebra h hstd.2.2.2.2.1

theorem norm_eval_derivative_eq_one (hstd : C.IsStandardEtalePresentation θ G) : ‖(derivative G).eval θ‖ = 1 := normValuation_eq_one_iff.1 hstd.2.2.2.2.1

variable [IsAlgClosed Ω] {hS : ValuationCharts.ExistsUniquePointWithCoordinates k Ω (ValuationAtlases.normValuation Ω)}

theorem shiftedPoly_coeff (hstd : C.IsStandardEtalePresentation θ G) (b : Ω) (i : ℕ) :
    (shiftedPoly hS j hstd b).coeff i = shiftedPoint C hS j b ⟨G.coeff i, coeff_mem_ring_of_isStandardEtalePresentation hstd i⟩ := by
  rw [coeff_map]
  exact congrArg (shiftedPoint C hS j b) (Subtype.ext (ValuationCharts.RootsNearChartPoints.coeff_polyOverChartRing hstd i))

theorem norm_shiftedPoly_coeff_le_one (hstd : C.IsStandardEtalePresentation θ G) {b : Ω} (hb : ‖b‖ < 1) (i : ℕ) :
    ‖(shiftedPoly hS j hstd b).coeff i‖ ≤ 1 := by
  rw [shiftedPoly_coeff]; exact norm_shiftedPoint_le_one hb _

theorem shiftedPoly_coeffsClose (hstd : C.IsStandardEtalePresentation θ G) {b : Ω} (hb : ‖b‖ < 1) :
    CoeffsClose (shiftedPoly hS j hstd b) G ‖b‖ := fun i => by
  rw [shiftedPoly_coeff]; exact norm_shiftedPoint_sub_le_of_mem_baseAlgebra hb (hstd.2.1 i)

theorem shiftedPoly_eval_shiftedPoint_eq_zero (hstd : C.IsStandardEtalePresentation θ G) (b : Ω) :
    (shiftedPoly hS j hstd b).eval (shiftedPoint C hS j b ⟨θ, mem_ring_of_isStandardEtalePresentation hstd⟩) = 0 := by
  have h := ValuationCharts.RootsNearChartPoints.ringHom_eval_eq_eval_map (shiftedPoint C hS j b).toRingHom (ValuationCharts.RootsNearChartPoints.polyOverChartRing hstd) (ValuationCharts.RootsNearChartPoints.thetaInChartRing hstd)
  rw [ValuationCharts.RootsNearChartPoints.polyOverChartRing_eval_thetaInChartRing_eq_zero hstd, map_zero] at h
  exact h.symm

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
