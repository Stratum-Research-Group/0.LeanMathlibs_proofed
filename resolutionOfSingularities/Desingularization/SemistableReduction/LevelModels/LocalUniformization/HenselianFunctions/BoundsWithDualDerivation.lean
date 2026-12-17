import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HahnGroundTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoprimeFactorOfSimpleRoot
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitMultipleWithBoundedCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaurentMonomialDecomposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CloseSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.JacobianDeterminantMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.LogJacobian
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition

namespace DerivationBounds
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def BoundedWithDerivation (C : ValuationChart w K) (D : Derivation k K Ω) (M : ℝ≥0) (z : Ω) : Prop :=
  z ∈ C.R ∧ w z ≤ M ∧ ∀ f : K, (f : Ω) = z → w (D f) ≤ M

theorem BoundedWithDerivation.zero (C : ValuationChart w K) (D : Derivation k K Ω) (M : ℝ≥0) : BoundedWithDerivation C D M 0 :=
  ⟨zero_mem _, by simp, fun f hf => by
    have : f = 0 := Subtype.ext hf
    simp [this]⟩

theorem BoundedWithDerivation.add {C : ValuationChart w K} {D : Derivation k K Ω} {M : ℝ≥0} {a b : Ω} (h1 : BoundedWithDerivation C D M a) (h2 : BoundedWithDerivation C D M b) :
    BoundedWithDerivation C D M (a + b) :=
  ⟨add_mem h1.1 h2.1, (w.map_add _ _).trans (max_le h1.2.1 h2.2.1), fun f hf => by
    have e : f = (⟨a, C.mem_field_of_mem_ring h1.1⟩ : K) + ⟨b, C.mem_field_of_mem_ring h2.1⟩ := Subtype.ext hf
    rw [e, map_add]
    exact (w.map_add _ _).trans (max_le (h1.2.2 _ rfl) (h2.2.2 _ rfl))⟩

theorem BoundedWithDerivation.mono {C : ValuationChart w K} {D : Derivation k K Ω} {M M' : ℝ≥0} {a : Ω} (h : BoundedWithDerivation C D M a) (hM : M ≤ M') : BoundedWithDerivation C D M' a :=
  ⟨h.1, h.2.1.trans hM, fun f hf => (h.2.2 f hf).trans hM⟩

theorem BoundedWithDerivation.sum {C : ValuationChart w K} {D : Derivation k K Ω} {M : ℝ≥0} {ι : Type*} (s : Finset ι) (F : ι → Ω)
    (h : ∀ i ∈ s, BoundedWithDerivation C D M (F i)) : BoundedWithDerivation C D M (∑ i ∈ s, F i) :=
  Finset.sum_induction F (BoundedWithDerivation C D M) (fun _ _ => BoundedWithDerivation.add) (BoundedWithDerivation.zero C D M) h

theorem BoundedWithDerivation.mul_left {C : ValuationChart w K} {D : Derivation k K Ω} (hDR : ∀ f : K, (f : Ω) ∈ C.R → D f ∈ C.R) {M : ℝ≥0} {r a : Ω}
    (hr : r ∈ C.R) (h : BoundedWithDerivation C D M a) : BoundedWithDerivation C D M (r * a) := by
  refine ⟨mul_mem hr h.1, ?_, fun f hf => ?_⟩
  · rw [map_mul]
    exact (mul_le_of_le_one_left bot_le (C.valuation_le_one hr)).trans h.2.1
  · set rK : K := ⟨r, C.mem_field_of_mem_ring hr⟩
    set aK : K := ⟨a, C.mem_field_of_mem_ring h.1⟩
    have e : f = rK * aK := Subtype.ext hf
    have e2 : D f = r * D aK + a * D rK := by
      rw [e, Derivation.leibniz]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
      rfl
    rw [e2]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left bot_le (C.valuation_le_one hr)).trans (h.2.2 aK rfl)
    · rw [map_mul]
      exact (mul_le_of_le_one_right bot_le (C.valuation_le_one (hDR rK hr))).trans h.2.1

theorem baseSubalgebra_le_ring (C : ValuationChart w K) : baseSubalgebra C ≤ C.R :=
  Algebra.adjoin_le (by
    rintro _ (rfl | ⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact C.x0_mem.1
    · exact (C.x_mem i).1
    · exact C.W_mem l)

theorem evalSubring_map_C (O' : Subring Ω) {n : ℕ} (y : Fin n → Ω) (Θ : Ω) (P : Polynomial O') :
    evalSubring O' y Θ (P.map MvPolynomial.C) = (P.map O'.subtype).eval Θ := by
  have e : (MvPolynomial.eval₂Hom O'.subtype y).comp MvPolynomial.C = O'.subtype := RingHom.ext fun a => by simp
  unfold evalSubring
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.eval_map, e]

theorem evalSubring_eq_sum (O' : Subring Ω) {n : ℕ} (y : Fin n → Ω) (θ : Ω) (P : Polynomial (MvPolynomial (Fin n) O')) :
    evalSubring O' y θ P = ∑ i ∈ Finset.range (P.natDegree + 1),
      (∑ β ∈ (P.coeff i).support, (((P.coeff i).coeff β : O') : Ω) * ∏ j, y j ^ β j) * θ ^ i := by
  unfold evalSubring
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  rfl

variable (hD : DualDerivationsExist k Ω w)
include hD

theorem boundedWithDerivation_chartMonomial (C : ValuationChart w K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex)
    (q : groundValuationRing k w × ℕ × (Fin C.r → ℕ)) (hq : q.1 ≠ 0) : BoundedWithDerivation C (d i) (w (chartMonomial C q : Ω)) (chartMonomial C q : Ω) := by
  refine ⟨(chartMonomial C q).2, le_rfl, fun f hf => ?_⟩
  have hm : C.IsMonomial (f : Ω) := hf ▸ isMonomial_chartMonomial C q hq
  have hld : d i f / f ∈ C.R := logDeriv_mem_ring_of_isMonomial hD C hd i f hm
  have e : d i f = d i f / f * f := by rw [div_mul_cancel₀ _ hm.ne_zero]
  rw [e, map_mul, hf]
  exact mul_le_of_le_one_left bot_le (C.valuation_le_one (hf ▸ hld))

theorem boundedWithDerivation_chartMonomialSum (C : ValuationChart w K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex) (M : ℝ≥0) :
    ∀ L : List ((groundValuationRing k w × ℕ × (Fin C.r → ℕ)) × C.R), (∀ p ∈ L, p.1.1 ≠ 0 ∧ w (chartMonomial C p.1 : Ω) ≤ M) →
      BoundedWithDerivation C (d i) M (chartMonomialSum C L : Ω)
  | [], _ => by
    simpa [chartMonomialSum] using BoundedWithDerivation.zero C (d i) M
  | p :: L, h => by
    have ih := boundedWithDerivation_chartMonomialSum C hd i M L fun q hq => h q (by simp [hq])
    have hl : (chartMonomialSum C (p :: L) : Ω) = (p.2 : Ω) * (chartMonomial C p.1 : Ω) + (chartMonomialSum C L : Ω) := by
      simp only [chartMonomialSum, List.map_cons, List.sum_cons, Subalgebra.coe_add, Subalgebra.coe_mul]
    rw [hl]
    exact (BoundedWithDerivation.mul_left (((hD K C).2 d hd).1 i) p.2.2 ((boundedWithDerivation_chartMonomial hD C hd i p.1 (h p (by simp)).1).mono (h p (by simp)).2)).add ih

theorem boundedWithDerivation_of_mem_centerSubalgebra (C : ValuationChart w K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex) (a : Ω)
    (ha : a ∈ localizationAtCenterSubalgebra w (baseSubalgebra C)) : BoundedWithDerivation C (d i) (w a) a := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := ha
  obtain ⟨L, hL, e⟩ := existsMonomialDecompositionOfBaseRing K C g hg
  have hw : w (g / h) = w g := by rw [map_div₀, h1, div_one]
  have e2 : g / h = h⁻¹ * g := by rw [div_eq_mul_inv, mul_comm]
  rw [hw, e2]
  refine BoundedWithDerivation.mul_left (((hD K C).2 d hd).1 i) (C.inv_mem_of_valuation_eq_one (baseSubalgebra_le_ring C hh) h1) ?_
  have := boundedWithDerivation_chartMonomialSum hD C hd i (w g) L hL
  rwa [← e] at this

theorem boundedWithDerivation_of_mem_ring [IsAlgClosed Ω] (hS : ChartHasStandardPresentation k Ω w) (C : ValuationChart w K) (hc : C.c = 0) {d : C.CoordinateIndex → Derivation k K Ω}
    (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex) (z : Ω) (hz : z ∈ C.R) : BoundedWithDerivation C (d i) (w z) z := by
  obtain ⟨-, θ, G, hStd⟩ := hS K C
  obtain ⟨hGm, hcoef, hG0, hG1, hRc⟩ := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis.isStandardEtalePresentation_of_valuationChart C hStd
  have hDR := ((hD K C).2 d hd).1 i
  set A' : Subalgebra (groundValuationRing k w) Ω := localizationAtCenterSubalgebra w (baseSubalgebra C) with hA'
  set O' : Subring Ω := A'.toSubring with hO'
  set y : Fin 0 → Ω := fun j => j.elim0 with hy
  have hAR : ∀ a ∈ Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))), a ∈ C.R := fun a ha => by
    rw [← SetLike.mem_coe, hRc]
    exact ⟨a, ha, 1, one_mem _, map_one w, (div_one a).symm⟩
  have hθR : θ ∈ C.R := hAR θ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hO'R : ∀ a ∈ O', a ∈ C.R := fun a ha => (boundedWithDerivation_of_mem_centerSubalgebra hD C hd i a ha).1
  have hbase : ∀ a ∈ insert C.x0 (Set.range C.coord), a ∈ A' := by
    rintro _ (rfl | ⟨(j | j | j), rfl⟩)
    · exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
    · exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inl ⟨j, rfl⟩)))
    · exact absurd j.2 (by omega)
    · exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
  have hbaseO : ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis.StandardEtaleChart.coordSubalgebra C, a ∈ O' := fun a ha => (Algebra.adjoin_le hbase : _ ≤ A') ha
  have hrange : ∀ g ∈ Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))), g ∈ (evalSubring O' y θ).range := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨Polynomial.X, by simp [evalSubring, hx]⟩
      · exact ⟨Polynomial.C (MvPolynomial.C ⟨x, hbase x hx⟩), by simp [evalSubring]⟩
    | algebraMap r => exact ⟨Polynomial.C (MvPolynomial.C ⟨algebraMap _ _ r, A'.algebraMap_mem r⟩), by simp [evalSubring]⟩
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := O'.subtype) (p := G)
    ((Polynomial.lifts_iff_coeff_lifts G).2 fun n => ⟨⟨G.coeff n, hbaseO _ (hcoef n)⟩, rfl⟩) hGm
  have h1 : ∀ a ∈ O', w a ≤ 1 := fun a ha => C.valuation_le_one (hO'R a ha)
  have hθ1 : w θ ≤ 1 := C.valuation_le_one hθR
  have key : ∀ (M : ℝ≥0) (P : Polynomial (MvPolynomial (Fin 0) O')),
      (∀ j β, w (((P.coeff j).coeff β : O') : Ω) ≤ M) → BoundedWithDerivation C (d i) M (evalSubring O' y θ P) := by
    intro M P hP
    rw [evalSubring_eq_sum]
    refine BoundedWithDerivation.sum _ _ fun j _ => ?_
    rw [mul_comm]
    refine BoundedWithDerivation.mul_left hDR (pow_mem hθR j) (BoundedWithDerivation.sum _ _ fun β _ => ?_)
    rw [mul_comm]
    exact BoundedWithDerivation.mul_left hDR (prod_mem fun l _ => l.elim0) ((boundedWithDerivation_of_mem_centerSubalgebra hD C hd i _ ((P.coeff j).coeff β).2).mono (hP j β))
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ : z ∈ localizationAtCenter w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord)))) := by
    rw [← hRc]; exact hz
  obtain ⟨N, hN⟩ := hrange g hg
  obtain ⟨S, F, hS1, hSF, hM⟩ := existsUnitMultipleWithBoundedCoefficients_of_existsCoprimeFactorOfSimpleRoot (w := w) existsCoprimeFactorOfSimpleRoot O' 0 y θ (q.map MvPolynomial.C) N h1
    (fun a ha ha1 => inv_mem_centerSubalgebra ha ha1) (fun a ha c hc' => existsResidueRepresentative K C a ha c hc') (fun j => j.elim0) hθ1 (hqm.map _)
    (by rw [evalSubring_map_C, hq]; exact hG0)
    (by rw [Polynomial.derivative_map, evalSubring_map_C, ← Polynomial.derivative_map, hq]; exact hG1)
  have hbd : ∀ j β, w (((F.coeff j).coeff β : O') : Ω) ≤ w g := hM (w g) fun y' Θ' _ hΘ hG' => by
    rw [evalSubring_map_C, hq] at hG'
    have hΘ1 : w Θ' ≤ 1 := by
      have e : Θ' = (Θ' - θ) + θ := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le hΘ.le hθ1)
    have hiso := RootsNearChartPoints.valuation_eval_sub_eq w (p := G) (fun n => h1 _ (hbaseO _ (hcoef n))) hΘ1 hθ1 hG1 hΘ
    rw [hG', hG0, sub_zero, map_zero, eq_comm, Valuation.zero_iff, sub_eq_zero] at hiso
    rw [hiso, Subsingleton.elim y' y, hN]
  have hSθ : evalSubring O' y θ S ∈ C.R := (key 1 S fun j β => h1 _ ((S.coeff j).coeff β).2).1
  have hhR : h ∈ C.R := hAR h hh
  have hu : w (evalSubring O' y θ S * h) = 1 := by rw [map_mul, hS1, hh1, one_mul]
  have hu0 : evalSubring O' y θ S * h ≠ 0 := fun e0 => by rw [e0, map_zero] at hu; exact zero_ne_one hu
  have e : g / h = (evalSubring O' y θ S * h)⁻¹ * evalSubring O' y θ F := by
    have hs0 := left_ne_zero_of_mul hu0
    have hh0 := right_ne_zero_of_mul hu0
    rw [← hSF, hN]
    field_simp
  have hw : w (g / h) = w g := by rw [map_div₀, hh1, div_one]
  rw [hw, e]
  exact BoundedWithDerivation.mul_left hDR (C.inv_mem_of_valuation_eq_one (mul_mem hSθ hhR) hu) (key _ F hbd)

theorem valuation_dualDerivation_le_of_mem_ring [IsAlgClosed Ω] (hS : ChartHasStandardPresentation k Ω w) (C : ValuationChart w K) (hc : C.c = 0) {d : C.CoordinateIndex → Derivation k K Ω}
    (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex) (f : K) (hf : (f : Ω) ∈ C.R) : w (d i f) ≤ w (f : Ω) :=
  (boundedWithDerivation_of_mem_ring hD hS C hc hd i f hf).2.2 f rfl

theorem valuation_dualDerivation_le [IsAlgClosed Ω] (hS : ChartHasStandardPresentation k Ω w) (C : ValuationChart w K) (hc : C.c = 0) {d : C.CoordinateIndex → Derivation k K Ω}
    (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex) (f : K) : w (d i f) ≤ w (f : Ω) := by
  obtain ⟨g, hg, h, hh, h0, e⟩ := C.exists_eq_div f.2
  set gK : K := ⟨g, C.mem_field_of_mem_ring hg⟩
  set hK : K := ⟨h, C.mem_field_of_mem_ring hh⟩
  have hfe : f * hK = gK := Subtype.ext (by
    change (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have key : (h : Ω) * d i f = d i gK - (f : Ω) * d i hK := by
    rw [← hfe, Derivation.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    ring
  have h1 := valuation_dualDerivation_le_of_mem_ring hD hS C hc hd i gK hg
  have h2 := valuation_dualDerivation_le_of_mem_ring hD hS C hc hd i hK hh
  have hwh : 0 < w h := (Valuation.pos_iff w).2 h0
  have hgw : w g = w (f : Ω) * w h := by
    rw [← map_mul]; congr 1; rw [e, div_mul_cancel₀ _ h0]
  have hb : w h * w (d i f) ≤ w h * w (f : Ω) := by
    rw [← map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · calc w (d i gK) ≤ w g := h1
        _ = w h * w (f : Ω) := by rw [hgw, mul_comm]
    · rw [map_mul, mul_comm (w h)]
      exact mul_le_mul_of_nonneg_left h2 bot_le
  exact le_of_mul_le_mul_left hb hwh

omit hD in
theorem numInteriorCoord_eq_zero_of_not_hasPositiveCorank (C : ValuationChart w K) (hP : ¬ HasPositiveCorank w K) : C.c = 0 := by
  unfold HasPositiveCorank at hP
  rw [← C.dim_eq, ← C.r_eq, ← C.s_eq] at hP
  have : ¬ (C.r + C.s < C.r + C.c + C.s) := fun h => hP (by exact_mod_cast h)
  omega

omit hD in
theorem valuation_coord_le_logScale (C : ValuationChart w K) (l : C.CoordinateIndex) : w (C.coord l) ≤ w (C.logScale l) := by
  rcases l with m | l
  · exact le_rfl
  · change w (C.coord (Sum.inr l)) ≤ w 1
    rw [map_one]
    exact C.valuation_le_one (C.coord_mem _)

theorem valuation_logJacobian_eq_one [IsAlgClosed Ω] (hS : ChartHasStandardPresentation k Ω w) (C C' : ValuationChart w K) (hc : C.c = 0)
    (hle : C.IsRefinedBy C') (J : Ω) (hJ : C.IsLogJacobian C' J) : w J = 1 := by
  obtain ⟨e, d', τ, hd', hτ, rfl⟩ := hJ
  obtain ⟨d, hd⟩ := (hD K C).1
  have hτ' : τ = coordInField C := funext fun i => Subtype.ext (hτ i)
  subst hτ'
  set A₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i j => d' (e j) (coordInField C i) / C.logScale i
  set B₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i l => d i (coordInField C' (e l)) / C'.logScale (e l)
  have hAB : A₀ᵀ * B₀ = 1 := by
    ext j l
    simp only [Matrix.mul_apply, transpose_apply, A₀, B₀, of_apply]
    have := div_eq_sum_of_isDualDerivationBasis hD C hd (fun i => rfl : ∀ i, ((coordInField C i : K) : Ω) = C.coord i) (d' (e j))
      (coordInField C' (e l)) (C'.logScale (e l))
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← this, hd' (e j) (e l) _ rfl, Matrix.one_apply]
    by_cases h : j = l
    · subst h
      simp [logScale_ne_zero]
    · simp [h]
  have hdet : A₀.det * B₀.det = 1 := by rw [← det_transpose A₀, ← det_mul, hAB, det_one]
  have hA : w A₀.det ≤ 1 := C'.valuation_le_one (det_mem_subalgebra _ _ fun i j => apply_coordInField_div_logScale_mem hD C C' hle.ring_le hle.2 hd' i (e j))
  have hB : w B₀.det ≤ 1 := by
    have : B₀.det ∈ ValuationLeOneSubalgebra.valuationLeOneSubalgebra (k := k) (w := w) := det_mem_subalgebra _ _ fun i l => by
      show w (d i (coordInField C' (e l)) / C'.logScale (e l)) ≤ 1
      rw [map_div₀]
      have hn : 0 < w (C'.logScale (e l)) := (Valuation.pos_iff w).2 (logScale_ne_zero C' _)
      rw [div_le_one₀ hn]
      exact (valuation_dualDerivation_le hD hS C hc hd i _).trans (valuation_coord_le_logScale C' (e l))
    exact this
  have h1 : w A₀.det * w B₀.det = 1 := by rw [← map_mul, hdet, map_one]
  apply le_antisymm hA
  by_contra hlt
  push Not at hlt
  have : w A₀.det * w B₀.det < 1 := by
    calc w A₀.det * w B₀.det ≤ w A₀.det := mul_le_of_le_one_right bot_le hB
      _ < 1 := hlt
  rw [h1] at this
  exact lt_irrefl _ this

end DerivationBounds

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.DerivationBounds in
theorem existsChartExpNegEpsEqOne (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ExistsChartExpNegEpsEqOne k Ω := by
  intro _ _ hn K hE hP A hA
  have hD := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.dualDerivationsExist hn
  have hS := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartHasStandardPresentation hn
  obtain ⟨C, hCA, -⟩ := hE A hA ∅ (by simp)
  refine ⟨C, hCA, ?_⟩
  have hc : C.c = 0 := numInteriorCoord_eq_zero_of_not_hasPositiveCorank C hP
  obtain ⟨J, hJ⟩ := exists_isLogJacobian hD C C
  apply le_antisymm
  · calc C.expNegEps ≤ normValuation Ω J := expNegEps_le_valuation_of_isLogJacobian (ValuationChart.IsRefinedBy.refl C) hJ
      _ = 1 := valuation_logJacobian_eq_one hD hS C C hc (ValuationChart.IsRefinedBy.refl C) J hJ
  · refine le_expNegEps_of_forall_le ⟨C, J, ValuationChart.IsRefinedBy.refl C, hJ⟩ fun C' J' hle hJ' => ?_
    rw [valuation_logJacobian_eq_one hD hS C C' hc hle J' hJ']

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
