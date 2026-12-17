import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitMultipleWithBoundedCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.PolynomialOverChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
noncomputable section
open scoped NNReal
open Polynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

def monomialIdeal (C : ValuationChart w K) (t : ℝ≥0) : Ideal C.R :=
  Ideal.span {a | ∃ q : groundValuationRing k w × ℕ × (Fin C.r → ℕ), q.1 ≠ 0 ∧ w (chartMonomial C q : Ω) ≤ t ∧ a = chartMonomial C q}

theorem chartMonomialSum_mem_monomialIdeal (C : ValuationChart w K) (t : ℝ≥0) : ∀ L : List ((groundValuationRing k w × ℕ × (Fin C.r → ℕ)) × C.R),
    (∀ p ∈ L, p.1.1 ≠ 0 ∧ w (chartMonomial C p.1 : Ω) ≤ t) → chartMonomialSum C L ∈ monomialIdeal C t
  | [], _ => by simp [chartMonomialSum]
  | p :: L, h => by
    have e : chartMonomialSum C (p :: L) = p.2 * chartMonomial C p.1 + chartMonomialSum C L := by simp [chartMonomialSum]
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p.1, (h p (by simp)).1, (h p (by simp)).2, rfl⟩))
      (chartMonomialSum_mem_monomialIdeal C t L fun q hq => h q (by simp [hq]))

theorem exists_chartMonomialSum_eq_of_mem_monomialIdeal (C : ValuationChart w K) (t : ℝ≥0) {a : C.R} (ha : a ∈ monomialIdeal C t) :
    ∃ L : List ((groundValuationRing k w × ℕ × (Fin C.r → ℕ)) × C.R), (∀ p ∈ L, p.1.1 ≠ 0 ∧ w (chartMonomial C p.1 : Ω) ≤ t) ∧ a = chartMonomialSum C L := by
  have ha' : a ∈ Submodule.span C.R
      {a | ∃ q : groundValuationRing k w × ℕ × (Fin C.r → ℕ), q.1 ≠ 0 ∧ w (chartMonomial C q : Ω) ≤ t ∧ a = chartMonomial C q} := ha
  induction ha' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, h0, h1, rfl⟩ := hx
    exact ⟨[(q, 1)], fun p hp => by rw [List.mem_singleton.1 hp]; exact ⟨h0, h1⟩, by simp [chartMonomialSum]⟩
  | zero => exact ⟨[], by simp, by simp [chartMonomialSum]⟩
  | add x y _ _ hx hy =>
    obtain ⟨L, hL, rfl⟩ := hx (Ideal.span_le.2 Ideal.subset_span ‹_›)
    obtain ⟨L', hL', rfl⟩ := hy (Ideal.span_le.2 Ideal.subset_span ‹_›)
    exact ⟨L ++ L', fun p hp => (List.mem_append.1 hp).elim (hL p) (hL' p), by simp [chartMonomialSum]⟩
  | smul u x _ hx =>
    obtain ⟨L, hL, rfl⟩ := hx (Ideal.span_le.2 Ideal.subset_span ‹_›)
    refine ⟨L.map fun p => (p.1, u * p.2), ?_, ?_⟩
    · intro p hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact hL p' hp'
    · simp only [chartMonomialSum, List.map_map, smul_eq_mul]
      rw [← List.sum_map_mul_left]
      refine congrArg _ (List.map_congr_left fun p _ => ?_)
      simp [mul_assoc]

theorem baseSubalgebra_le_ring (C : ValuationChart w K) : baseSubalgebra C ≤ C.R :=
  Algebra.adjoin_le (by
    rintro _ (rfl | ⟨i, rfl⟩ | ⟨l, rfl⟩)
    exacts [C.x0_mem.1, (C.x_mem i).1, C.W_mem l])

theorem centerSubalgebra_baseSubalgebra_le_ring (C : ValuationChart w K) : localizationAtCenterSubalgebra w (baseSubalgebra C) ≤ C.R := by
  have := centerSubalgebra_mono (w := w) (baseSubalgebra_le_ring C)
  rwa [C.centerSubalgebra_ring] at this

theorem apply_eq_self_of_mem_centerSubalgebra (C : ValuationChart w K) (Q : C.R →ₐ[groundValuationRing k w] Ω) (hQx : ∀ i, Q (boundaryParameter C i) = C.x i)
    (hQW : ∀ l, Q ⟨C.W l, C.W_mem l⟩ = C.W l) (a : C.R) (ha : (a : Ω) ∈ localizationAtCenterSubalgebra w (baseSubalgebra C)) : Q a = a := by
  have hx : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hP : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx i
  have hQx0 : Q (complementaryParameter C) = C.x0 := by
    have e : complementaryParameter C * ∏ i, boundaryParameter C i = algebraMap (groundValuationRing k w) C.R ⟨C.π, (Valuation.mem_integer_iff _ _).2 C.pi_lt.le⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, Subalgebra.coe_algebraMap]
      exact C.prod_eq
    have e2 := congrArg Q e
    rw [map_mul, map_prod, AlgHom.commutes] at e2
    simp only [hQx] at e2
    exact mul_right_cancel₀ hP (e2.trans C.prod_eq.symm)
  have hE : baseSubalgebra C ≤ (AlgHom.equalizer Q C.R.val).map C.R.val :=
    Algebra.adjoin_le (by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨complementaryParameter C, hQx0, rfl⟩
      · exact ⟨boundaryParameter C i, hQx i, rfl⟩
      · exact ⟨⟨C.W l, C.W_mem l⟩, hQW l, rfl⟩)
  have hfix : ∀ (b : C.R), (b : Ω) ∈ baseSubalgebra C → Q b = b := by
    intro b hb
    obtain ⟨b', hb', e⟩ := hE hb
    have : b' = b := Subtype.ext e
    rw [← this]; exact hb'
  obtain ⟨g, hg, h, hh, hh1, e⟩ := mem_centerSubalgebra.1 ha
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1
  have e3 : a * ⟨h, baseSubalgebra_le_ring C hh⟩ = ⟨g, baseSubalgebra_le_ring C hg⟩ := Subtype.ext (by simp [e, hh0])
  have e4 := congrArg Q e3
  rw [map_mul, hfix ⟨h, baseSubalgebra_le_ring C hh⟩ hh, hfix ⟨g, baseSubalgebra_le_ring C hg⟩ hg] at e4
  rw [e]; exact eq_div_of_mul_eq hh0 e4

theorem existsMonomialDecompositionBoundedBySup_of_existsResidueRepresentative [IsAlgClosed Ω] (hS : ChartHasStandardPresentation k Ω w) (hP : ExistsUniquePointWithCoordinates k Ω w) (hG0 : ExistsMonomialDecompositionOfBaseRing k Ω w) (hRR : ExistsResidueRepresentative k Ω w)
    (hE : ExistsUnitMultipleWithBoundedCoefficients Ω w) : ExistsMonomialDecompositionBoundedBySup k Ω w := by
  intro K C f
  obtain ⟨-, θ, G, hGm, hGc, -, hGθ, hGd, hR⟩ := hS K C
  have hcR := centerSubalgebra_baseSubalgebra_le_ring C
  obtain ⟨O', hO'⟩ : ∃ O' : Subring Ω, O' = (localizationAtCenterSubalgebra w (baseSubalgebra C)).toSubring := ⟨_, rfl⟩
  have hmem : ∀ a, a ∈ O' ↔ a ∈ localizationAtCenterSubalgebra w (baseSubalgebra C) := fun a => by rw [hO']; exact Subalgebra.mem_toSubring
  have h1 : ∀ a ∈ O', w a ≤ 1 := fun a ha => C.valuation_le_one (hcR ((hmem a).1 ha))
  have h2 : ∀ a ∈ O', w a = 1 → a⁻¹ ∈ O' := fun a ha h => (hmem _).2 (inv_mem_centerSubalgebra ((hmem a).1 ha) h)
  have h3 : ∀ a ∈ O', ∀ c ∈ O', c ≠ 0 → w a ≤ w c → ∃ a' ∈ O', w (a / c - a') < 1 := fun a ha c hc hc0 hle => by
    obtain ⟨a', ha', h⟩ := hRR K C a ((hmem a).1 ha) c ((hmem c).1 hc) hc0 hle
    exact ⟨a', (hmem a').2 ha', h⟩
  have hSR : C.baseAlgebra ⊔ Algebra.adjoin (groundValuationRing k w) {θ} ≤ C.R := by rw [hR]; exact le_centerSubalgebra _
  have hθR : θ ∈ C.R := hSR (le_sup_right (a := C.baseAlgebra) (Algebra.subset_adjoin rfl))
  have hθ1 : w θ ≤ 1 := C.valuation_le_one hθR
  have hy : ∀ j, w (C.y j) < 1 := fun j => (C.y_mem j).2
  have hconst : ∀ a ∈ localizationAtCenterSubalgebra w (baseSubalgebra C), ∃ p : MvPolynomial (Fin C.c) O', MvPolynomial.eval₂Hom O'.subtype C.y p = a :=
    fun a ha => ⟨MvPolynomial.C ⟨a, (hmem a).2 ha⟩, by simp⟩
  have hB0 : ∀ a ∈ C.baseAlgebra, ∃ p : MvPolynomial (Fin C.c) O', MvPolynomial.eval₂Hom O'.subtype C.y p = a := by
    intro a ha
    unfold ValuationChart.baseAlgebra at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i | j | l, rfl⟩
      · exact hconst _ (le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _)))
      · exact hconst _ (le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))))
      · exact ⟨MvPolynomial.X j, by simp [ValuationChart.coord]⟩
      · exact hconst _ (le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inr ⟨l, rfl⟩))))
    | algebraMap c => exact hconst _ (Subalgebra.algebraMap_mem _ c)
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩
  have hevC : ∀ (y' : Fin C.c → Ω) (Θ' : Ω) (p : MvPolynomial (Fin C.c) O'),
      evalSubring O' y' Θ' (Polynomial.C p) = MvPolynomial.eval₂Hom O'.subtype y' p := fun y' Θ' p => by simp [evalSubring]
  have hrep : ∀ a ∈ C.baseAlgebra ⊔ Algebra.adjoin (groundValuationRing k w) {θ}, ∃ P, evalSubring O' C.y θ P = a := by
    intro a ha
    rw [RootsNearChartPoints.baseAlgebra_sup_adjoin_eq] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨X, by simp [evalSubring]⟩
      · obtain ⟨p, hp⟩ := hB0 x (Algebra.subset_adjoin hx)
        exact ⟨Polynomial.C p, by rw [hevC, hp]⟩
    | algebraMap c =>
      obtain ⟨p, hp⟩ := hB0 _ (Subalgebra.algebraMap_mem _ c)
      exact ⟨Polynomial.C p, by rw [hevC, hp]⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩
  have hevm : ∀ (y' : Fin C.c → Ω) (Θ' : Ω) (P : (MvPolynomial (Fin C.c) O')[X]),
      evalSubring O' y' Θ' P = (P.map (MvPolynomial.eval₂Hom O'.subtype y')).eval Θ' := fun y' Θ' P => by
    rw [Polynomial.eval_map]; rfl
  obtain ⟨G', hG'map, -, hG'm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts G).2 fun i => hB0 _ (hGc i)) hGm
  have hG'0 : evalSubring O' C.y θ G' = 0 := by rw [hevm, hG'map]; exact hGθ
  have hG'd : w (evalSubring O' C.y θ (derivative G')) = 1 := by rw [hevm, ← Polynomial.derivative_map, hG'map]; exact hGd
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ : ∃ g ∈ C.baseAlgebra ⊔ Algebra.adjoin (groundValuationRing k w) {θ}, ∃ h ∈ C.baseAlgebra ⊔ Algebra.adjoin (groundValuationRing k w) {θ},
      w h = 1 ∧ (f : Ω) = g / h := by
    exact mem_centerSubalgebra.1 ((SetLike.ext_iff.1 hR _).1 f.2)
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1
  obtain ⟨N, hN⟩ := hrep g hg
  obtain ⟨S, F, hS1, hSF, hbd⟩ := hE O' C.c C.y θ G' N h1 h2 h3 hy hθ1 hG'm hG'0 hG'd
  obtain ⟨incl, hincl⟩ : ∃ incl : O' →+* C.R, ∀ a, ((incl a : C.R) : Ω) = a :=
    ⟨O'.subtype.codRestrict C.R fun a => hcR ((hmem _).1 a.2), fun a => rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ g0 : MvPolynomial (Fin C.c) O' →+* C.R, g0 = MvPolynomial.eval₂Hom incl (otherParameter C) := ⟨_, rfl⟩
  obtain ⟨evR, hevR⟩ : ∃ evR : (MvPolynomial (Fin C.c) O')[X] →+* C.R,
      evR = Polynomial.eval₂RingHom g0 ⟨θ, hθR⟩ := ⟨_, rfl⟩
  have hhom : ∀ (Q : C.R →+* Ω) (y' : Fin C.c → Ω), (∀ a, Q (incl a) = a) → (∀ j, Q (otherParameter C j) = y' j) →
      ∀ P, Q (evR P) = evalSubring O' y' (Q ⟨θ, hθR⟩) P := by
    intro Q y' hQa hQy P
    have e0 : Q.comp g0 = MvPolynomial.eval₂Hom O'.subtype y' := by
      rw [hg0]
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
      · simp [hQa]
      · simp [hQy]
    rw [hevR]
    change Q (Polynomial.eval₂ g0 _ P) = Polynomial.eval₂ _ _ P
    rw [Polynomial.hom_eval₂, e0]
  have hcoe : ∀ P, ((evR P : C.R) : Ω) = evalSubring O' C.y θ P :=
    hhom C.R.val.toRingHom C.y (fun a => hincl a) (fun j => rfl)
  obtain ⟨t, ht⟩ : ∃ t, t = maxCoeffNorm w (mapSubring O' F) := ⟨_, rfl⟩
  have hcfJ : ∀ a : O', w (a : Ω) ≤ t → incl a ∈ monomialIdeal C t := by
    intro a hle
    obtain ⟨A, hA, d, hd, hd1, e⟩ := mem_centerSubalgebra.1 ((hmem _).1 a.2)
    obtain ⟨L, hL, hAL⟩ := hG0 K C A hA
    have hwA : w A = w (a : Ω) := by rw [e, map_div₀, hd1, div_one]
    have e1 : incl a = chartMonomialSum C L * ⟨d⁻¹, C.inv_mem_of_valuation_eq_one (baseSubalgebra_le_ring C hd) hd1⟩ :=
      Subtype.ext (by rw [hincl, e, Subalgebra.coe_mul, ← hAL, div_eq_mul_inv])
    rw [e1]
    exact Ideal.mul_mem_right _ _ (chartMonomialSum_mem_monomialIdeal C t L fun p hp => ⟨(hL p hp).1, (hL p hp).2.trans (hwA.le.trans hle)⟩)
  have hFJ : evR F ∈ monomialIdeal C t := by
    rw [hevR]
    change Polynomial.eval₂ g0 _ F ∈ _
    rw [Polynomial.eval₂_eq_sum_range]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    rw [hg0]
    change MvPolynomial.eval₂ incl (otherParameter C) (F.coeff i) ∈ _
    rw [MvPolynomial.eval₂_eq]
    refine Ideal.sum_mem _ fun β _ => Ideal.mul_mem_right _ _ (hcfJ _ ?_)
    rw [ht, ← coeff_coeff_mapSubring]; exact coeffsBounded_maxCoeffNorm _ i β
  have hu1 : w (evalSubring O' C.y θ S * h) = 1 := by rw [map_mul, hS1, hh1, one_mul]
  have huR : evalSubring O' C.y θ S * h ∈ C.R := by rw [← hcoe]; exact mul_mem (evR S).2 (hSR hh)
  have hS0 : evalSubring O' C.y θ S ≠ 0 := by intro h0; rw [h0] at hS1; simp at hS1
  have hfF : f = evR F * ⟨(evalSubring O' C.y θ S * h)⁻¹, C.inv_mem_of_valuation_eq_one huR hu1⟩ := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hcoe, ← hSF, hN, hfe]
    field_simp
  obtain ⟨L, hL, hfL⟩ := exists_chartMonomialSum_eq_of_mem_monomialIdeal C t (a := f) (by rw [hfF]; exact Ideal.mul_mem_right _ _ hFJ)
  refine ⟨L, fun p hp => (hL p hp).1, hfL, fun M hM p hp => (hL p hp).2.trans ?_⟩
  rw [ht]
  refine maxCoeffNorm_le fun i β => ?_
  rw [coeff_coeff_mapSubring]
  refine hbd M ?_ i β
  intro y' Θ' hy' hΘ hroot
  obtain ⟨Q, hQb, hQx, hQy, hQW⟩ := UnitBallMonomials.exists_isInUnitBall_point_with_otherParameter hP C y' hy'
  have hQa : ∀ a, Q (incl a) = a := fun a => by
    rw [apply_eq_self_of_mem_centerSubalgebra C Q hQx hQW (incl a) (by rw [hincl]; exact (hmem _).1 a.2), hincl]
  have hQev := hhom (Q : C.R →+* Ω) y' hQa hQy
  have hΘ'' : w (Q ⟨θ, hθR⟩ - θ) < 1 := hQb.1 ⟨θ, hθR⟩
  have hroot'' : evalSubring O' y' (Q ⟨θ, hθR⟩) G' = 0 := by
    have e0 : evR G' = 0 := Subtype.ext (by rw [hcoe, hG'0]; rfl)
    have := hQev G'
    rw [e0] at this
    simpa using this.symm
  have hle : ∀ Θ : Ω, w (Θ - θ) < 1 → w Θ ≤ 1 := fun Θ hΘ => by
    have e0 : Θ = (Θ - θ) + θ := by ring
    rw [e0]; exact (w.map_add _ _).trans (max_le hΘ.le hθ1)
  have hcy : ∀ j, SameResidue w (C.y j) (y' j) := fun j =>
    ⟨(hy j).le, (hy' j).le, (w.map_sub _ _).trans_lt (max_lt (hy j) (hy' j))⟩
  have hΘeq : Q ⟨θ, hθR⟩ = Θ' := by
    have hp : ∀ i, w ((G'.map (MvPolynomial.eval₂Hom O'.subtype y')).coeff i) ≤ 1 := fun i => by
      rw [Polynomial.coeff_map, ← hevC y' 0, evalSubring_eq_evalField_mapSubring]
      exact (coeffsBounded_mapSubring h1 _).valuation_evalField_le (fun j => (hy' j).le) (by simp)
    have hd : w ((derivative (G'.map (MvPolynomial.eval₂Hom O'.subtype y'))).eval Θ') = 1 := by
      rw [Polynomial.derivative_map, ← hevm, ← hG'd]
      refine w.map_eq_of_sub_lt ?_
      have := (sameResidue_evalSubring h1 hcy ⟨hθ1, hle Θ' hΘ, by rw [← Valuation.map_neg, neg_sub]; exact hΘ⟩ (derivative G')).2.2
      rw [hG'd, ← Valuation.map_neg, neg_sub]; exact this
    have hab : w (Q ⟨θ, hθR⟩ - Θ') < 1 := by
      have e0 : Q ⟨θ, hθR⟩ - Θ' = (Q ⟨θ, hθR⟩ - θ) - (Θ' - θ) := by ring
      rw [e0]; exact (w.map_sub _ _).trans_lt (max_lt hΘ'' hΘ)
    have := RootsNearChartPoints.valuation_eval_sub_eq w hp (hle _ hΘ'') (hle _ hΘ) hd hab
    rw [← hevm, ← hevm, hroot'', hroot, sub_zero, map_zero] at this
    exact sub_eq_zero.1 ((map_eq_zero w).1 this.symm)
  have e5 : f * ⟨h, hSR hh⟩ = evR N := Subtype.ext (by rw [Subalgebra.coe_mul, hcoe, hN, hfe]; field_simp)
  have e6 := congrArg Q e5
  rw [map_mul] at e6
  have hQh : w (Q ⟨h, hSR hh⟩) = 1 := by
    rw [← hh1]
    exact w.map_eq_of_sub_lt (by rw [hh1]; exact hQb.1 ⟨h, hSR hh⟩)
  have e7 : Q (evR N) = evalSubring O' y' Θ' N := by rw [← hΘeq]; exact hQev N
  rw [← e7, ← e6, map_mul, hQh, mul_one]
  exact hM Q hQb

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
