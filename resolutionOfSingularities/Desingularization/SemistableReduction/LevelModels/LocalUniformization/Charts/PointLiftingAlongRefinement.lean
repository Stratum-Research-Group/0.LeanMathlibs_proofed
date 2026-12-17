import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CoordinatesWithTheta
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.IntegralCoefficientSolutions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.BoundaryPositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.StandardEtaleEquation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.AdmissibleBaseOfPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

set_option maxHeartbeats 3200000 in
theorem pointLiftingAlongRefinement_of_henselNewtonMultivariate {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : HenselianValuations.IsAdmissibleBase k Ω w)
    (hS : ChartHasStandardPresentation k Ω w) (hD : DualDerivationsExist k Ω w) (hM : MonomialProperties k Ω w) (hP : ExistsUniquePointWithCoordinates k Ω w)
    (hH : ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] (v : Valuation F ℝ≥0),
      Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k F v → Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselNewtonMultivariate k F v) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.PointLiftingAlongRefinement k Ω w := by
  classical
  intro K C C' hle hLE J hJ F _ _ _ v P Q δ hPc hPx hQ1 hQδ hδ
  obtain ⟨e, d, τ, hd, hτ, hJd⟩ := hJ
  have hP1 : ∀ f, v (P f) ≤ 1 := fun f => (hPc f).1
  have hTv : HenselianValuations.IsAdmissibleBase k F v := isAdmissibleBase_of_point v hw C'.pi_ne C'.pi_lt P hPc
  have hO : ∀ c : groundValuationRing k w, v (algebraMap k F (c : k)) ≤ 1 := fun c => by
    have := hP1 (algebraMap (groundValuationRing k w) C'.R c)
    rw [AlgHom.commutes] at this; exact this
  have hPu : ∀ f : C'.R, w (f : Ω) = 1 → v (P f) = 1 := fun f hf => by
    have f0 : (f : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hf; exact zero_ne_one hf
    exact valuation_apply_eq_one_of_mul_eq_one v P hP1 f ⟨(f : Ω)⁻¹, C'.inv_mem_of_valuation_eq_one f.2 hf⟩ (Subtype.ext (by simp [f0]))
  have hPJ1 : v (P J) ≤ 1 := hP1 J
  have hδ1 : δ ≤ 1 := (le_of_lt hδ).trans (pow_le_one₀ zero_le hPJ1)
  obtain ⟨-, θ, G, hstd⟩ := hS K C'
  have hθR : θ ∈ C'.R := RootsNearChartPoints.theta_mem_ring hstd
  set τR : Unit ⊕ (Unit ⊕ C'.CoordinateIndex) → C'.R := Sum.elim (fun _ => ⟨θ, hθR⟩)
    (Sum.elim (fun _ => ⟨C'.x0, C'.x0_mem.1⟩) fun j => ⟨C'.coord j, C'.coord_mem j⟩) with hτRdef
  have hτR : ∀ o, (τR o : Ω) = coordsWithThetaAndBoundaryProduct C' θ o := by rintro (_ | _ | _) <;> rfl
  have hcoe : ∀ p : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) (groundValuationRing k w),
      ((aeval τR p : C'.R) : Ω) = aeval (coordsWithThetaAndBoundaryProduct C' θ) p := fun p => by
    have := MvPolynomial.comp_aeval_apply (f := τR) (φ := C'.R.val) p
    rw [show ((aeval τR p : C'.R) : Ω) = C'.R.val (aeval τR p) from rfl, this]
    congr 2; funext o; exact hτR o
  obtain ⟨Γo, hΓ, hγΩ⟩ := exists_etale_equation_of_isStandardEtalePresentation hstd
  have hΓR : aeval τR Γo = 0 := Subtype.ext (by rw [hcoe, hΓ]; rfl)
  set mk : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) (groundValuationRing k w) → MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k :=
    fun p => MvPolynomial.map (algebraMap (groundValuationRing k w) k) p with hmkdef
  have hmkI : ∀ p, HasIntegralCoeffs v (mk p) := fun p dd => by
    rw [hmkdef]; simp only [MvPolynomial.coeff_map]; exact hO _
  have hmkd : ∀ o p, pderiv o (mk p) = mk (pderiv o p) := fun o p => MvPolynomial.pderiv_map
  have hmkΩ : ∀ p, aeval (coordsWithThetaAndBoundaryProduct C' θ) (mk p) = aeval (coordsWithThetaAndBoundaryProduct C' θ) p := fun p =>
    MvPolynomial.aeval_map_algebraMap k _ p
  set Γ := mk Γo with hΓdef
  choose γc u a0 a hγc hu ht hc hc1 using exists_coord_factorization_of_isRefinedBy hM hle hLE
  choose gg hh hgh hh1 using fun i => exists_eq_div_of_isStandardEtalePresentation hstd (hu i)
  have hτK : ∀ o, coordsWithThetaAndBoundaryProduct C' θ o ∈ K := fun o => C'.mem_field_of_mem_ring (by rw [← hτR]; exact (τR o).2)
  set τK : Unit ⊕ (Unit ⊕ C'.CoordinateIndex) → K := fun o => ⟨coordsWithThetaAndBoundaryProduct C' θ o, hτK o⟩ with hτKdef
  have hcoeK : ∀ p : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k, ((aeval τK p : K) : Ω) = aeval (coordsWithThetaAndBoundaryProduct C' θ) p :=
    fun p => by
    have := MvPolynomial.comp_aeval_apply (f := τK) (φ := K.val) p
    rw [show ((aeval τK p : K) : Ω) = K.val (aeval τK p) from rfl, this]; rfl
  have hΓK : aeval τK Γ = 0 := Subtype.ext (by rw [hcoeK, hΓdef, hmkΩ, hΓ]; rfl)
  set γΩ := aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inl ()) Γo) with hγΩdef
  have hγ0 : γΩ ≠ 0 := by intro h; rw [h, map_zero] at hγΩ; exact zero_ne_one hγΩ
  have hdfac := (hD K C').2 d hd
  set bN : C'.CoordinateIndex → ℕ := Sum.elim (fun _ => 1) (fun _ => 0) with hbNdef
  set νΩ : Unit ⊕ C'.CoordinateIndex → Ω := Sum.elim (fun _ => C'.x0) C'.logScale with hνΩdef
  have hdf : ∀ (j : C'.CoordinateIndex) (p : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) (groundValuationRing k w)), d j (aeval τK (mk p)) =
      (aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inr (.inr j)) p) - aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inl ()) p) *
        (γΩ⁻¹ * aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inr (.inr j)) Γo))) * νΩ (.inr j) -
      (bN j : Ω) * ((aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inr (.inl ())) p) - aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inl ()) p) *
        (γΩ⁻¹ * aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inr (.inl ())) Γo))) * νΩ (.inl ())) := by
    intro j p
    have := derivation_aeval_eq_sum_pderiv_of_aeval_eq_zero (d j) τK Γ hΓK γΩ (by rw [hcoeK, hΓdef, hmkd, hmkΩ]) hγ0
      (Sum.elim (fun _ => -((bN j : Ω) * C'.x0)) fun j' => if j = j' then C'.logScale j' else 0) (fun o => by
        rcases o with _ | j'
        · rw [hdfac.2.1 j _ rfl]; rcases j with _ | _ <;> simp [hbNdef]
        · exact hd j j' _ rfl) (mk p)
    rw [this, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, hcoeK, hΓdef, hmkd, hmkΩ, hνΩdef]
    simp only [PUnit.default_eq_unit]
    ring
  set γinv : C'.R := ⟨γΩ⁻¹, C'.inv_mem_of_valuation_eq_one (by rw [hγΩdef, ← hcoe]; exact (aeval τR _).2) hγΩ⟩ with hγinvdef
  set x0R : C'.R := ⟨C'.x0, C'.x0_mem.1⟩ with hx0Rdef
  set νR : Unit ⊕ C'.CoordinateIndex → C'.R := Sum.elim (fun _ => x0R) (fun j => ⟨C'.logScale j, logScale_mem_ring C' j⟩) with hνRdef
  have hνR : ∀ o, (νR o : Ω) = νΩ o := by rintro (_ | _) <;> rfl
  set DR : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) (groundValuationRing k w) → Unit ⊕ C'.CoordinateIndex → C'.R := fun p o =>
    (aeval τR (pderiv (.inr o) p) - aeval τR (pderiv (.inl ()) p) * (γinv * aeval τR (pderiv (.inr o) Γo))) *
      νR o with hDRdef
  have hDR : ∀ p j, (DR p (.inr j) : Ω) - (bN j : Ω) * (DR p (.inl ()) : Ω) = d j (aeval τK (mk p)) :=
    fun p j => by
    rw [hdf]; simp only [hDRdef, hγinvdef, Subalgebra.coe_mul, Subalgebra.coe_sub, hcoe, hνR]
  have hnat : ∀ n : ℕ, ((n : C'.R) : Ω) = n := fun n => map_natCast C'.R.val n
  have hnu : ∀ i, C.logScale i ≠ 0 := fun i h0 => by
    have := hc1 i; rw [h0, zero_div, map_zero] at this; exact zero_ne_one this
  have hx'R : ∀ l, C'.x l ∈ C'.R := fun l => (C'.x_mem l).1
  set mΩ : C.CoordinateIndex → Ω := fun i => algebraMap k Ω (γc i) * C'.x0 ^ a0 i * ∏ l, C'.x l ^ a i l with hmΩdef
  have hmne : ∀ i, mΩ i ≠ 0 := fun i h0 => by
    have := hc1 i; rw [show algebraMap k Ω (γc i) * C'.x0 ^ a0 i * ∏ l, C'.x l ^ a i l = mΩ i from rfl, h0,
      div_zero, map_zero] at this; exact zero_ne_one this
  set MR : C.CoordinateIndex → C'.R := fun i => x0R ^ a0 i * ∏ l, (⟨C'.x l, hx'R l⟩ : C'.R) ^ a i l with hMRdef
  have hMR : ∀ i, mΩ i = algebraMap k Ω (γc i) * (MR i : Ω) := fun i => by
    simp [hMRdef, hmΩdef, hx0Rdef, mul_assoc]
  set uR : C.CoordinateIndex → C'.R := fun i => ⟨u i, hu i⟩ with huRdef
  set cR : C.CoordinateIndex → C'.R := fun i => ⟨C.logScale i / mΩ i, hc i⟩ with hcRdef
  set cinv : C.CoordinateIndex → C'.R := fun i => ⟨(C.logScale i / mΩ i)⁻¹, C'.inv_mem_of_valuation_eq_one (hc i) (hc1 i)⟩ with hcinvdef
  have hmmem : ∀ i, mΩ i ∈ C'.R := fun i => by
    have : mΩ i = C.logScale i * (C.logScale i / mΩ i)⁻¹ := by
      have := hnu i; have := hmne i; field_simp
    rw [this]; exact mul_mem (hle (logScale_mem_ring C i)) (cinv i).2
  set mR : C.CoordinateIndex → C'.R := fun i => ⟨mΩ i, hmmem i⟩ with hmRdef
  set gR : C.CoordinateIndex → C'.R := fun i => aeval τR (gg i) with hgRdef
  set hR' : C.CoordinateIndex → C'.R := fun i => aeval τR (hh i) with hR'def
  have hhne : ∀ i, aeval (coordsWithThetaAndBoundaryProduct C' θ) (hh i) ≠ 0 := fun i h => by
    have := hh1 i; rw [h, map_zero] at this; exact zero_ne_one this
  have hguh : ∀ i, gR i = uR i * hR' i := fun i => Subtype.ext (by
    simp only [hgRdef, hR'def, huRdef, Subalgebra.coe_mul, hcoe]
    rw [hgh i, div_mul_cancel₀ _ (hhne i)])
  have huK : ∀ i, u i ∈ K := fun i => C'.mem_field_of_mem_ring (hu i)
  set uK : C.CoordinateIndex → K := fun i => ⟨u i, huK i⟩ with huKdef
  set x0K : K := ⟨C'.x0, C'.mem_field_of_mem_ring C'.x0_mem.1⟩ with hx0Kdef
  set mK : C.CoordinateIndex → K := fun i => algebraMap k K (γc i) * x0K ^ a0 i *
    ∏ l, (⟨C'.x l, C'.mem_field_of_mem_ring (hx'R l)⟩ : K) ^ a i l with hmKdef
  have hmK : ∀ i, (mK i : Ω) = mΩ i := fun i => by simp [hmKdef, hmΩdef, hx0Kdef]
  set du : C.CoordinateIndex → C'.CoordinateIndex → C'.R := fun i j => ⟨d j (uK i), hdfac.1 j (uK i) (hu i)⟩ with hdudef
  set aaN : C.CoordinateIndex → Unit ⊕ C'.CoordinateIndex → ℕ := fun i => Sum.elim (fun _ => a0 i) (Sum.elim (a i) fun _ => 0)
    with haaNdef
  set NR : C.CoordinateIndex → C'.CoordinateIndex → C'.R := fun i j =>
    du i j + uR i * ((aaN i (.inr j) : C'.R) - (bN j : C'.R) * (aaN i (.inl ()) : C'.R)) with hNRdef
  set LR : C.CoordinateIndex → C'.CoordinateIndex → C'.R := fun i j => NR i j * cinv i with hLRdef
  have hdx0 : ∀ j, d j x0K = -((bN j : Ω) * C'.x0) := fun j => by
    rw [hdfac.2.1 j _ rfl]; rcases j with _ | _ <;> simp [hbNdef]
  have hdm : ∀ i j, d j (mK i) = ((aaN i (.inr j) : Ω) - (bN j : Ω) * (aaN i (.inl ()) : Ω)) * mΩ i := by
    intro i j
    have h1 := derivation_prod_pow_of_logDeriv (d j) (fun l => (⟨C'.x l, C'.mem_field_of_mem_ring (hx'R l)⟩ : K)) (a i)
      (fun l => if j = Sum.inl l then 1 else 0) (fun l => by
        rw [hd j (.inl l) _ rfl]; split_ifs <;> simp [ValuationChart.logScale, ValuationChart.coord])
    have h2 : (∑ l, (a i l : Ω) * (if j = Sum.inl l then (1 : Ω) else 0)) = (aaN i (.inr j) : Ω) := by
      rcases j with l0 | b
      · simp [haaNdef, Sum.inl.injEq]
      · simp [haaNdef]
    rw [h2] at h1
    have hpow : ∀ n : ℕ, d j (x0K ^ n) = -((bN j : Ω) * n) * C'.x0 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Derivation.leibniz, ih, hdx0]
        simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_pow, hx0Kdef]
        push_cast; ring
    rw [show mK i = algebraMap k K (γc i) * x0K ^ a0 i * ∏ l, (⟨C'.x l, C'.mem_field_of_mem_ring (hx'R l)⟩ : K) ^ a i l from rfl,
      Derivation.leibniz, Derivation.leibniz, Derivation.map_algebraMap, hpow, h1]
    simp [hmΩdef, haaNdef, hx0Kdef, Algebra.smul_def]
    ring
  have hτum : ∀ i, τ i = uK i * mK i := fun i => Subtype.ext (by
    rw [hτ, IntermediateField.coe_mul, hmK, ht i]; simp only [hmΩdef, huKdef]; ring)
  have hgK : ∀ i, aeval τK (mk (gg i)) = uK i * aeval τK (mk (hh i)) := fun i => Subtype.ext (by
    rw [IntermediateField.coe_mul, hcoeK, hcoeK, hmkΩ, hmkΩ, ← hcoe, ← hcoe]; exact congrArg Subtype.val (hguh i))
  set HN : C.CoordinateIndex → Unit ⊕ C'.CoordinateIndex → C'.R := fun i o =>
    DR (gg i) o - uR i * DR (hh i) o + gR i * (aaN i o : C'.R) with hHNdef
  have hid : ∀ i j, HN i (.inr j) - (bN j : C'.R) * HN i (.inl ()) = hR' i * NR i j := by
    intro i j
    apply Subtype.ext
    have e1 := hDR (gg i) j
    have e2 := hDR (hh i) j
    rw [hgK, Derivation.leibniz] at e1
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at e1
    have e3 : ((aeval τK (mk (hh i)) : K) : Ω) = (hR' i : Ω) := by rw [hcoeK, hmkΩ, ← hcoe]
    have e4 : (gR i : Ω) = u i * (hR' i : Ω) := congrArg Subtype.val (hguh i)
    rw [e3] at e1
    simp only [hHNdef, hNRdef, hdudef, huRdef, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, hnat]
    simp only [huKdef] at e1
    linear_combination e1 - u i * e2 + ((aaN i (.inr j) : Ω) - (bN j : Ω) * (aaN i (.inl ()) : Ω)) * e4
  have hL : ∀ i j, (LR i j : Ω) = d j (τ i) / C.logScale i := by
    intro i j
    have := hnu i
    have := hmne i
    rw [hτum, Derivation.leibniz, hdm]
    simp only [hLRdef, hNRdef, hcinvdef, hdudef, huRdef, Subalgebra.coe_mul, Subalgebra.coe_add,
      Subalgebra.coe_sub, hnat, Algebra.smul_def, IntermediateField.algebraMap_apply, hmK, huKdef]
    field_simp
    ring
  have hNcL : ∀ i j, NR i j = cR i * LR i j := fun i j => Subtype.ext (by
    simp only [hLRdef, hcRdef, hcinvdef, Subalgebra.coe_mul]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (div_ne_zero (hnu i) (hmne i)), mul_one])
  set pθ : F := P ⟨θ, hθR⟩ with hpθdef
  set pt : Unit ⊕ C'.CoordinateIndex → F := fun o => P (τR (.inr o)) with hptdef
  set pν : Unit ⊕ C'.CoordinateIndex → F := fun o => P (νR o) with hpνdef
  have hPτ : ∀ p, P (aeval τR p) = aeval (basePoint pθ pt) (mk p) := fun p => by
    rw [MvPolynomial.comp_aeval_apply (f := τR) (φ := P) p, hmkdef]
    simp only
    rw [MvPolynomial.aeval_map_algebraMap]
    congr 2; funext o; rcases o with _ | _ <;> rfl
  set γ : F := P (aeval τR (pderiv (.inl ()) Γo)) with hγdef
  have hγ1 : v γ = 1 := hPu _ (by rw [hcoe]; exact hγΩ)
  have hPγinv : P γinv = γ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [hγdef, ← map_mul, ← map_one P]; congr 1
    exact Subtype.ext (by simp only [hγinvdef, Subalgebra.coe_mul, hcoe, OneMemClass.coe_one]; exact inv_mul_cancel₀ hγ0)
  have hPDR : ∀ p o, P (DR p o) = (aeval (basePoint pθ pt) (pderiv (.inr o) (mk p)) -
      aeval (basePoint pθ pt) (pderiv (.inl ()) (mk p)) * (γ⁻¹ * aeval (basePoint pθ pt) (pderiv (.inr o) Γ))) * pν o := by
    intro p o; simp only [hDRdef, map_mul, map_sub, hPτ, hPγinv, hpνdef, hmkd, hΓdef]
  set tC : C.CoordinateIndex → C.R := fun i => ⟨C.coord i, C.coord_mem i⟩ with htCdef
  set q : C.CoordinateIndex → F := fun i => Q (tC i) / P (mR i) with hqdef
  have hprodR : x0R * ∏ l, (⟨C'.x l, hx'R l⟩ : C'.R) = algebraMap (groundValuationRing k w) C'.R ⟨C'.π, C'.pi_lt.le⟩ :=
    Subtype.ext (by
      have h1 : ((x0R * ∏ l, (⟨C'.x l, hx'R l⟩ : C'.R) : C'.R) : Ω) = C'.x0 * ∏ l, C'.x l := by simp [hx0Rdef]
      rw [h1, C'.prod_eq]; rfl)
  have hπF : algebraMap k F C'.π ≠ 0 := (map_ne_zero _).2 C'.pi_ne
  have hprodA : ∀ A : C'.R →ₐ[groundValuationRing k w] F, A x0R * ∏ l, A ⟨C'.x l, hx'R l⟩ = algebraMap k F C'.π := fun A => by
    rw [← map_prod, ← map_mul, hprodR, AlgHom.commutes]; rfl
  have hPx0 : P x0R ≠ 0 := left_ne_zero_of_mul (by rw [hprodA P]; exact hπF)
  have hPM0 : ∀ i, P (MR i) ≠ 0 := fun i => by
    simp only [hMRdef, map_mul, map_prod, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hPx0) (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hPx l _ rfl))
  have hAmM : ∀ (A : C'.R →ₐ[groundValuationRing k w] F) i, A (mR i) = algebraMap k F (γc i) * A (MR i) := fun A i =>
    map_algebraMap_mul_of_eq A (γc i) (hγc i) (MR i) (mR i) (hMR i)
  have hPm0 : ∀ i, P (mR i) ≠ 0 := fun i => by
    rw [hAmM]; exact mul_ne_zero ((map_ne_zero _).2 (hγc i)) (hPM0 i)
  have ht' : ∀ i, C.coord i = u i * mΩ i := fun i => by rw [ht i]; simp only [hmΩdef]; ring
  have hPtum : ∀ i, P ⟨C.coord i, hle (C.coord_mem i)⟩ = P (uR i) * P (mR i) := fun i => by
    rw [← map_mul]; congr 1; exact Subtype.ext (ht' i)
  have hPnu : ∀ i, P ⟨C.logScale i, hle (logScale_mem_ring C i)⟩ = P (cR i) * P (mR i) := fun i => by
    rw [← map_mul]; congr 1
    exact Subtype.ext (by simp only [hcRdef, hmRdef, Subalgebra.coe_mul]; rw [div_mul_cancel₀ _ (hmne i)])
  have hPc1 : ∀ i, v (P (cR i)) = 1 := fun i => hPu _ (hc1 i)
  have huq : ∀ i, v (P (uR i) - q i) ≤ δ := by
    intro i
    have h1 := hQδ i (tC i) ⟨C.logScale i, logScale_mem_ring C i⟩ rfl rfl
    have e1 : P (uR i) - q i = -(Q (tC i) - P ⟨C.coord i, hle (C.coord_mem i)⟩) / P (mR i) := by
      rw [hPtum, hqdef]; field_simp [hPm0 i]; ring
    rw [e1, map_div₀, Valuation.map_neg]
    rw [hPnu, map_mul, hPc1, one_mul] at h1
    have hm0 : 0 < v (P (mR i)) := (Valuation.pos_iff v).2 (hPm0 i)
    exact (div_le_iff₀ hm0).2 h1
  have hq1 : ∀ i, v (q i) ≤ 1 := fun i => by
    have : q i = P (uR i) - (P (uR i) - q i) := by ring
    rw [this]; exact Valuation.map_sub_le v (hP1 _) ((huq i).trans hδ1)
  set xi := boundaryPositions C'.r (Fin C'.c ⊕ Fin C'.s) with hxidef
  set ah : C.CoordinateIndex → Fin (C'.r + 1) → ℕ := fun i => Fin.cons (a0 i) (a i) with hahdef
  set gE : Unit ⊕ C'.CoordinateIndex → MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k :=
    Sum.elim (fun _ => 1) fun j => mk (gg (e.symm j)) with hgEdef
  set hE : Unit ⊕ C'.CoordinateIndex → MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k :=
    Sum.elim (fun _ => 1) fun j => mk (hh (e.symm j)) with hEdef
  set aE : Unit ⊕ C'.CoordinateIndex → Fin (C'.r + 1) → ℕ := Sum.elim (fun _ _ => 1) fun j => ah (e.symm j) with haEdef
  set qE : Unit ⊕ C'.CoordinateIndex → F := Sum.elim (fun _ => 1) fun j => q (e.symm j) with hqEdef
  set S := jacobianSchurComplement xi pθ pt pν γ Γ gE hE aE qE with hSdef
  have haa : ∀ i o, ((aaN i o : ℕ) : F) = monomialFactorDeriv xi (ah i) o := by
    rintro i (_ | l | b)
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inl]; simp [hahdef, haaNdef]
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inr_inl]; simp [hahdef, haaNdef]
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inr_inr]; simp [haaNdef]
  have hbb : ∀ o, monomialFactorDeriv (F := F) xi (fun _ => 1) o = Sum.elim (fun _ => 1) (fun j => (bN j : F)) o := by
    rintro (_ | l | b)
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inl]; simp
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inr_inl]; simp [hbNdef]
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inr_inr]; simp [hbNdef]
  have hsch1 : ∀ o, S (.inl ()) o = Sum.elim (fun _ => 1) (fun j => (bN j : F)) o := fun o => by
    simp [hSdef, jacobianSchurComplement, hgEdef, hEdef, haEdef, hqEdef, hbb]
  have hsch : ∀ i o, S (.inr i) o = P (HN (e.symm i) o) +
      (P (uR (e.symm i)) - q (e.symm i)) * P (DR (hh (e.symm i)) o) := by
    intro i o
    simp only [hSdef, jacobianSchurComplement, Matrix.of_apply, hgEdef, hEdef, haEdef, hqEdef, Sum.elim_inr, hHNdef, map_add,
      map_sub, map_mul, map_natCast, hPDR, hgRdef, hPτ, haa]
    ring
  set Nm : Matrix (Unit ⊕ C'.CoordinateIndex) (Unit ⊕ C'.CoordinateIndex) F := Matrix.fromBlocks (1 : Matrix Unit Unit F)
    (Matrix.of fun _ j => (bN j : F)) (Matrix.of fun i _ => P (HN (e.symm i) (.inl ())))
    (Matrix.of fun i j => P (HN (e.symm i) (.inr j))) with hNmdef
  have hLJ : Matrix.det (Matrix.of fun i j => LR (e.symm i) j) = J := Subtype.ext (by
    have := RingHom.map_det (C'.R.val : C'.R →+* Ω) (Matrix.of fun i j => LR (e.symm i) j)
    rw [show ((Matrix.det (Matrix.of fun i j => LR (e.symm i) j) : C'.R) : Ω) =
      (C'.R.val : C'.R →+* Ω) (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) from rfl, this, hJd,
      ← Matrix.det_reindex_self e (Matrix.of fun i j => d (e j) (τ i) / C.logScale i)]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, hL, Matrix.reindex_apply])
  have hdetN : Nm.det = (∏ i, P (hR' (e.symm i)) * P (cR (e.symm i))) * P J := by
    rw [hNmdef, det_fromBlocks_one_eq_det_sub]
    have e1 : (Matrix.of fun i j => (Matrix.of fun i j => P (HN (e.symm i) (.inr j))) i j -
        P (HN (e.symm i) (.inl ())) * (bN j : F)) =
        Matrix.of fun i j => (fun i => P (hR' (e.symm i)) * P (cR (e.symm i))) i *
          (Matrix.of fun i j => P (LR (e.symm i) j)) i j := by
      ext i j
      have h := congrArg P (hid (e.symm i) j)
      rw [hNcL] at h
      simp only [map_sub, map_mul, map_natCast] at h
      simp only [Matrix.of_apply]
      linear_combination h
    rw [e1, Matrix.det_mul_column, ← hLJ]
    congr 1
    rw [show P (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) =
      (P : C'.R →+* F) (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) from rfl, RingHom.map_det]
    rfl
  have hvh : ∀ i, v (P (hR' i)) = 1 := fun i => hPu _ (by rw [hR'def]; simp only; rw [hcoe]; exact hh1 i)
  have hvρ : v (∏ i, P (hR' (e.symm i)) * P (cR (e.symm i))) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ => by rw [map_mul, hvh, hPc1, one_mul]
  have hvN : v Nm.det = v (P J) := by rw [hdetN, map_mul, hvρ, one_mul]
  have hbN1 : ∀ j, v ((bN j : ℕ) : F) ≤ 1 := by rintro (_ | _) <;> simp [hbNdef]
  have hNle : ∀ i j, v (Nm i j) ≤ 1 := by
    rintro (_ | i) (_ | j)
    · simp [hNmdef]
    · simpa [hNmdef] using hbN1 j
    · simpa [hNmdef] using hP1 _
    · simpa [hNmdef] using hP1 _
  have herr : ∀ i j, v (S i j - Nm i j) ≤ δ := by
    rintro (_ | i) o
    · rw [hsch1]; rcases o with _ | j <;> simp [hNmdef]
    · have : S (.inr i) o - Nm (.inr i) o = (P (uR (e.symm i)) - q (e.symm i)) * P (DR (hh (e.symm i)) o) := by
        rw [hsch]; rcases o with _ | j <;> simp [hNmdef]
      rw [this, map_mul]
      exact (mul_le_mul' (huq _) (hP1 _)).trans (by rw [mul_one])
  have hSle : ∀ i j, v (S i j) ≤ 1 := fun i j => by
    rw [show S i j = Nm i j + (S i j - Nm i j) by ring]
    exact Valuation.map_add_le v (hNle i j) ((herr i j).trans hδ1)
  have hclose : v (S.det - Nm.det) ≤ δ := valuation_det_sub_le v S Nm δ hSle hNle herr
  have hPJsq : v (P J) ^ 2 ≤ v (P J) := pow_le_of_le_one zero_le hPJ1 two_ne_zero
  have hdetv : v S.det = v (P J) := by
    rw [← hvN]; apply Valuation.map_eq_of_sub_lt; rw [hvN]
    exact lt_of_le_of_lt hclose (lt_of_lt_of_le hδ hPJsq)
  have hpt1 : ∀ j, v (pt j) ≤ 1 := fun j => hP1 _
  have hpν1 : ∀ j, v (pν j) ≤ 1 := fun j => hP1 _
  have hh0 : aeval (basePoint pθ pt) Γ = 0 := by rw [hΓdef, ← hPτ, hΓR, map_zero]
  have hγdef' : aeval (basePoint pθ pt) (pderiv (.inl ()) Γ) = γ := by rw [hγdef, hPτ, hΓdef, hmkd]
  have hI1 : HasIntegralCoeffs v (1 : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k) := fun dd => by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  have hiE : ∀ i, v (aeval (basePoint pθ pt) (gE i) - qE i * aeval (basePoint pθ pt) (hE i)) ≤ δ := by
    rintro (_ | i)
    · simp [hgEdef, hEdef, hqEdef]
    · simp only [hgEdef, hEdef, hqEdef, Sum.elim_inr, ← hPτ]
      rw [show aeval τR (gg (e.symm i)) = gR (e.symm i) from rfl, hguh, map_mul,
        show aeval τR (hh (e.symm i)) = hR' (e.symm i) from rfl,
        show P (uR (e.symm i)) * P (hR' (e.symm i)) - q (e.symm i) * P (hR' (e.symm i)) =
          (P (uR (e.symm i)) - q (e.symm i)) * P (hR' (e.symm i)) by ring, map_mul, hvh, mul_one]
      exact huq _
  obtain ⟨y, ee, hy0, hyi, hyb, heb⟩ := exists_near_solution_of_hasIntegralCoeffs (hH F v hTv) xi pθ pt pν γ
    Γ gE hE aE qE δ (hmkI _) (by rintro (_ | i); exacts [hI1, hmkI _]) (by rintro (_ | i); exacts [hI1, hmkI _])
    (hP1 _) hpt1 hpν1 (by rintro (_ | i); exacts [by simp [hqEdef], hq1 _]) hγdef' hγ1 hh0 hiE
    (by rw [← hSdef, hdetv]; exact hδ)
  rw [← hSdef, hdetv] at hyb heb
  have hsmall : ∀ z : F, v z * v (P J) ≤ δ → v z < 1 := fun z hz => by
    have h1 : v z * v (P J) < v (P J) * v (P J) := lt_of_le_of_lt hz (by rw [← pow_two]; exact hδ)
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_right h1 zero_le) hPJ1
  have hee : ∀ j, v (ee j) < 1 := fun j => hsmall _ (heb j)
  have hyθ : v (y - pθ) < 1 := hsmall _ hyb
  set T : C'.CoordinateIndex → F := fun j => pt (.inr j) + pν (.inr j) * ee (.inr j) with hTdef
  have hpν0 : ∀ j : C'.CoordinateIndex, pν (.inr j) ≠ 0 := by
    rintro (l | b)
    · exact hPx l _ rfl
    · have : νR (.inr (.inr b)) = 1 := Subtype.ext rfl
      simp [hpνdef, this]
  have hT : ∀ i (f n : C'.R), (f : Ω) = C'.coord i → (n : Ω) = C'.logScale i → v (T i - P f) < v (P n) := by
    intro i f n hf hn
    obtain rfl : f = ⟨C'.coord i, C'.coord_mem i⟩ := Subtype.ext hf
    obtain rfl : n = ⟨C'.logScale i, logScale_mem_ring C' i⟩ := Subtype.ext hn
    have : T i - P ⟨C'.coord i, C'.coord_mem i⟩ = pν (.inr i) * ee (.inr i) := by
      show P ⟨C'.coord i, C'.coord_mem i⟩ + pν (.inr i) * ee (.inr i) - P ⟨C'.coord i, C'.coord_mem i⟩ = _
      ring
    rw [this, map_mul]
    calc v (pν (.inr i)) * v (ee (.inr i)) < v (pν (.inr i)) * 1 :=
          mul_lt_mul_of_pos_left (hee _) ((Valuation.pos_iff v).2 (hpν0 i))
      _ = v (pν (.inr i)) := mul_one _
  obtain ⟨Q', ⟨hQ't, hQ'1⟩, -⟩ := hP K C' F v P hPc T hT
  have hQ'le : ∀ f, v (Q' f) ≤ 1 := fun f => by
    rw [show Q' f = P f + (Q' f - P f) by ring]
    exact Valuation.map_add_le v (hP1 f) (hQ'1 f).le
  have hQ'x : ∀ l, Q' ⟨C'.x l, hx'R l⟩ = P ⟨C'.x l, hx'R l⟩ * (1 + ee (.inr (.inl l))) := fun l => by
    rw [hQ't (.inl l) _ rfl, hTdef]
    show P ⟨C'.x l, hx'R l⟩ + P ⟨C'.x l, hx'R l⟩ * ee (.inr (.inl l)) = _
    ring
  have hext : (1 + ee (.inl ())) * ∏ l, (1 + ee (.inr (.inl l))) = 1 := by
    have := hyi (.inl ())
    simp only [hgEdef, hEdef, haEdef, hqEdef, Sum.elim_inl, map_one, one_mul, mul_one, pow_one,
      Fin.prod_univ_succ] at this
    simpa [hxidef, boundaryPositions] using this
  have hQ'x0 : Q' x0R = P x0R * (1 + ee (.inl ())) :=
    eq_mul_one_add_of_prod_eq (P x0R) (Q' x0R) (ee (.inl ())) (fun l => P ⟨C'.x l, hx'R l⟩) (fun l => ee (.inr (.inl l)))
      (fun l => hPx l _ rfl) (by simp only [← hQ'x]; rw [hprodA Q', hprodA P]) hext
  have hQ'τ : ∀ p, Q' (aeval τR p) = aeval (perturbedPoint pt pν (Q' ⟨θ, hθR⟩) ee) (mk p) := fun p => by
    rw [MvPolynomial.comp_aeval_apply (f := τR) (φ := Q') p, hmkdef]
    simp only
    rw [MvPolynomial.aeval_map_algebraMap]
    congr 2; funext o; rcases o with _ | _ | j
    · rfl
    · show Q' x0R = P x0R + P x0R * ee (.inl ())
      rw [hQ'x0]; ring
    · exact hQ't j _ rfl
  have hyeq : Q' ⟨θ, hθR⟩ = y := by
    have hs1 : ∀ o, v (pt o + pν o * ee o) ≤ 1 := fun o =>
      Valuation.map_add_le v (hpt1 o) (by rw [map_mul]; exact mul_le_one' (hpν1 o) (hee o).le)
    have hev : ∀ (p : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k) (z : F),
        (univariateAt (fun o => pt o + pν o * ee o) p).eval z = aeval (perturbedPoint pt pν z ee) p := fun p z => eval_univariateAt _ p z
    refine eq_of_isRoot_of_valuation_sub_lt_one v (univariateAt (fun o => pt o + pν o * ee o) Γ) (valuation_coeff_univariateAt_le_one v _ hs1 Γ (hmkI _)) _ _
      (hQ'le _) ?_ ?_ ?_ ?_ ?_
    · rw [show y = pθ + (y - pθ) by ring]; exact Valuation.map_add_le v (hP1 _) hyθ.le
    · rw [show y - Q' ⟨θ, hθR⟩ = (y - pθ) - (Q' ⟨θ, hθR⟩ - P ⟨θ, hθR⟩) by rw [hpθdef]; ring]
      exact lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt hyθ (hQ'1 _))
    · rw [derivative_univariateAt, hev, hΓdef, hmkd, ← hQ'τ]
      exact valuation_apply_eq_one_of_mul_eq_one v Q' hQ'le _ γinv (Subtype.ext (by
        simp only [hγinvdef, Subalgebra.coe_mul, hcoe, OneMemClass.coe_one]; exact mul_inv_cancel₀ hγ0))
    · rw [hev, hΓdef, ← hQ'τ, hΓR, map_zero]
    · rw [hev]; exact hy0
  have hQ'm : ∀ i, Q' (mR i) = P (mR i) * ∏ l, (1 + ee (xi l)) ^ ah i l := fun i => by
    rw [hAmM Q', hAmM P]
    simp only [hMRdef, map_mul, map_prod, map_pow, hQ'x, hQ'x0, mul_pow, Finset.prod_mul_distrib,
      Fin.prod_univ_succ]
    simp only [hxidef, boundaryPositions, hahdef, Fin.cons_zero, Fin.cons_succ]
    ring
  have hQ'tC : ∀ i : C.CoordinateIndex, Q' ⟨C.coord i, hle (C.coord_mem i)⟩ = Q (tC i) := by
    intro i
    have hyi' := hyi (.inr (e i))
    simp only [hgEdef, hEdef, haEdef, hqEdef, Sum.elim_inr, Equiv.symm_apply_apply] at hyi'
    rw [← hyeq, ← hQ'τ, ← hQ'τ] at hyi'
    change Q' (gR i) * _ = q i * Q' (hR' i) at hyi'
    have hh0' : Q' (hR' i) ≠ 0 := fun h0 => by
      have := valuation_apply_eq_one_of_mul_eq_one v Q' hQ'le (hR' i) ⟨(hR' i : Ω)⁻¹, C'.inv_mem_of_valuation_eq_one (hR' i).2 (by rw [hR'def]; simp only; rw [hcoe]; exact hh1 i)⟩
        (Subtype.ext (by
          simp only [Subalgebra.coe_mul, OneMemClass.coe_one]
          refine mul_inv_cancel₀ ?_
          rw [hR'def]; simp only; rw [hcoe]; exact hhne i))
      rw [h0, map_zero] at this; exact zero_ne_one this
    have htm : (⟨C.coord i, hle (C.coord_mem i)⟩ : C'.R) = uR i * mR i := Subtype.ext (ht' i)
    rw [htm, map_mul, hQ'm]
    apply mul_right_cancel₀ hh0'
    rw [hguh, map_mul] at hyi'
    have : Q (tC i) = q i * P (mR i) := by rw [hqdef]; field_simp [hPm0 i]
    rw [this]
    linear_combination (P (mR i)) * hyi'
  have hPC : IsCentred v C (P.comp (Subalgebra.inclusion hle)) := fun f => hPc ⟨f, hle f.2⟩
  have hcoord : ∀ i (f : C.R), (f : Ω) = C.coord i → f = tC i := fun i f hf => Subtype.ext hf
  have hδlt : δ < 1 := lt_of_lt_of_le hδ (pow_le_one₀ zero_le hPJ1)
  obtain ⟨Q₀, -, hQ₀u⟩ := hP K C F v (P.comp (Subalgebra.inclusion hle)) hPC (fun i => Q (tC i))
    (fun i f n hf hn => by
      obtain rfl := hcoord i f hf
      obtain rfl : n = ⟨C.logScale i, logScale_mem_ring C i⟩ := Subtype.ext hn
      have h1 := hQδ i (tC i) ⟨C.logScale i, logScale_mem_ring C i⟩ rfl rfl
      have h0 : 0 < v (P ⟨C.logScale i, hle (logScale_mem_ring C i)⟩) := (Valuation.pos_iff v).2 (by
        rw [hPnu]; exact mul_ne_zero (fun h => by have := hPc1 i; rw [h, map_zero] at this; exact zero_ne_one this)
          (hPm0 i))
      refine lt_of_le_of_lt h1 ?_
      calc δ * v (P ⟨C.logScale i, hle (logScale_mem_ring C i)⟩) < 1 * v (P ⟨C.logScale i, hle (logScale_mem_ring C i)⟩) :=
            mul_lt_mul_of_pos_right hδlt h0
        _ = _ := one_mul _)
  have h1 := hQ₀u Q ⟨fun i f hf => by rw [hcoord i f hf], fun f => hQ1 f⟩
  have h2 := hQ₀u (Q'.comp (Subalgebra.inclusion hle))
    ⟨fun i f hf => by obtain rfl := hcoord i f hf; exact hQ'tC i, fun f => hQ'1 ⟨f, hle f.2⟩⟩
  refine ⟨Q', fun f => ?_, hQ'1, fun i f n hf hn => ?_⟩
  · have := congrArg (fun φ : C.R →ₐ[groundValuationRing k w] F => φ f) (h2.trans h1.symm)
    exact this
  · obtain rfl : f = ⟨C'.coord i, C'.coord_mem i⟩ := Subtype.ext hf
    obtain rfl : n = ⟨C'.logScale i, logScale_mem_ring C' i⟩ := Subtype.ext hn
    rw [hQ't i _ rfl]
    have : T i - P ⟨C'.coord i, C'.coord_mem i⟩ = pν (.inr i) * ee (.inr i) := by
      show P ⟨C'.coord i, C'.coord_mem i⟩ + pν (.inr i) * ee (.inr i) - P ⟨C'.coord i, C'.coord_mem i⟩ = _
      ring
    rw [this, map_mul, mul_assoc, mul_comm δ]
    exact mul_le_mul' le_rfl (heb (.inr i))

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
