import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialEquations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialEquations

set_option maxHeartbeats 3200000 in
theorem exists_point_near_solving_monomial_eq {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [IsAlgClosed Ω]
    (_hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hS : ChartHasStandardPresentation k Ω w) (hD : DualDerivationsExist k Ω w) (hP : ExistsUniquePointWithCoordinates k Ω w) (hH : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselNewtonMultivariate k Ω w)
    {L : IntermediateField k Ω} (C' : ValuationChart w L) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ C'.CoordinateIndex) (d : C'.CoordinateIndex → Derivation k L Ω) (hd : C'.IsDualDerivationBasis d)
    (τ ν : ι → L) (u c : ι → Ω) (a b : ι → Fin C'.r → ℕ)
    (hu : ∀ i, u i ∈ C'.R) (hc : ∀ i, c i ∈ C'.R) (hc1 : ∀ i, w (c i) = 1)
    (ht : ∀ i, (τ i : Ω) * ∏ l, C'.x l ^ b i l = u i * ∏ l, C'.x l ^ a i l)
    (hn : ∀ i, (ν i : Ω) * ∏ l, C'.x l ^ b i l = c i * ∏ l, C'.x l ^ a i l)
    (J : C'.R) (hJd : (J : Ω) = Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)))
    (P : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω) (hPc : ∀ f : C'.R, w (P f) ≤ 1 ∧ (w f < 1 → w (P f) < 1))
    (hPx : ∀ l, P ⟨C'.x l, (C'.x_mem l).1⟩ ≠ 0)
    (q : ι → Ω) (δ : ℝ≥0) (huq : ∀ i, w (P ⟨u i, hu i⟩ - q i) ≤ δ) (hδ : δ < w (P J) ^ 2) :
    ∃ Q' : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω, (∀ i, Q' ⟨u i, hu i⟩ * (∏ l, Q' ⟨C'.x l, (C'.x_mem l).1⟩ ^ a i l) *
        ∏ l, P ⟨C'.x l, (C'.x_mem l).1⟩ ^ b i l =
        q i * (∏ l, P ⟨C'.x l, (C'.x_mem l).1⟩ ^ a i l) * ∏ l, Q' ⟨C'.x l, (C'.x_mem l).1⟩ ^ b i l) ∧
      (∀ l, Q' ⟨C'.x l, (C'.x_mem l).1⟩ ≠ 0) ∧ (∀ f, w (Q' f - P f) < 1) ∧
      ∀ i (f n : C'.R), (f : Ω) = C'.coord i → (n : Ω) = C'.logScale i → w (Q' f - P f) * w (P J) ≤ δ * w (P n) := by
  classical
  have hP1 : ∀ f, w (P f) ≤ 1 := fun f => (hPc f).1
  have hO : ∀ c : groundValuationRing k w, w (algebraMap k Ω (c : k)) ≤ 1 := fun c => c.2
  have hPu : ∀ f : C'.R, w (f : Ω) = 1 → w (P f) = 1 := fun f hf => by
    have f0 : (f : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hf; exact zero_ne_one hf
    exact valuation_apply_eq_one_of_mul_eq_one w P hP1 f ⟨(f : Ω)⁻¹, C'.inv_mem_of_valuation_eq_one f.2 hf⟩ (Subtype.ext (by simp [f0]))
  have hPJ1 : w (P J) ≤ 1 := hP1 J
  have hδ1 : δ ≤ 1 := (le_of_lt hδ).trans (pow_le_one₀ zero_le hPJ1)
  obtain ⟨-, θ, G, hstd⟩ := hS L C'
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
  have hmkI : ∀ p, HasIntegralCoeffs w (mk p) := fun p dd => by
    rw [hmkdef]; simp only [MvPolynomial.coeff_map]; exact hO _
  have hmkd : ∀ o p, pderiv o (mk p) = mk (pderiv o p) := fun o p => MvPolynomial.pderiv_map
  have hmkΩ : ∀ p, aeval (coordsWithThetaAndBoundaryProduct C' θ) (mk p) = aeval (coordsWithThetaAndBoundaryProduct C' θ) p := fun p =>
    MvPolynomial.aeval_map_algebraMap k _ p
  set Γ := mk Γo with hΓdef
  choose gg hh hgh hh1 using fun i => exists_eq_div_of_isStandardEtalePresentation hstd (hu i)
  have hτL : ∀ o, coordsWithThetaAndBoundaryProduct C' θ o ∈ L := fun o => C'.mem_field_of_mem_ring (by rw [← hτR]; exact (τR o).2)
  set τL : Unit ⊕ (Unit ⊕ C'.CoordinateIndex) → L := fun o => ⟨coordsWithThetaAndBoundaryProduct C' θ o, hτL o⟩ with hτLdef
  have hcoeK : ∀ p : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k, ((aeval τL p : L) : Ω) = aeval (coordsWithThetaAndBoundaryProduct C' θ) p :=
    fun p => by
    have := MvPolynomial.comp_aeval_apply (f := τL) (φ := L.val) p
    rw [show ((aeval τL p : L) : Ω) = L.val (aeval τL p) from rfl, this]; rfl
  have hΓL : aeval τL Γ = 0 := Subtype.ext (by rw [hcoeK, hΓdef, hmkΩ, hΓ]; rfl)
  set γΩ := aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inl ()) Γo) with hγΩdef
  have hγ0 : γΩ ≠ 0 := by intro h; rw [h, map_zero] at hγΩ; exact zero_ne_one hγΩ
  have hdfac := (hD L C').2 d hd
  set bN : C'.CoordinateIndex → ℕ := Sum.elim (fun _ => 1) (fun _ => 0) with hbNdef
  set νΩ : Unit ⊕ C'.CoordinateIndex → Ω := Sum.elim (fun _ => C'.x0) C'.logScale with hνΩdef
  have hdf : ∀ (j : C'.CoordinateIndex) (p : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) (groundValuationRing k w)), d j (aeval τL (mk p)) =
      (aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inr (.inr j)) p) - aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inl ()) p) *
        (γΩ⁻¹ * aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inr (.inr j)) Γo))) * νΩ (.inr j) -
      (bN j : Ω) * ((aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inr (.inl ())) p) - aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inl ()) p) *
        (γΩ⁻¹ * aeval (coordsWithThetaAndBoundaryProduct C' θ) (pderiv (.inr (.inl ())) Γo))) * νΩ (.inl ())) := by
    intro j p
    have := derivation_aeval_eq_sum_pderiv_of_aeval_eq_zero (d j) τL Γ hΓL γΩ (by rw [hcoeK, hΓdef, hmkd, hmkΩ]) hγ0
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
  have hDR : ∀ p j, (DR p (.inr j) : Ω) - (bN j : Ω) * (DR p (.inl ()) : Ω) = d j (aeval τL (mk p)) :=
    fun p j => by
    rw [hdf]; simp only [hDRdef, hγinvdef, Subalgebra.coe_mul, Subalgebra.coe_sub, hcoe, hνR]
  have hnat : ∀ n : ℕ, ((n : C'.R) : Ω) = n := fun n => map_natCast C'.R.val n
  have hx'R : ∀ l, C'.x l ∈ C'.R := fun l => (C'.x_mem l).1
  have hmne : ∀ (z : Fin C'.r → ℕ), (∏ l, C'.x l ^ z l) ≠ 0 := fun z => prod_boundaryCoord_pow_ne_zero C' _
  have hc0 : ∀ i, c i ≠ 0 := fun i h0 => by have := hc1 i; rw [h0, map_zero] at this; exact zero_ne_one this
  have hν0 : ∀ i, (ν i : Ω) ≠ 0 := fun i h0 => by
    have := hn i; rw [h0, zero_mul] at this
    exact mul_ne_zero (hc0 i) (hmne _) this.symm
  set uR : ι → C'.R := fun i => ⟨u i, hu i⟩ with huRdef
  set cR : ι → C'.R := fun i => ⟨c i, hc i⟩ with hcRdef
  set cinv : ι → C'.R := fun i => ⟨(c i)⁻¹, C'.inv_mem_of_valuation_eq_one (hc i) (hc1 i)⟩ with hcinvdef
  set gR : ι → C'.R := fun i => aeval τR (gg i) with hgRdef
  set hR' : ι → C'.R := fun i => aeval τR (hh i) with hR'def
  have hhne : ∀ i, aeval (coordsWithThetaAndBoundaryProduct C' θ) (hh i) ≠ 0 := fun i h => by
    have := hh1 i; rw [h, map_zero] at this; exact zero_ne_one this
  have hguh : ∀ i, gR i = uR i * hR' i := fun i => Subtype.ext (by
    simp only [hgRdef, hR'def, huRdef, Subalgebra.coe_mul, hcoe]
    rw [hgh i, div_mul_cancel₀ _ (hhne i)])
  have huK : ∀ i, u i ∈ L := fun i => C'.mem_field_of_mem_ring (hu i)
  set uK : ι → L := fun i => ⟨u i, huK i⟩ with huKdef
  set mAK : ι → L := fun i => ∏ l, (⟨C'.x l, C'.mem_field_of_mem_ring (hx'R l)⟩ : L) ^ a i l with hmAKdef
  set mBK : ι → L := fun i => ∏ l, (⟨C'.x l, C'.mem_field_of_mem_ring (hx'R l)⟩ : L) ^ b i l with hmBKdef
  have hmAK : ∀ i, (mAK i : Ω) = ∏ l, C'.x l ^ a i l := fun i => by simp [hmAKdef]
  have hmBK : ∀ i, (mBK i : Ω) = ∏ l, C'.x l ^ b i l := fun i => by simp [hmBKdef]
  set du : ι → C'.CoordinateIndex → C'.R := fun i j => ⟨d j (uK i), hdfac.1 j (uK i) (hu i)⟩ with hdudef
  set zz : (Fin C'.r → ℕ) → Unit ⊕ C'.CoordinateIndex → ℕ := fun z => Sum.elim (fun _ => 0) (Sum.elim z fun _ => 0) with hzzdef
  have hz0 : ∀ z, zz z (.inl ()) = 0 := fun _ => rfl
  set NR : ι → C'.CoordinateIndex → C'.R := fun i j =>
    du i j + uR i * (zz (a i) (.inr j) : C'.R) - uR i * (zz (b i) (.inr j) : C'.R) with hNRdef
  set LR : ι → C'.CoordinateIndex → C'.R := fun i j => NR i j * cinv i with hLRdef
  have hdm : ∀ (z : Fin C'.r → ℕ) j, d j (∏ l, (⟨C'.x l, C'.mem_field_of_mem_ring (hx'R l)⟩ : L) ^ z l) =
      (zz z (.inr j) : Ω) * (((∏ l, (⟨C'.x l, C'.mem_field_of_mem_ring (hx'R l)⟩ : L) ^ z l : L)) : Ω) := fun z j => by
    rw [derivation_prod_pow_of_logDeriv (d j) _ z (fun l => if j = Sum.inl l then 1 else 0) (fun l => by
      rw [hd j (.inl l) _ rfl]; split_ifs <;> simp [ValuationChart.logScale, ValuationChart.coord])]
    congr 1
    rcases j with l0 | b'
    · simp [hzzdef, Sum.inl.injEq]
    · simp [hzzdef]
  have hτm : ∀ i, τ i * mBK i = uK i * mAK i := fun i => Subtype.ext (by
    rw [IntermediateField.coe_mul, IntermediateField.coe_mul, hmAK, hmBK]; exact ht i)
  have hgK : ∀ i, aeval τL (mk (gg i)) = uK i * aeval τL (mk (hh i)) := fun i => Subtype.ext (by
    rw [IntermediateField.coe_mul, hcoeK, hcoeK, hmkΩ, hmkΩ, ← hcoe, ← hcoe]; exact congrArg Subtype.val (hguh i))
  set HN : ι → Unit ⊕ C'.CoordinateIndex → C'.R := fun i o =>
    DR (gg i) o - uR i * DR (hh i) o + gR i * (zz (a i) o : C'.R) - uR i * hR' i * (zz (b i) o : C'.R) with hHNdef
  have hid : ∀ i j, HN i (.inr j) - (bN j : C'.R) * HN i (.inl ()) = hR' i * NR i j := by
    intro i j
    apply Subtype.ext
    have e1 := hDR (gg i) j
    have e2 := hDR (hh i) j
    rw [hgK, Derivation.leibniz] at e1
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at e1
    have e3 : ((aeval τL (mk (hh i)) : L) : Ω) = (hR' i : Ω) := by rw [hcoeK, hmkΩ, ← hcoe]
    have e4 : (gR i : Ω) = u i * (hR' i : Ω) := congrArg Subtype.val (hguh i)
    rw [e3] at e1
    simp only [hHNdef, hNRdef, hdudef, huRdef, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, hnat, hz0,
      Nat.cast_zero, mul_zero, add_zero, sub_zero]
    simp only [huKdef] at e1
    linear_combination e1 - u i * e2 + (zz (a i) (.inr j) : Ω) * e4
  have hL : ∀ i j, (LR i j : Ω) = d j (τ i) / ν i := by
    intro i j
    have h1 := congrArg (d j) (hτm i)
    have hdA : d j (mAK i) = (zz (a i) (.inr j) : Ω) * (mAK i : Ω) := hdm (a i) j
    have hdB : d j (mBK i) = (zz (b i) (.inr j) : Ω) * (mBK i : Ω) := hdm (b i) j
    rw [Derivation.leibniz, Derivation.leibniz, hdA, hdB] at h1
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at h1
    have hA0 := hmne (a i); have hB0 := hmne (b i)
    rw [hmAK, hmBK] at h1
    have hn' := hn i
    rw [eq_div_iff (hν0 i)]
    simp only [hLRdef, hNRdef, hcinvdef, hdudef, huRdef, Subalgebra.coe_mul, Subalgebra.coe_add,
      Subalgebra.coe_sub, hnat]
    have hνe : (ν i : Ω) = c i * (∏ l, C'.x l ^ a i l) / ∏ l, C'.x l ^ b i l := by
      rw [eq_div_iff hB0]; exact hn'
    have hde : d j (τ i) = (d j (uK i) + u i * (zz (a i) (.inr j) : Ω) - u i * (zz (b i) (.inr j) : Ω)) *
        (∏ l, C'.x l ^ a i l) / ∏ l, C'.x l ^ b i l := by
      rw [eq_div_iff hB0]
      have ht' := ht i
      simp only [huKdef] at h1 ⊢
      linear_combination h1 - (zz (b i) (.inr j) : Ω) * ht'
    rw [hνe, hde]
    have := hc0 i
    field_simp
  have hNcL : ∀ i j, NR i j = cR i * LR i j := fun i j => Subtype.ext (by
    simp only [hLRdef, hcRdef, hcinvdef, Subalgebra.coe_mul]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one])
  set pθ : Ω := P ⟨θ, hθR⟩ with hpθdef
  set pt : Unit ⊕ C'.CoordinateIndex → Ω := fun o => P (τR (.inr o)) with hptdef
  set pν : Unit ⊕ C'.CoordinateIndex → Ω := fun o => P (νR o) with hpνdef
  have hPτ : ∀ p, P (aeval τR p) = aeval (basePoint pθ pt) (mk p) := fun p => by
    rw [MvPolynomial.comp_aeval_apply (f := τR) (φ := P) p, hmkdef]
    simp only
    rw [MvPolynomial.aeval_map_algebraMap]
    congr 2; funext o; rcases o with _ | _ <;> rfl
  set γ : Ω := P (aeval τR (pderiv (.inl ()) Γo)) with hγdef
  have hγ1 : w γ = 1 := hPu _ (by rw [hcoe]; exact hγΩ)
  have hPγinv : P γinv = γ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [hγdef, ← map_mul, ← map_one P]; congr 1
    exact Subtype.ext (by simp only [hγinvdef, Subalgebra.coe_mul, hcoe, OneMemClass.coe_one]; exact inv_mul_cancel₀ hγ0)
  have hPDR : ∀ p o, P (DR p o) = (aeval (basePoint pθ pt) (pderiv (.inr o) (mk p)) -
      aeval (basePoint pθ pt) (pderiv (.inl ()) (mk p)) * (γ⁻¹ * aeval (basePoint pθ pt) (pderiv (.inr o) Γ))) * pν o := by
    intro p o; simp only [hDRdef, map_mul, map_sub, hPτ, hPγinv, hpνdef, hmkd, hΓdef]
  have hprodR : x0R * ∏ l, (⟨C'.x l, hx'R l⟩ : C'.R) = algebraMap (groundValuationRing k w) C'.R ⟨C'.π, C'.pi_lt.le⟩ :=
    Subtype.ext (by
      have h1 : ((x0R * ∏ l, (⟨C'.x l, hx'R l⟩ : C'.R) : C'.R) : Ω) = C'.x0 * ∏ l, C'.x l := by simp [hx0Rdef]
      rw [h1, C'.prod_eq]; rfl)
  have hπΩ : algebraMap k Ω C'.π ≠ 0 := (map_ne_zero _).2 C'.pi_ne
  have hprodA : ∀ A : C'.R →ₐ[groundValuationRing k w] Ω, A x0R * ∏ l, A ⟨C'.x l, hx'R l⟩ = algebraMap k Ω C'.π := fun A => by
    rw [← map_prod, ← map_mul, hprodR, AlgHom.commutes]; rfl
  have hPx0 : P x0R ≠ 0 := left_ne_zero_of_mul (by rw [hprodA P]; exact hπΩ)
  have hPc1 : ∀ i, w (P (cR i)) = 1 := fun i => hPu _ (hc1 i)
  have hq1 : ∀ i, w (q i) ≤ 1 := fun i => by
    have : q i = P (uR i) - (P (uR i) - q i) := by ring
    rw [this]; exact Valuation.map_sub_le w (hP1 _) ((huq i).trans hδ1)
  set xi := boundaryPositions C'.r (Fin C'.c ⊕ Fin C'.s) with hxidef
  set gE : Unit ⊕ C'.CoordinateIndex → MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k :=
    Sum.elim (fun _ => 1) fun j => mk (gg (e.symm j)) with hgEdef
  set hE : Unit ⊕ C'.CoordinateIndex → MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k :=
    Sum.elim (fun _ => 1) fun j => mk (hh (e.symm j)) with hEdef
  set aE : Unit ⊕ C'.CoordinateIndex → Fin (C'.r + 1) → ℕ :=
    Sum.elim (fun _ _ => 1) fun j => (Fin.cons 0 (a (e.symm j)) : Fin (C'.r + 1) → ℕ) with haEdef
  set bE : Unit ⊕ C'.CoordinateIndex → Fin (C'.r + 1) → ℕ :=
    Sum.elim (fun _ _ => 0) fun j => (Fin.cons 0 (b (e.symm j)) : Fin (C'.r + 1) → ℕ) with hbEdef
  set qE : Unit ⊕ C'.CoordinateIndex → Ω := Sum.elim (fun _ => 1) fun j => q (e.symm j) with hqEdef
  set S := jacobianSchurComplement xi pθ pt pν γ Γ gE hE aE bE qE with hSdef
  have haa : ∀ (z : Fin C'.r → ℕ) o, ((zz z o : ℕ) : Ω) = monomialFactorDeriv xi (Fin.cons 0 z : Fin (C'.r + 1) → ℕ) o := by
    rintro z (_ | l | b')
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inl]; simp [hzzdef]
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inr_inl]; simp [hzzdef]
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inr_inr]; simp [hzzdef]
  have hbb : ∀ o, monomialFactorDeriv (F := Ω) xi (fun _ => 1) o = Sum.elim (fun _ => 1) (fun j => (bN j : Ω)) o := by
    rintro (_ | l | b')
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inl]; simp
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inr_inl]; simp [hbNdef]
    · rw [hxidef, monomialFactorDeriv_boundaryPositions_inr_inr]; simp [hbNdef]
  have hb0 : ∀ o, monomialFactorDeriv (F := Ω) xi (fun _ => 0) o = 0 := fun o => by simp [monomialFactorDeriv]
  have hsch1 : ∀ o, S (.inl ()) o = Sum.elim (fun _ => 1) (fun j => (bN j : Ω)) o := fun o => by
    simp [hSdef, jacobianSchurComplement, hgEdef, hEdef, haEdef, hbEdef, hqEdef, hbb, hb0]
  have hsch : ∀ i o, S (.inr i) o = P (HN (e.symm i) o) + (P (uR (e.symm i)) - q (e.symm i)) *
      P (DR (hh (e.symm i)) o + hR' (e.symm i) * (zz (b (e.symm i)) o : C'.R)) := by
    intro i o
    simp only [hSdef, jacobianSchurComplement, Matrix.of_apply, hgEdef, hEdef, haEdef, hbEdef, hqEdef, Sum.elim_inr, hHNdef, map_add,
      map_sub, map_mul, map_natCast, hPDR, hgRdef, hR'def, hPτ, haa]
    ring
  set Nm : Matrix (Unit ⊕ C'.CoordinateIndex) (Unit ⊕ C'.CoordinateIndex) Ω := Matrix.fromBlocks (1 : Matrix Unit Unit Ω)
    (Matrix.of fun _ j => (bN j : Ω)) (Matrix.of fun i _ => P (HN (e.symm i) (.inl ())))
    (Matrix.of fun i j => P (HN (e.symm i) (.inr j))) with hNmdef
  have hLJ : Matrix.det (Matrix.of fun i j => LR (e.symm i) j) = J := Subtype.ext (by
    have := RingHom.map_det (C'.R.val : C'.R →+* Ω) (Matrix.of fun i j => LR (e.symm i) j)
    rw [show ((Matrix.det (Matrix.of fun i j => LR (e.symm i) j) : C'.R) : Ω) =
      (C'.R.val : C'.R →+* Ω) (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) from rfl, this, hJd,
      ← Matrix.det_reindex_self e (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, hL, Matrix.reindex_apply])
  have hdetN : Nm.det = (∏ i, P (hR' (e.symm i)) * P (cR (e.symm i))) * P J := by
    rw [hNmdef, det_fromBlocks_one_eq_det_sub]
    have e1 : (Matrix.of fun i j => (Matrix.of fun i j => P (HN (e.symm i) (.inr j))) i j -
        P (HN (e.symm i) (.inl ())) * (bN j : Ω)) =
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
      (P : C'.R →+* Ω) (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) from rfl, RingHom.map_det]
    rfl
  have hvh : ∀ i, w (P (hR' i)) = 1 := fun i => hPu _ (by rw [hR'def]; simp only; rw [hcoe]; exact hh1 i)
  have hvρ : w (∏ i, P (hR' (e.symm i)) * P (cR (e.symm i))) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ => by rw [map_mul, hvh, hPc1, one_mul]
  have hvN : w Nm.det = w (P J) := by rw [hdetN, map_mul, hvρ, one_mul]
  have hbN1 : ∀ j, w ((bN j : ℕ) : Ω) ≤ 1 := by rintro (_ | _) <;> simp [hbNdef]
  have hNle : ∀ i j, w (Nm i j) ≤ 1 := by
    rintro (_ | i) (_ | j)
    · simp [hNmdef]
    · simpa [hNmdef] using hbN1 j
    · simpa [hNmdef] using hP1 _
    · simpa [hNmdef] using hP1 _
  have herr : ∀ i j, w (S i j - Nm i j) ≤ δ := by
    rintro (_ | i) o
    · rw [hsch1]; rcases o with _ | j <;> simp [hNmdef]
    · have : S (.inr i) o - Nm (.inr i) o = (P (uR (e.symm i)) - q (e.symm i)) *
          P (DR (hh (e.symm i)) o + hR' (e.symm i) * (zz (b (e.symm i)) o : C'.R)) := by
        rw [hsch]; rcases o with _ | j <;> simp [hNmdef]
      rw [this, map_mul]
      exact (mul_le_mul' (huq _) (hP1 _)).trans (by rw [mul_one])
  have hSle : ∀ i j, w (S i j) ≤ 1 := fun i j => by
    rw [show S i j = Nm i j + (S i j - Nm i j) by ring]
    exact Valuation.map_add_le w (hNle i j) ((herr i j).trans hδ1)
  have hclose : w (S.det - Nm.det) ≤ δ := valuation_det_sub_le w S Nm δ hSle hNle herr
  have hPJsq : w (P J) ^ 2 ≤ w (P J) := pow_le_of_le_one zero_le hPJ1 two_ne_zero
  have hdetv : w S.det = w (P J) := by
    rw [← hvN]; apply Valuation.map_eq_of_sub_lt; rw [hvN]
    exact lt_of_le_of_lt hclose (lt_of_lt_of_le hδ hPJsq)
  have hpt1 : ∀ j, w (pt j) ≤ 1 := fun j => hP1 _
  have hpν1 : ∀ j, w (pν j) ≤ 1 := fun j => hP1 _
  have hh0 : aeval (basePoint pθ pt) Γ = 0 := by rw [hΓdef, ← hPτ, hΓR, map_zero]
  have hγdef' : aeval (basePoint pθ pt) (pderiv (.inl ()) Γ) = γ := by rw [hγdef, hPτ, hΓdef, hmkd]
  have hI1 : HasIntegralCoeffs w (1 : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k) := fun dd => by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  have hiE : ∀ i, w (aeval (basePoint pθ pt) (gE i) - qE i * aeval (basePoint pθ pt) (hE i)) ≤ δ := by
    rintro (_ | i)
    · simp [hgEdef, hEdef, hqEdef]
    · simp only [hgEdef, hEdef, hqEdef, Sum.elim_inr, ← hPτ]
      rw [show aeval τR (gg (e.symm i)) = gR (e.symm i) from rfl, hguh, map_mul,
        show aeval τR (hh (e.symm i)) = hR' (e.symm i) from rfl,
        show P (uR (e.symm i)) * P (hR' (e.symm i)) - q (e.symm i) * P (hR' (e.symm i)) =
          (P (uR (e.symm i)) - q (e.symm i)) * P (hR' (e.symm i)) by ring, map_mul, hvh, mul_one]
      exact huq _
  obtain ⟨y, ee, hy0, hyi, hyb, heb⟩ := exists_solution_monomialEquations_of_henselNewtonMultivariate hH xi pθ pt pν γ
    Γ gE hE aE bE qE δ (hmkI _) (by rintro (_ | i); exacts [hI1, hmkI _]) (by rintro (_ | i); exacts [hI1, hmkI _])
    (hP1 _) hpt1 hpν1 (by rintro (_ | i); exacts [by simp [hqEdef], hq1 _]) hγdef' hγ1 hh0 hiE
    (by rw [← hSdef, hdetv]; exact hδ)
  rw [← hSdef, hdetv] at hyb heb
  have hsmall : ∀ z : Ω, w z * w (P J) ≤ δ → w z < 1 := fun z hz => by
    have h1 : w z * w (P J) < w (P J) * w (P J) := lt_of_le_of_lt hz (by rw [← pow_two]; exact hδ)
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_right h1 zero_le) hPJ1
  have hee : ∀ j, w (ee j) < 1 := fun j => hsmall _ (heb j)
  have hyθ : w (y - pθ) < 1 := hsmall _ hyb
  set T : C'.CoordinateIndex → Ω := fun j => pt (.inr j) + pν (.inr j) * ee (.inr j) with hTdef
  have hpν0 : ∀ j : C'.CoordinateIndex, pν (.inr j) ≠ 0 := by
    rintro (l | b)
    · exact hPx l
    · have : νR (.inr (.inr b)) = 1 := Subtype.ext rfl
      simp [hpνdef, this]
  have hT : ∀ i (f n : C'.R), (f : Ω) = C'.coord i → (n : Ω) = C'.logScale i → w (T i - P f) < w (P n) := by
    intro i f n hf hn
    obtain rfl : f = ⟨C'.coord i, C'.coord_mem i⟩ := Subtype.ext hf
    obtain rfl : n = ⟨C'.logScale i, logScale_mem_ring C' i⟩ := Subtype.ext hn
    have : T i - P ⟨C'.coord i, C'.coord_mem i⟩ = pν (.inr i) * ee (.inr i) := by
      show P ⟨C'.coord i, C'.coord_mem i⟩ + pν (.inr i) * ee (.inr i) - P ⟨C'.coord i, C'.coord_mem i⟩ = _
      ring
    rw [this, map_mul]
    calc w (pν (.inr i)) * w (ee (.inr i)) < w (pν (.inr i)) * 1 :=
          mul_lt_mul_of_pos_left (hee _) ((Valuation.pos_iff w).2 (hpν0 i))
      _ = w (pν (.inr i)) := mul_one _
  obtain ⟨Q', ⟨hQ't, hQ'1⟩, -⟩ := hP L C' Ω w P hPc T hT
  have hQ'le : ∀ f, w (Q' f) ≤ 1 := fun f => by
    rw [show Q' f = P f + (Q' f - P f) by ring]
    exact Valuation.map_add_le w (hP1 f) (hQ'1 f).le
  have hQ'x : ∀ l, Q' ⟨C'.x l, hx'R l⟩ = P ⟨C'.x l, hx'R l⟩ * (1 + ee (.inr (.inl l))) := fun l => by
    rw [hQ't (.inl l) _ rfl, hTdef]
    show P ⟨C'.x l, hx'R l⟩ + P ⟨C'.x l, hx'R l⟩ * ee (.inr (.inl l)) = _
    ring
  have hext : (1 + ee (.inl ())) * ∏ l, (1 + ee (.inr (.inl l))) = 1 := by
    have := hyi (.inl ())
    simp only [hgEdef, hEdef, haEdef, hbEdef, hqEdef, Sum.elim_inl, map_one, one_mul, mul_one, pow_one, pow_zero,
      Finset.prod_const_one, Fin.prod_univ_succ] at this
    simpa [hxidef, boundaryPositions] using this
  have hQ'x0 : Q' x0R = P x0R * (1 + ee (.inl ())) :=
    eq_mul_one_add_of_prod_eq (P x0R) (Q' x0R) (ee (.inl ())) (fun l => P ⟨C'.x l, hx'R l⟩) (fun l => ee (.inr (.inl l)))
      (fun l => hPx l) (by simp only [← hQ'x]; rw [hprodA Q', hprodA P]) hext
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
    have hs1 : ∀ o, w (pt o + pν o * ee o) ≤ 1 := fun o =>
      Valuation.map_add_le w (hpt1 o) (by rw [map_mul]; exact mul_le_one' (hpν1 o) (hee o).le)
    have hev : ∀ (p : MvPolynomial (Unit ⊕ (Unit ⊕ C'.CoordinateIndex)) k) (z : Ω),
        (univariateAt (fun o => pt o + pν o * ee o) p).eval z = aeval (perturbedPoint pt pν z ee) p := fun p z => eval_univariateAt _ p z
    refine eq_of_isRoot_of_valuation_sub_lt_one w (univariateAt (fun o => pt o + pν o * ee o) Γ) (valuation_coeff_univariateAt_le_one w _ hs1 Γ (hmkI _)) _ _
      (hQ'le _) ?_ ?_ ?_ ?_ ?_
    · rw [show y = pθ + (y - pθ) by ring]; exact Valuation.map_add_le w (hP1 _) hyθ.le
    · rw [show y - Q' ⟨θ, hθR⟩ = (y - pθ) - (Q' ⟨θ, hθR⟩ - P ⟨θ, hθR⟩) by rw [hpθdef]; ring]
      exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt hyθ (hQ'1 _))
    · rw [derivative_univariateAt, hev, hΓdef, hmkd, ← hQ'τ]
      exact valuation_apply_eq_one_of_mul_eq_one w Q' hQ'le _ γinv (Subtype.ext (by
        simp only [hγinvdef, Subalgebra.coe_mul, hcoe, OneMemClass.coe_one]; exact mul_inv_cancel₀ hγ0))
    · rw [hev, hΓdef, ← hQ'τ, hΓR, map_zero]
    · rw [hev]; exact hy0
  have hQ'm : ∀ z : Fin C'.r → ℕ, ∏ l, Q' ⟨C'.x l, hx'R l⟩ ^ z l =
      (∏ l, P ⟨C'.x l, hx'R l⟩ ^ z l) * ∏ l, (1 + ee (.inr (.inl l))) ^ z l := fun z => by
    simp only [hQ'x, mul_pow, Finset.prod_mul_distrib]
  have hpr : ∀ z : Fin C'.r → ℕ, ∏ l, (1 + ee (xi l)) ^ (Fin.cons 0 z : Fin (C'.r + 1) → ℕ) l =
      ∏ l, (1 + ee (.inr (.inl l))) ^ z l := fun z => by
    rw [Fin.prod_univ_succ]; simp [hxidef, boundaryPositions]
  have hQ'u : ∀ i, Q' (uR i) * ∏ l, (1 + ee (.inr (.inl l))) ^ a i l = q i * ∏ l, (1 + ee (.inr (.inl l))) ^ b i l := by
    intro i
    have hyi' := hyi (.inr (e i))
    simp only [hgEdef, hEdef, haEdef, hbEdef, hqEdef, Sum.elim_inr, Equiv.symm_apply_apply] at hyi'
    rw [← hyeq, ← hQ'τ, ← hQ'τ, hpr, hpr] at hyi'
    change Q' (gR i) * _ = q i * (Q' (hR' i) * _) at hyi'
    have hh0' : Q' (hR' i) ≠ 0 := fun h0 => by
      have := valuation_apply_eq_one_of_mul_eq_one w Q' hQ'le (hR' i) ⟨(hR' i : Ω)⁻¹, C'.inv_mem_of_valuation_eq_one (hR' i).2 (by rw [hR'def]; simp only; rw [hcoe]; exact hh1 i)⟩
        (Subtype.ext (by
          simp only [Subalgebra.coe_mul, OneMemClass.coe_one]
          refine mul_inv_cancel₀ ?_
          rw [hR'def]; simp only; rw [hcoe]; exact hhne i))
      rw [h0, map_zero] at this; exact zero_ne_one this
    rw [hguh, map_mul] at hyi'
    apply mul_left_cancel₀ hh0'
    linear_combination hyi'
  have hx0 : ∀ l, Q' ⟨C'.x l, hx'R l⟩ ≠ 0 := fun l => by
    rw [hQ'x]
    refine mul_ne_zero (hPx l) fun h0 => ?_
    have := hee (.inr (.inl l))
    rw [show ee (.inr (.inl l)) = -1 by linear_combination h0, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  refine ⟨Q', fun i => ?_, hx0, hQ'1, fun i f n hf hn => ?_⟩
  · rw [hQ'm, hQ'm]
    have := hQ'u i
    simp only [huRdef] at this
    linear_combination (∏ l, P ⟨C'.x l, hx'R l⟩ ^ a i l) * (∏ l, P ⟨C'.x l, hx'R l⟩ ^ b i l) * this
  · obtain rfl : f = ⟨C'.coord i, C'.coord_mem i⟩ := Subtype.ext hf
    obtain rfl : n = ⟨C'.logScale i, logScale_mem_ring C' i⟩ := Subtype.ext hn
    rw [hQ't i _ rfl]
    have : T i - P ⟨C'.coord i, C'.coord_mem i⟩ = pν (.inr i) * ee (.inr i) := by
      show P ⟨C'.coord i, C'.coord_mem i⟩ + pν (.inr i) * ee (.inr i) - P ⟨C'.coord i, C'.coord_mem i⟩ = _
      ring
    rw [this, map_mul, mul_assoc, mul_comm δ]
    exact mul_le_mul' le_rfl (heb (.inr i))

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialEquations
