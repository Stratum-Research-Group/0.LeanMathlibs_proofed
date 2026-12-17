import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonHenselStandardCoordinates
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.IntegralPolynomials

universe u
namespace Desingularization.SemistableReduction.Charts

theorem chartPointLifting_of_newtonHenselSquareSystem {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hS : ChartHasMonicStandardPresentation k Ω w) (hD : DualDerivationsExistUnique k Ω w) (hM : ChartMonomialProperties k Ω w) (hP : ExistsUniquePointOfCoordinates k Ω w)
    (hH : ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] (v : Valuation F ℝ≥0),
      (∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) → Desingularization.SemistableReduction.ImmediateExtensions.NewtonHenselSquareSystem k F v) :
    Desingularization.SemistableReduction.LocalMonomialization.ChartPointLifting k Ω w := by
  classical
  intro K C C' hle hLE J hJ F _ _ _ v P Q δ hPc hPx hQ1 hQδ hδ
  obtain ⟨e, d, τ, hd, hτ, hJd⟩ := hJ
  have hP1 : ∀ f, v (P f) ≤ 1 := fun f => (hPc f).1
  have hv : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1 := fun c hc => by
    have := valuation_eq_one_of_mul_eq_one v P hP1 (algebraMap k C'.R c) (algebraMap k C'.R c⁻¹)
      (by rw [← map_mul, mul_inv_cancel₀ hc, map_one])
    rwa [AlgHom.commutes] at this
  have hPu : ∀ f : C'.R, w (f : Ω) = 1 → v (P f) = 1 := fun f hf => by
    have f0 : (f : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hf; exact zero_ne_one hf
    exact valuation_eq_one_of_mul_eq_one v P hP1 f ⟨(f : Ω)⁻¹, C'.inv_mem f.2 hf⟩ (Subtype.ext (by simp [f0]))
  have hPJ1 : v (P J) ≤ 1 := hP1 J
  have hδ1 : δ ≤ 1 := (le_of_lt hδ).trans (pow_le_one₀ zero_le hPJ1)
  obtain ⟨-, θ, G, -, -, hG0, hG1, hR⟩ := hS K C'
  have hθR : θ ∈ C'.R := by rw [hR]; exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  set τR : Unit ⊕ C'.CoordinateIndex → C'.R := Sum.elim (fun _ => ⟨θ, hθR⟩) fun j => ⟨C'.coordinates j, C'.coordinates_mem j⟩ with hτRdef
  have hτR : ∀ o, (τR o : Ω) = standardCoordinates C' θ o := by rintro (_ | _) <;> rfl
  have hcoe : ∀ p : MvPolynomial (Unit ⊕ C'.CoordinateIndex) k, ((aeval τR p : C'.R) : Ω) = aeval (standardCoordinates C' θ) p := fun p => by
    have := MvPolynomial.comp_aeval_apply (f := τR) (φ := C'.R.val) p
    rw [show ((aeval τR p : C'.R) : Ω) = C'.R.val (aeval τR p) from rfl, this]
    congr 2; funext o; exact hτR o
  set Γ := toMvPolynomial G with hΓdef
  have hΓ : aeval (standardCoordinates C' θ) Γ = 0 := by rw [Desingularization.SemistableReduction.Charts.IntegralPolynomials.aeval_toMvPolynomial]; exact hG0
  have hΓR : aeval τR Γ = 0 := Subtype.ext (by rw [hcoe, hΓ]; rfl)
  have hγΩ : w (aeval (standardCoordinates C' θ) (pderiv (.inl ()) Γ)) = 1 := by
    rw [hΓdef, pderiv_inl_toMvPolynomial, Desingularization.SemistableReduction.Charts.IntegralPolynomials.aeval_toMvPolynomial, ← Polynomial.derivative_map]; exact hG1
  choose u a hu ht hc hc1 using exists_coordinates_eq_mul_prod_pow_of_isDominatedBy hM hle hLE
  choose gg hh hgh hh1 using fun i => exists_eq_aeval_div_aeval hR (hu i)
  have hτK : ∀ o, standardCoordinates C' θ o ∈ K := fun o => C'.mem_field_of_mem_localRing (by rw [← hτR]; exact (τR o).2)
  set τK : Unit ⊕ C'.CoordinateIndex → K := fun o => ⟨standardCoordinates C' θ o, hτK o⟩ with hτKdef
  have hcoeK : ∀ p : MvPolynomial (Unit ⊕ C'.CoordinateIndex) k, ((aeval τK p : K) : Ω) = aeval (standardCoordinates C' θ) p := fun p => by
    have := MvPolynomial.comp_aeval_apply (f := τK) (φ := K.val) p
    rw [show ((aeval τK p : K) : Ω) = K.val (aeval τK p) from rfl, this]; rfl
  have hΓK : aeval τK Γ = 0 := Subtype.ext (by rw [hcoeK, hΓ]; rfl)
  set γΩ := aeval (standardCoordinates C' θ) (pderiv (.inl ()) Γ) with hγΩdef
  have hγ0 : γΩ ≠ 0 := by intro h; rw [h, map_zero] at hγΩ; exact zero_ne_one hγΩ
  have hdf : ∀ (j : C'.CoordinateIndex) (p : MvPolynomial (Unit ⊕ C'.CoordinateIndex) k), d j (aeval τK p) = (aeval (standardCoordinates C' θ) (pderiv (.inr j) p) - aeval (standardCoordinates C' θ) (pderiv (.inl ()) p) *
      (γΩ⁻¹ * aeval (standardCoordinates C' θ) (pderiv (.inr j) Γ))) * C'.logNormalizer j := by
    intro j p
    have := derivation_aeval_eq_of_aeval_eq_zero (d j) τK Γ hΓK γΩ (by rw [hcoeK]) hγ0 j (C'.logNormalizer j) (fun j' => by
      rw [hd j j' _ rfl]; split_ifs with h
      · rw [h]
      · rfl) p
    rw [this, hcoeK, hcoeK, hcoeK]
  set γinv : C'.R := ⟨γΩ⁻¹, C'.inv_mem (by rw [hγΩdef, ← hcoe]; exact (aeval τR _).2) hγΩ⟩ with hγinvdef
  set νR : C'.CoordinateIndex → C'.R := fun j => ⟨C'.logNormalizer j, logNormalizer_mem C' j⟩ with hνRdef
  set DR : MvPolynomial (Unit ⊕ C'.CoordinateIndex) k → C'.CoordinateIndex → C'.R := fun p j =>
    (aeval τR (pderiv (.inr j) p) - aeval τR (pderiv (.inl ()) p) * (γinv * aeval τR (pderiv (.inr j) Γ))) *
      νR j with hDRdef
  have hDR : ∀ p j, (DR p j : Ω) = d j (aeval τK p) := fun p j => by
    rw [hdf]; simp only [hDRdef, hνRdef, hγinvdef, Subalgebra.coe_mul, Subalgebra.coe_sub, hcoe]
  have hnat : ∀ n : ℕ, ((n : C'.R) : Ω) = n := fun n => map_natCast C'.R.val n
  have hnu : ∀ i, C.logNormalizer i ≠ 0 := fun i h0 => by
    have := hc1 i; rw [h0, zero_div, map_zero] at this; exact zero_ne_one this
  have hx'R : ∀ l, C'.x l ∈ C'.R := fun l => (C'.x_mem l).1
  set mR : C.CoordinateIndex → C'.R := fun i => ∏ l, (⟨C'.x l, hx'R l⟩ : C'.R) ^ a i l with hmRdef
  have hmR : ∀ i, (mR i : Ω) = ∏ l, C'.x l ^ a i l := fun i => by simp [hmRdef]
  have hmne : ∀ i, (∏ l, C'.x l ^ a i l) ≠ 0 := fun i => prod_monomialCoordinates_pow_ne_zero C' _
  set uR : C.CoordinateIndex → C'.R := fun i => ⟨u i, hu i⟩ with huRdef
  set cR : C.CoordinateIndex → C'.R := fun i => ⟨C.logNormalizer i / ∏ l, C'.x l ^ a i l, hc i⟩ with hcRdef
  set cinv : C.CoordinateIndex → C'.R := fun i => ⟨(C.logNormalizer i / ∏ l, C'.x l ^ a i l)⁻¹, C'.inv_mem (hc i) (hc1 i)⟩
    with hcinvdef
  set gR : C.CoordinateIndex → C'.R := fun i => aeval τR (gg i) with hgRdef
  set hR' : C.CoordinateIndex → C'.R := fun i => aeval τR (hh i) with hR'def
  have hhne : ∀ i, aeval (standardCoordinates C' θ) (hh i) ≠ 0 := fun i h => by
    have := hh1 i; rw [h, map_zero] at this; exact zero_ne_one this
  have hguh : ∀ i, gR i = uR i * hR' i := fun i => Subtype.ext (by
    simp only [hgRdef, hR'def, huRdef, Subalgebra.coe_mul, hcoe]
    rw [hgh i, div_mul_cancel₀ _ (hhne i)])
  have huK : ∀ i, u i ∈ K := fun i => C'.mem_field_of_mem_localRing (hu i)
  set uK : C.CoordinateIndex → K := fun i => ⟨u i, huK i⟩ with huKdef
  set mK : C.CoordinateIndex → K := fun i => ∏ l, (⟨C'.x l, C'.mem_field_of_mem_localRing (hx'R l)⟩ : K) ^ a i l with hmKdef
  have hmK : ∀ i, (mK i : Ω) = ∏ l, C'.x l ^ a i l := fun i => by simp [hmKdef]
  have hdfac := (hD K C').2 d hd
  set du : C.CoordinateIndex → C'.CoordinateIndex → C'.R := fun i j => ⟨d j (uK i), hdfac.1 j (uK i) (hu i)⟩ with hdudef
  set aaN : C.CoordinateIndex → C'.CoordinateIndex → ℕ := fun i j => ∑ l, if j = Sum.inl l then a i l else 0 with haaNdef
  set NR : C.CoordinateIndex → C'.CoordinateIndex → C'.R := fun i j => du i j + uR i * (aaN i j : C'.R) with hNRdef
  set LR : C.CoordinateIndex → C'.CoordinateIndex → C'.R := fun i j => NR i j * cinv i with hLRdef
  have hdm : ∀ i j, d j (mK i) = (aaN i j : Ω) * (mK i : Ω) := fun i j => by
    rw [hmKdef, derivation_prod_pow_eq (d j) _ (a i) (fun l => if j = Sum.inl l then 1 else 0) (fun l => by
      rw [hd j (.inl l) _ rfl]; split_ifs <;> simp [MonomialChart.logNormalizer, MonomialChart.coordinates])]
    congr 1
    simp only [haaNdef, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_one, mul_zero]
  have hτum : ∀ i, τ i = uK i * mK i := fun i => Subtype.ext (by
    rw [hτ, IntermediateField.coe_mul, hmK]; exact ht i)
  have hgK : ∀ i, aeval τK (gg i) = uK i * aeval τK (hh i) := fun i => Subtype.ext (by
    rw [IntermediateField.coe_mul, hcoeK, hcoeK, ← hcoe, ← hcoe]; exact congrArg Subtype.val (hguh i))
  have hid : ∀ i j, DR (gg i) j - uR i * DR (hh i) j + gR i * (aaN i j : C'.R) = hR' i * NR i j := by
    intro i j
    apply Subtype.ext
    simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, hDR, hgK, Derivation.leibniz,
      Algebra.smul_def, IntermediateField.algebraMap_apply, hNRdef, hdudef, huRdef, hgRdef, hR'def, hcoe,
      hnat]
    rw [← hcoeK, hgK]
    simp only [IntermediateField.coe_mul, huKdef, hcoeK]
    ring
  have hL : ∀ i j, (LR i j : Ω) = d j (τ i) / C.logNormalizer i := by
    intro i j
    have := hnu i
    rw [hτum, Derivation.leibniz, hdm]
    simp only [hLRdef, hNRdef, hcinvdef, hdudef, huRdef, Subalgebra.coe_mul, Subalgebra.coe_add,
      hnat, Algebra.smul_def, IntermediateField.algebraMap_apply, hmK]
    field_simp
    ring
  have hNcL : ∀ i j, NR i j = cR i * LR i j := fun i j => Subtype.ext (by
    simp only [hLRdef, hcRdef, hcinvdef, Subalgebra.coe_mul]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (div_ne_zero (hnu i) (hmne i)), mul_one])
  set pθ : F := P ⟨θ, hθR⟩ with hpθdef
  set pt : C'.CoordinateIndex → F := fun j => P ⟨C'.coordinates j, C'.coordinates_mem j⟩ with hptdef
  set pν : C'.CoordinateIndex → F := fun j => P (νR j) with hpνdef
  have hPτ : ∀ p, P (aeval τR p) = aeval (coordinateBasePoint pθ pt) p := fun p => by
    rw [MvPolynomial.comp_aeval_apply (f := τR) (φ := P) p]
    congr 2; funext o; rcases o with _ | _ <;> rfl
  set γ : F := P (aeval τR (pderiv (.inl ()) Γ)) with hγdef
  have hγ1 : v γ = 1 := hPu _ (by rw [hcoe]; exact hγΩ)
  have hPγinv : P γinv = γ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [hγdef, ← map_mul, ← map_one P]; congr 1
    exact Subtype.ext (by simp only [hγinvdef, Subalgebra.coe_mul, hcoe, OneMemClass.coe_one]; exact inv_mul_cancel₀ hγ0)
  have hPDR : ∀ p j, P (DR p j) = (aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) p) - aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) p) *
      (γ⁻¹ * aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) Γ))) * pν j := by
    intro p j; simp only [hDRdef, map_mul, map_sub, hPτ, hPγinv, hpνdef]
  set tC : C.CoordinateIndex → C.R := fun i => ⟨C.coordinates i, C.coordinates_mem i⟩ with htCdef
  set q : C.CoordinateIndex → F := fun i => Q (tC i) / P (mR i) with hqdef
  have hPm0 : ∀ i, P (mR i) ≠ 0 := fun i => by
    simp only [hmRdef, map_prod, map_pow]
    exact Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hPx l _ rfl)
  have hPtum : ∀ i, P ⟨C.coordinates i, hle (C.coordinates_mem i)⟩ = P (uR i) * P (mR i) := fun i => by
    rw [← map_mul]; congr 1; exact Subtype.ext (by rw [Subalgebra.coe_mul, hmR]; exact ht i)
  have hPnu : ∀ i, P ⟨C.logNormalizer i, hle (logNormalizer_mem C i)⟩ = P (cR i) * P (mR i) := fun i => by
    rw [← map_mul]; congr 1
    exact Subtype.ext (by rw [Subalgebra.coe_mul, hmR]; simp only [hcRdef]; rw [div_mul_cancel₀ _ (hmne i)])
  have hPc1 : ∀ i, v (P (cR i)) = 1 := fun i => hPu _ (hc1 i)
  have huq : ∀ i, v (P (uR i) - q i) ≤ δ := by
    intro i
    have h1 := hQδ i (tC i) ⟨C.logNormalizer i, logNormalizer_mem C i⟩ rfl rfl
    have e1 : P (uR i) - q i = -(Q (tC i) - P ⟨C.coordinates i, hle (C.coordinates_mem i)⟩) / P (mR i) := by
      rw [hPtum, hqdef]; field_simp [hPm0 i]; ring
    rw [e1, map_div₀, Valuation.map_neg]
    rw [hPnu, map_mul, hPc1, one_mul] at h1
    have hm0 : 0 < v (P (mR i)) := (Valuation.pos_iff v).2 (hPm0 i)
    exact (div_le_iff₀ hm0).2 h1
  have hq1 : ∀ i, v (q i) ≤ 1 := fun i => by
    have : q i = P (uR i) - (P (uR i) - q i) := by ring
    rw [this]; exact Valuation.map_sub_le v (hP1 _) ((huq i).trans hδ1)
  set gE : C'.CoordinateIndex → MvPolynomial (Unit ⊕ C'.CoordinateIndex) k := fun j => gg (e.symm j) with hgEdef
  set hE : C'.CoordinateIndex → MvPolynomial (Unit ⊕ C'.CoordinateIndex) k := fun j => hh (e.symm j) with hEdef
  set aE : C'.CoordinateIndex → Fin C'.r → ℕ := fun j => a (e.symm j) with haEdef
  set qE : C'.CoordinateIndex → F := fun j => q (e.symm j) with hqEdef
  set S := schurComplement (Sum.inl : Fin C'.r → C'.CoordinateIndex) pθ pt pν γ Γ gE hE aE qE with hSdef
  have haa : ∀ i j, ((aaN i j : ℕ) : F) = monomialFactorDeriv (Sum.inl : Fin C'.r → C'.CoordinateIndex) (a i) j := fun i j => by
    simp only [haaNdef, monomialFactorDeriv, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    exact Finset.sum_congr rfl fun l _ => by simp only [eq_comm]
  have hsch : ∀ i j, S i j = P (hR' (e.symm i)) * P (cR (e.symm i)) * P (LR (e.symm i) j) +
      (P (uR (e.symm i)) - q (e.symm i)) * P (DR (hh (e.symm i)) j) := by
    intro i j
    have h := congrArg P (hid (e.symm i) j)
    rw [hNcL] at h
    simp only [map_add, map_sub, map_mul, map_natCast, hPDR, hgRdef, hR'def, hPτ, haa] at h
    simp only [hSdef, schurComplement, Matrix.of_apply, hgEdef, hEdef, haEdef, hqEdef, hPDR, hR'def, hPτ]
    linear_combination h
  set Nm : Matrix C'.CoordinateIndex C'.CoordinateIndex F := Matrix.of fun i j =>
    P (hR' (e.symm i)) * P (cR (e.symm i)) * P (LR (e.symm i) j) with hNmdef
  have hLJ : Matrix.det (Matrix.of fun i j => LR (e.symm i) j) = J := Subtype.ext (by
    have := RingHom.map_det (C'.R.val : C'.R →+* Ω) (Matrix.of fun i j => LR (e.symm i) j)
    rw [show ((Matrix.det (Matrix.of fun i j => LR (e.symm i) j) : C'.R) : Ω) =
      (C'.R.val : C'.R →+* Ω) (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) from rfl, this, hJd,
      ← Matrix.det_reindex_self e (Matrix.of fun i j => d (e j) (τ i) / C.logNormalizer i)]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, hL, Matrix.reindex_apply])
  have hdetN : Nm.det = (∏ i, P (hR' (e.symm i)) * P (cR (e.symm i))) * P J := by
    rw [show Nm = Matrix.of fun i j => (fun i => P (hR' (e.symm i)) * P (cR (e.symm i))) i *
      (Matrix.of fun i j => P (LR (e.symm i) j)) i j from rfl, Matrix.det_mul_column, ← hLJ]
    congr 1
    rw [show P (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) =
      (P : C'.R →+* F) (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) from rfl, RingHom.map_det]
    rfl
  have hvh : ∀ i, v (P (hR' i)) = 1 := fun i => hPu _ (by rw [hR'def]; simp only; rw [hcoe]; exact hh1 i)
  have hvρ : v (∏ i, P (hR' (e.symm i)) * P (cR (e.symm i))) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ => by rw [map_mul, hvh, hPc1, one_mul]
  have hvN : v Nm.det = v (P J) := by rw [hdetN, map_mul, hvρ, one_mul]
  have hNle : ∀ i j, v (Nm i j) ≤ 1 := fun i j => by
    simp only [hNmdef, Matrix.of_apply, map_mul]
    exact mul_le_one' (mul_le_one' (hP1 _) (hP1 _)) (hP1 _)
  have herr : ∀ i j, v (S i j - Nm i j) ≤ δ := fun i j => by
    rw [hsch, hNmdef, Matrix.of_apply, add_sub_cancel_left, map_mul]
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
  have hh0 : aeval (coordinateBasePoint pθ pt) Γ = 0 := by rw [← hPτ, hΓR, map_zero]
  have hγdef' : aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) Γ) = γ := by rw [hγdef, hPτ]
  have hiE : ∀ i, v (aeval (coordinateBasePoint pθ pt) (gE i) - qE i * aeval (coordinateBasePoint pθ pt) (hE i)) ≤ δ := fun i => by
    simp only [hgEdef, hEdef, hqEdef, ← hPτ]
    rw [show aeval τR (gg (e.symm i)) = gR (e.symm i) from rfl, hguh, map_mul,
      show aeval τR (hh (e.symm i)) = hR' (e.symm i) from rfl,
      show P (uR (e.symm i)) * P (hR' (e.symm i)) - q (e.symm i) * P (hR' (e.symm i)) =
        (P (uR (e.symm i)) - q (e.symm i)) * P (hR' (e.symm i)) by ring, map_mul, hvh, mul_one]
    exact huq _
  obtain ⟨y, ee, hy0, hyi, hyb, heb⟩ := exists_solution_of_lt_det_schurComplement_sq (hH F v hv) hv (Sum.inl : Fin C'.r → C'.CoordinateIndex) pθ pt pν γ
    Γ gE hE aE qE δ (hP1 _) hpt1 hpν1 (fun i => hq1 _) hγdef' hγ1 hh0 hiE (by rw [← hSdef, hdetv]; exact hδ)
  rw [← hSdef, hdetv] at hyb heb
  have hsmall : ∀ z : F, v z * v (P J) ≤ δ → v z < 1 := fun z hz => by
    have h1 : v z * v (P J) < v (P J) * v (P J) := lt_of_le_of_lt hz (by rw [← pow_two]; exact hδ)
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_right h1 zero_le) hPJ1
  have hee : ∀ j, v (ee j) < 1 := fun j => hsmall _ (heb j)
  have hyθ : v (y - pθ) < 1 := hsmall _ hyb
  set T : C'.CoordinateIndex → F := fun j => pt j + pν j * ee j with hTdef
  have hTP : ∀ j, v (T j - pt j) < 1 := fun j => by
    rw [hTdef]; simp only [add_sub_cancel_left, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hpν1 j)) (hee j)
  have hT : ∀ i (f : C'.R), (f : Ω) = C'.coordinates i → v (T i - P f) < 1 := by
    intro i f hf
    obtain rfl : f = ⟨C'.coordinates i, C'.coordinates_mem i⟩ := Subtype.ext hf
    exact hTP i
  obtain ⟨Q', ⟨hQ't, hQ'1⟩, -⟩ := hP K C' F v P hPc T hT
  have hQ'le : ∀ f, v (Q' f) ≤ 1 := fun f => by
    rw [show Q' f = P f + (Q' f - P f) by ring]
    exact Valuation.map_add_le v (hP1 f) (hQ'1 f).le
  have hQ'τ : ∀ p, Q' (aeval τR p) = aeval (scaledPoint pt pν (Q' ⟨θ, hθR⟩) ee) p := fun p => by
    rw [MvPolynomial.comp_aeval_apply (f := τR) (φ := Q') p]
    congr 2; funext o; rcases o with _ | j
    · rfl
    · exact hQ't j _ rfl
  have hT1 : ∀ j, v (T j) ≤ 1 := fun j => by
    rw [show T j = pt j + (T j - pt j) by ring]; exact Valuation.map_add_le v (hpt1 j) (hTP j).le
  have hyeq : Q' ⟨θ, hθR⟩ = y := by
    have hev : ∀ z, (G.map (aeval T).toRingHom).eval z = aeval (scaledPoint pt pν z ee) Γ := fun z => by
      rw [hΓdef, Desingularization.SemistableReduction.Charts.IntegralPolynomials.aeval_toMvPolynomial]; rfl
    have hevd : ∀ z, (Polynomial.derivative (G.map (aeval T).toRingHom)).eval z =
        aeval (scaledPoint pt pν z ee) (pderiv (.inl ()) Γ) := fun z => by
      rw [hΓdef, pderiv_inl_toMvPolynomial, Desingularization.SemistableReduction.Charts.IntegralPolynomials.aeval_toMvPolynomial, Polynomial.derivative_map]; rfl
    refine eq_of_eval_eq_zero_of_valuation_sub_lt_one v (G.map (aeval T).toRingHom) (fun n => ?_) _ _ (hQ'le _) ?_ ?_ ?_ ?_ ?_
    · rw [Polynomial.coeff_map]; exact valuation_aeval_le_one v hv T hT1 _
    · rw [show y = pθ + (y - pθ) by ring]; exact Valuation.map_add_le v (hP1 _) hyθ.le
    · rw [show y - Q' ⟨θ, hθR⟩ = (y - pθ) - (Q' ⟨θ, hθR⟩ - P ⟨θ, hθR⟩) by rw [hpθdef]; ring]
      exact lt_of_le_of_lt (Valuation.map_sub v _ _) (max_lt hyθ (hQ'1 _))
    · rw [hevd, ← hQ'τ]
      exact valuation_eq_one_of_mul_eq_one v Q' hQ'le _ γinv (Subtype.ext (by
        simp only [hγinvdef, Subalgebra.coe_mul, hcoe, OneMemClass.coe_one]; exact mul_inv_cancel₀ hγ0))
    · rw [hev, ← hQ'τ, hΓR, map_zero]
    · rw [hev]; exact hy0
  have hQ'x : ∀ l, Q' ⟨C'.x l, hx'R l⟩ = P ⟨C'.x l, hx'R l⟩ * (1 + ee (.inl l)) := fun l => by
    rw [hQ't (.inl l) _ rfl, hTdef]
    show P ⟨C'.x l, hx'R l⟩ + P ⟨C'.x l, hx'R l⟩ * ee (.inl l) = _
    ring
  have hQ'm : ∀ i, Q' (mR i) = P (mR i) * ∏ l, (1 + ee (.inl l)) ^ a i l := fun i => by
    simp only [hmRdef, map_prod, map_pow, hQ'x, mul_pow, Finset.prod_mul_distrib]
  have hQ'tC : ∀ i : C.CoordinateIndex, Q' ⟨C.coordinates i, hle (C.coordinates_mem i)⟩ = Q (tC i) := by
    intro i
    have hyi' := hyi (e i)
    simp only [hgEdef, hEdef, haEdef, hqEdef, Equiv.symm_apply_apply] at hyi'
    rw [← hyeq, ← hQ'τ, ← hQ'τ] at hyi'
    change Q' (gR i) * _ = q i * Q' (hR' i) at hyi'
    have hh0' : Q' (hR' i) ≠ 0 := fun h0 => by
      have := valuation_eq_one_of_mul_eq_one v Q' hQ'le (hR' i) ⟨(hR' i : Ω)⁻¹, C'.inv_mem (hR' i).2 (by rw [hR'def]; simp only; rw [hcoe]; exact hh1 i)⟩
        (Subtype.ext (by
          simp only [Subalgebra.coe_mul, OneMemClass.coe_one]
          refine mul_inv_cancel₀ ?_
          rw [hR'def]; simp only; rw [hcoe]; exact hhne i))
      rw [h0, map_zero] at this; exact zero_ne_one this
    have htm : (⟨C.coordinates i, hle (C.coordinates_mem i)⟩ : C'.R) = uR i * mR i :=
      Subtype.ext (by rw [Subalgebra.coe_mul, hmR]; exact ht i)
    rw [htm, map_mul, hQ'm]
    apply mul_right_cancel₀ hh0'
    rw [hguh, map_mul] at hyi'
    have : Q (tC i) = q i * P (mR i) := by rw [hqdef]; field_simp [hPm0 i]
    rw [this]
    linear_combination (P (mR i)) * hyi'
  have hPC : IsCentred v C (P.comp (Subalgebra.inclusion hle)) := fun f => hPc ⟨f, hle f.2⟩
  have hcoord : ∀ i (f : C.R), (f : Ω) = C.coordinates i → f = tC i := fun i f hf => Subtype.ext hf
  obtain ⟨Q₀, -, hQ₀u⟩ := hP K C F v (P.comp (Subalgebra.inclusion hle)) hPC (fun i => Q (tC i))
    (fun i f hf => by obtain rfl := hcoord i f hf; exact hQ1 _)
  have h1 := hQ₀u Q ⟨fun i f hf => by rw [hcoord i f hf], fun f => hQ1 f⟩
  have h2 := hQ₀u (Q'.comp (Subalgebra.inclusion hle))
    ⟨fun i f hf => by obtain rfl := hcoord i f hf; exact hQ'tC i, fun f => hQ'1 ⟨f, hle f.2⟩⟩
  refine ⟨Q', fun f => ?_, hQ'1, fun i f n hf hn => ?_⟩
  · have := congrArg (fun φ : C.R →ₐ[k] F => φ f) (h2.trans h1.symm)
    exact this
  · obtain rfl : f = ⟨C'.coordinates i, C'.coordinates_mem i⟩ := Subtype.ext hf
    obtain rfl : n = νR i := Subtype.ext hn
    rw [hQ't i _ rfl, hTdef]
    simp only [hptdef, add_sub_cancel_left, map_mul, hpνdef]
    rw [mul_assoc, mul_comm δ]
    exact mul_le_mul' le_rfl (heb i)

end Desingularization.SemistableReduction.Charts
