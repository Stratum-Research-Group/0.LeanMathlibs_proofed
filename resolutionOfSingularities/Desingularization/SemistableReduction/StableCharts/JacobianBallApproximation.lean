import Desingularization.SemistableReduction.StableCharts.NewtonHenselSquareSystem
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.Charts.IntegralPolynomials

universe u
namespace Desingularization.SemistableReduction.FormalFlows.BallLemma

theorem exists_point_near_of_dist_lt_jacobian_sq {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [IsAlgClosed Ω]
    (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hS : ChartHasMonicStandardPresentation k Ω w) (hD : DualDerivationsExistUnique k Ω w) (hP : ExistsUniquePointOfCoordinates k Ω w) (hH : Desingularization.SemistableReduction.ImmediateExtensions.NewtonHenselSquareSystem k Ω w)
    {L : IntermediateField k Ω} (C' : MonomialChart w L) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ C'.CoordinateIndex) (d : C'.CoordinateIndex → Derivation k L Ω) (hd : C'.IsDualDerivationBasis d)
    (τ ν : ι → L) (u c : ι → Ω) (a b : ι → Fin C'.r → ℕ)
    (hu : ∀ i, u i ∈ C'.R) (hc : ∀ i, c i ∈ C'.R) (hc1 : ∀ i, w (c i) = 1)
    (ht : ∀ i, (τ i : Ω) * ∏ l, C'.x l ^ b i l = u i * ∏ l, C'.x l ^ a i l)
    (hn : ∀ i, (ν i : Ω) * ∏ l, C'.x l ^ b i l = c i * ∏ l, C'.x l ^ a i l)
    (J : C'.R) (hJd : (J : Ω) = Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)))
    (P : C'.R →ₐ[k] Ω) (hPc : ∀ f : C'.R, w (P f) ≤ 1 ∧ (w f < 1 → w (P f) < 1))
    (hPx : ∀ l, P ⟨C'.x l, (C'.x_mem l).1⟩ ≠ 0)
    (q : ι → Ω) (δ : ℝ≥0) (huq : ∀ i, w (P ⟨u i, hu i⟩ - q i) ≤ δ) (hδ : δ < w (P J) ^ 2) :
    ∃ Q' : C'.R →ₐ[k] Ω, (∀ i, Q' ⟨u i, hu i⟩ * (∏ l, Q' ⟨C'.x l, (C'.x_mem l).1⟩ ^ a i l) *
        ∏ l, P ⟨C'.x l, (C'.x_mem l).1⟩ ^ b i l =
        q i * (∏ l, P ⟨C'.x l, (C'.x_mem l).1⟩ ^ a i l) * ∏ l, Q' ⟨C'.x l, (C'.x_mem l).1⟩ ^ b i l) ∧
      (∀ l, Q' ⟨C'.x l, (C'.x_mem l).1⟩ ≠ 0) ∧ (∀ f, w (Q' f - P f) < 1) ∧
      ∀ i (f n : C'.R), (f : Ω) = C'.coordinates i → (n : Ω) = C'.logNormalizer i → w (Q' f - P f) * w (P J) ≤ δ * w (P n) := by
  classical
  have hP1 : ∀ f, w (P f) ≤ 1 := fun f => (hPc f).1
  have hPu : ∀ f : C'.R, w (f : Ω) = 1 → w (P f) = 1 := fun f hf => by
    have f0 : (f : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hf; exact zero_ne_one hf
    exact valuation_eq_one_of_mul_eq_one w P hP1 f ⟨(f : Ω)⁻¹, C'.inv_mem f.2 hf⟩ (Subtype.ext (by simp [f0]))
  have hPJ1 : w (P J) ≤ 1 := hP1 J
  have hδ1 : δ ≤ 1 := (le_of_lt hδ).trans (pow_le_one₀ zero_le hPJ1)
  obtain ⟨-, θ, G, -, -, hG0, hG1, hR⟩ := hS L C'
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
  choose gg hh hgh hh1 using fun i => exists_eq_aeval_div_aeval hR (hu i)
  have hτK : ∀ o, standardCoordinates C' θ o ∈ L := fun o => C'.mem_field_of_mem_localRing (by rw [← hτR]; exact (τR o).2)
  set τK : Unit ⊕ C'.CoordinateIndex → L := fun o => ⟨standardCoordinates C' θ o, hτK o⟩ with hτKdef
  have hcoeK : ∀ p : MvPolynomial (Unit ⊕ C'.CoordinateIndex) k, ((aeval τK p : L) : Ω) = aeval (standardCoordinates C' θ) p := fun p => by
    have := MvPolynomial.comp_aeval_apply (f := τK) (φ := L.val) p
    rw [show ((aeval τK p : L) : Ω) = L.val (aeval τK p) from rfl, this]; rfl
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
  have hx'R : ∀ l, C'.x l ∈ C'.R := fun l => (C'.x_mem l).1
  set mA : ι → C'.R := fun i => ∏ l, (⟨C'.x l, hx'R l⟩ : C'.R) ^ a i l with hmAdef
  set mB : ι → C'.R := fun i => ∏ l, (⟨C'.x l, hx'R l⟩ : C'.R) ^ b i l with hmBdef
  have hmA : ∀ i, (mA i : Ω) = ∏ l, C'.x l ^ a i l := fun i => by simp [hmAdef]
  have hmB : ∀ i, (mB i : Ω) = ∏ l, C'.x l ^ b i l := fun i => by simp [hmBdef]
  have hmne : ∀ (z : Fin C'.r → ℕ), (∏ l, C'.x l ^ z l) ≠ 0 := fun z => prod_monomialCoordinates_pow_ne_zero C' _
  have hc0 : ∀ i, c i ≠ 0 := fun i h0 => by have := hc1 i; rw [h0, map_zero] at this; exact zero_ne_one this
  have hν0 : ∀ i, (ν i : Ω) ≠ 0 := fun i h0 => by
    have := hn i; rw [h0, zero_mul] at this
    exact mul_ne_zero (hc0 i) (hmne _) this.symm
  set uR : ι → C'.R := fun i => ⟨u i, hu i⟩ with huRdef
  set cR : ι → C'.R := fun i => ⟨c i, hc i⟩ with hcRdef
  set cinv : ι → C'.R := fun i => ⟨(c i)⁻¹, C'.inv_mem (hc i) (hc1 i)⟩ with hcinvdef
  set gR : ι → C'.R := fun i => aeval τR (gg i) with hgRdef
  set hR' : ι → C'.R := fun i => aeval τR (hh i) with hR'def
  have hhne : ∀ i, aeval (standardCoordinates C' θ) (hh i) ≠ 0 := fun i h => by
    have := hh1 i; rw [h, map_zero] at this; exact zero_ne_one this
  have hguh : ∀ i, gR i = uR i * hR' i := fun i => Subtype.ext (by
    simp only [hgRdef, hR'def, huRdef, Subalgebra.coe_mul, hcoe]
    rw [hgh i, div_mul_cancel₀ _ (hhne i)])
  have huK : ∀ i, u i ∈ L := fun i => C'.mem_field_of_mem_localRing (hu i)
  set uK : ι → L := fun i => ⟨u i, huK i⟩ with huKdef
  set mAK : ι → L := fun i => ∏ l, (⟨C'.x l, C'.mem_field_of_mem_localRing (hx'R l)⟩ : L) ^ a i l with hmAKdef
  set mBK : ι → L := fun i => ∏ l, (⟨C'.x l, C'.mem_field_of_mem_localRing (hx'R l)⟩ : L) ^ b i l with hmBKdef
  have hmAK : ∀ i, (mAK i : Ω) = ∏ l, C'.x l ^ a i l := fun i => by simp [hmAKdef]
  have hmBK : ∀ i, (mBK i : Ω) = ∏ l, C'.x l ^ b i l := fun i => by simp [hmBKdef]
  have hdfac := (hD L C').2 d hd
  set du : ι → C'.CoordinateIndex → C'.R := fun i j => ⟨d j (uK i), hdfac.1 j (uK i) (hu i)⟩ with hdudef
  set aaA : ι → C'.CoordinateIndex → ℕ := fun i j => ∑ l, if j = Sum.inl l then a i l else 0 with haaAdef
  set aaB : ι → C'.CoordinateIndex → ℕ := fun i j => ∑ l, if j = Sum.inl l then b i l else 0 with haaBdef
  set NR : ι → C'.CoordinateIndex → C'.R := fun i j => du i j + uR i * (aaA i j : C'.R) - uR i * (aaB i j : C'.R) with hNRdef
  set LR : ι → C'.CoordinateIndex → C'.R := fun i j => NR i j * cinv i with hLRdef
  have hdm : ∀ (z : Fin C'.r → ℕ) j, d j (∏ l, (⟨C'.x l, C'.mem_field_of_mem_localRing (hx'R l)⟩ : L) ^ z l) =
      ((∑ l, if j = Sum.inl l then z l else 0 : ℕ) : Ω) * (((∏ l, (⟨C'.x l, C'.mem_field_of_mem_localRing (hx'R l)⟩ : L) ^ z l : L)) : Ω) := fun z j => by
    rw [derivation_prod_pow_eq (d j) _ z (fun l => if j = Sum.inl l then 1 else 0) (fun l => by
      rw [hd j (.inl l) _ rfl]; split_ifs <;> simp [MonomialChart.logNormalizer])]
    congr 1
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_one, mul_zero]
  have hτm : ∀ i, τ i * mBK i = uK i * mAK i := fun i => Subtype.ext (by
    rw [IntermediateField.coe_mul, IntermediateField.coe_mul, hmAK, hmBK]; exact ht i)
  have hgK : ∀ i, aeval τK (gg i) = uK i * aeval τK (hh i) := fun i => Subtype.ext (by
    rw [IntermediateField.coe_mul, hcoeK, hcoeK, ← hcoe, ← hcoe]; exact congrArg Subtype.val (hguh i))
  have hid : ∀ i j, DR (gg i) j - uR i * DR (hh i) j + gR i * (aaA i j : C'.R) - uR i * hR' i * (aaB i j : C'.R) =
      hR' i * NR i j := by
    intro i j
    apply Subtype.ext
    simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, hDR, hgK, Derivation.leibniz,
      Algebra.smul_def, IntermediateField.algebraMap_apply, hNRdef, hdudef, huRdef, hgRdef, hR'def, hcoe,
      hnat]
    rw [← hcoeK, hgK]
    simp only [IntermediateField.coe_mul, huKdef, hcoeK]
    ring
  have hL : ∀ i j, (LR i j : Ω) = d j (τ i) / ν i := by
    intro i j
    have h1 := congrArg (d j) (hτm i)
    have hdA : d j (mAK i) = (aaA i j : Ω) * (mAK i : Ω) := hdm (a i) j
    have hdB : d j (mBK i) = (aaB i j : Ω) * (mBK i : Ω) := hdm (b i) j
    rw [Derivation.leibniz, Derivation.leibniz, hdA, hdB] at h1
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at h1
    have hA0 := hmne (a i); have hB0 := hmne (b i)
    rw [hmAK, hmBK] at h1
    have hn' := hn i
    rw [eq_div_iff (hν0 i)]
    simp only [hLRdef, hNRdef, hcinvdef, hdudef, huRdef, Subalgebra.coe_mul, Subalgebra.coe_add,
      Subalgebra.coe_sub, hnat, haaAdef, haaBdef]
    have hνe : (ν i : Ω) = c i * (∏ l, C'.x l ^ a i l) / ∏ l, C'.x l ^ b i l := by
      rw [eq_div_iff hB0]; exact hn'
    have hde : d j (τ i) = (d j (uK i) + u i * (aaA i j : Ω) - u i * (aaB i j : Ω)) * (∏ l, C'.x l ^ a i l) /
        ∏ l, C'.x l ^ b i l := by
      rw [eq_div_iff hB0]
      have ht' := ht i
      simp only [huKdef] at h1 ⊢
      linear_combination h1 - (aaB i j : Ω) * ht'
    rw [hνe, hde]
    have := hc0 i
    simp only [haaAdef, haaBdef]
    field_simp
  have hNcL : ∀ i j, NR i j = cR i * LR i j := fun i j => Subtype.ext (by
    simp only [hLRdef, hcRdef, hcinvdef, Subalgebra.coe_mul]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one])
  set pθ : Ω := P ⟨θ, hθR⟩ with hpθdef
  set pt : C'.CoordinateIndex → Ω := fun j => P ⟨C'.coordinates j, C'.coordinates_mem j⟩ with hptdef
  set pν : C'.CoordinateIndex → Ω := fun j => P (νR j) with hpνdef
  have hPτ : ∀ p, P (aeval τR p) = aeval (coordinateBasePoint pθ pt) p := fun p => by
    rw [MvPolynomial.comp_aeval_apply (f := τR) (φ := P) p]
    congr 2; funext o; rcases o with _ | _ <;> rfl
  set γ : Ω := P (aeval τR (pderiv (.inl ()) Γ)) with hγdef
  have hγ1 : w γ = 1 := hPu _ (by rw [hcoe]; exact hγΩ)
  have hγ0' : γ ≠ 0 := by intro h; rw [h, map_zero] at hγ1; exact zero_ne_one hγ1
  have hPγinv : P γinv = γ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [hγdef, ← map_mul, ← map_one P]; congr 1
    exact Subtype.ext (by simp only [hγinvdef, Subalgebra.coe_mul, hcoe, OneMemClass.coe_one]; exact inv_mul_cancel₀ hγ0)
  have hPDR : ∀ p j, P (DR p j) = (aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) p) - aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) p) *
      (γ⁻¹ * aeval (coordinateBasePoint pθ pt) (pderiv (.inr j) Γ))) * pν j := by
    intro p j; simp only [hDRdef, map_mul, map_sub, hPτ, hPγinv, hpνdef]
  have hPc1 : ∀ i, w (P (cR i)) = 1 := fun i => hPu _ (hc1 i)
  have hq1 : ∀ i, w (q i) ≤ 1 := fun i => by
    have : q i = P (uR i) - (P (uR i) - q i) := by ring
    rw [this]; exact Valuation.map_sub_le w (hP1 _) ((huq i).trans hδ1)
  set gE : C'.CoordinateIndex → MvPolynomial (Unit ⊕ C'.CoordinateIndex) k := fun j => gg (e.symm j) with hgEdef
  set hE : C'.CoordinateIndex → MvPolynomial (Unit ⊕ C'.CoordinateIndex) k := fun j => hh (e.symm j) with hEdef
  set aE : C'.CoordinateIndex → Fin C'.r → ℕ := fun j => a (e.symm j) with haEdef
  set bE : C'.CoordinateIndex → Fin C'.r → ℕ := fun j => b (e.symm j) with hbEdef
  set qE : C'.CoordinateIndex → Ω := fun j => q (e.symm j) with hqEdef
  set S := jacobianSchurComplement (Sum.inl : Fin C'.r → C'.CoordinateIndex) pθ pt pν γ Γ gE hE aE bE qE with hSdef
  have haa : ∀ (z : Fin C'.r → ℕ) j, (((∑ l, if j = Sum.inl l then z l else 0 : ℕ) : ℕ) : Ω) =
      monomialFactorDeriv (Sum.inl : Fin C'.r → C'.CoordinateIndex) z j := fun z j => by
    simp only [monomialFactorDeriv, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    exact Finset.sum_congr rfl fun l _ => by simp only [eq_comm]
  have hsch : ∀ i j, S i j = P (hR' (e.symm i)) * P (cR (e.symm i)) * P (LR (e.symm i) j) +
      (P (uR (e.symm i)) - q (e.symm i)) * P (DR (hh (e.symm i)) j + hR' (e.symm i) * (aaB (e.symm i) j : C'.R)) := by
    intro i j
    have h := congrArg P (hid (e.symm i) j)
    rw [hNcL] at h
    simp only [map_add, map_sub, map_mul, map_natCast, hPDR, hgRdef, hR'def, hPτ, haaAdef, haaBdef, haa] at h
    simp only [hSdef, jacobianSchurComplement, Matrix.of_apply, hgEdef, hEdef, haEdef, hbEdef, hqEdef, hPDR, hR'def, hPτ,
      map_add, map_mul, map_natCast, haaBdef, haa]
    linear_combination h
  set Nm : Matrix C'.CoordinateIndex C'.CoordinateIndex Ω := Matrix.of fun i j =>
    P (hR' (e.symm i)) * P (cR (e.symm i)) * P (LR (e.symm i) j) with hNmdef
  have hLJ : Matrix.det (Matrix.of fun i j => LR (e.symm i) j) = J := Subtype.ext (by
    have := RingHom.map_det (C'.R.val : C'.R →+* Ω) (Matrix.of fun i j => LR (e.symm i) j)
    rw [show ((Matrix.det (Matrix.of fun i j => LR (e.symm i) j) : C'.R) : Ω) =
      (C'.R.val : C'.R →+* Ω) (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) from rfl, this, hJd,
      ← Matrix.det_reindex_self e (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, hL, Matrix.reindex_apply])
  have hdetN : Nm.det = (∏ i, P (hR' (e.symm i)) * P (cR (e.symm i))) * P J := by
    rw [show Nm = Matrix.of fun i j => (fun i => P (hR' (e.symm i)) * P (cR (e.symm i))) i *
      (Matrix.of fun i j => P (LR (e.symm i) j)) i j from rfl, Matrix.det_mul_column, ← hLJ]
    congr 1
    rw [show P (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) =
      (P : C'.R →+* Ω) (Matrix.det (Matrix.of fun i j => LR (e.symm i) j)) from rfl, RingHom.map_det]
    rfl
  have hvh : ∀ i, w (P (hR' i)) = 1 := fun i => hPu _ (by rw [hR'def]; simp only; rw [hcoe]; exact hh1 i)
  have hvρ : w (∏ i, P (hR' (e.symm i)) * P (cR (e.symm i))) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ => by rw [map_mul, hvh, hPc1, one_mul]
  have hvN : w Nm.det = w (P J) := by rw [hdetN, map_mul, hvρ, one_mul]
  have hNle : ∀ i j, w (Nm i j) ≤ 1 := fun i j => by
    simp only [hNmdef, Matrix.of_apply, map_mul]
    exact mul_le_one' (mul_le_one' (hP1 _) (hP1 _)) (hP1 _)
  have herr : ∀ i j, w (S i j - Nm i j) ≤ δ := fun i j => by
    rw [hsch, hNmdef, Matrix.of_apply, add_sub_cancel_left, map_mul]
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
  have hh0 : aeval (coordinateBasePoint pθ pt) Γ = 0 := by rw [← hPτ, hΓR, map_zero]
  have hγdef' : aeval (coordinateBasePoint pθ pt) (pderiv (.inl ()) Γ) = γ := by rw [hγdef, hPτ]
  have hiE : ∀ i, w (aeval (coordinateBasePoint pθ pt) (gE i) - qE i * aeval (coordinateBasePoint pθ pt) (hE i)) ≤ δ := fun i => by
    simp only [hgEdef, hEdef, hqEdef, ← hPτ]
    rw [show aeval τR (gg (e.symm i)) = gR (e.symm i) from rfl, hguh, map_mul,
      show aeval τR (hh (e.symm i)) = hR' (e.symm i) from rfl,
      show P (uR (e.symm i)) * P (hR' (e.symm i)) - q (e.symm i) * P (hR' (e.symm i)) =
        (P (uR (e.symm i)) - q (e.symm i)) * P (hR' (e.symm i)) by ring, map_mul, hvh, mul_one]
    exact huq _
  obtain ⟨y, ee, hy0, hyi, hyb, heb⟩ := exists_solution_of_newtonHenselSquareSystem hH hw (Sum.inl : Fin C'.r → C'.CoordinateIndex) pθ pt pν γ
    Γ gE hE aE bE qE δ (hP1 _) hpt1 hpν1 (fun i => hq1 _) hγdef' hγ1 hh0 hiE (by rw [← hSdef, hdetv]; exact hδ)
  rw [← hSdef, hdetv] at hyb heb
  have hsmall : ∀ z : Ω, w z * w (P J) ≤ δ → w z < 1 := fun z hz => by
    have h1 : w z * w (P J) < w (P J) * w (P J) := lt_of_le_of_lt hz (by rw [← pow_two]; exact hδ)
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_right h1 zero_le) hPJ1
  have hee : ∀ j, w (ee j) < 1 := fun j => hsmall _ (heb j)
  have hyθ : w (y - pθ) < 1 := hsmall _ hyb
  set T : C'.CoordinateIndex → Ω := fun j => pt j + pν j * ee j with hTdef
  have hTP : ∀ j, w (T j - pt j) < 1 := fun j => by
    rw [hTdef]; simp only [add_sub_cancel_left, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hpν1 j)) (hee j)
  have hT : ∀ i (f : C'.R), (f : Ω) = C'.coordinates i → w (T i - P f) < 1 := by
    intro i f hf
    obtain rfl : f = ⟨C'.coordinates i, C'.coordinates_mem i⟩ := Subtype.ext hf
    exact hTP i
  obtain ⟨Q', ⟨hQ't, hQ'1⟩, -⟩ := hP L C' Ω w P hPc T hT
  have hQ'le : ∀ f, w (Q' f) ≤ 1 := fun f => by
    rw [show Q' f = P f + (Q' f - P f) by ring]
    exact Valuation.map_add_le w (hP1 f) (hQ'1 f).le
  have hQ'τ : ∀ p, Q' (aeval τR p) = aeval (scaledPoint pt pν (Q' ⟨θ, hθR⟩) ee) p := fun p => by
    rw [MvPolynomial.comp_aeval_apply (f := τR) (φ := Q') p]
    congr 2; funext o; rcases o with _ | j
    · rfl
    · exact hQ't j _ rfl
  have hT1 : ∀ j, w (T j) ≤ 1 := fun j => by
    rw [show T j = pt j + (T j - pt j) by ring]; exact Valuation.map_add_le w (hpt1 j) (hTP j).le
  have hyeq : Q' ⟨θ, hθR⟩ = y := by
    have hev : ∀ z, (G.map (aeval T).toRingHom).eval z = aeval (scaledPoint pt pν z ee) Γ := fun z => by
      rw [hΓdef, Desingularization.SemistableReduction.Charts.IntegralPolynomials.aeval_toMvPolynomial]; rfl
    have hevd : ∀ z, (Polynomial.derivative (G.map (aeval T).toRingHom)).eval z =
        aeval (scaledPoint pt pν z ee) (pderiv (.inl ()) Γ) := fun z => by
      rw [hΓdef, pderiv_inl_toMvPolynomial, Desingularization.SemistableReduction.Charts.IntegralPolynomials.aeval_toMvPolynomial, Polynomial.derivative_map]; rfl
    refine eq_of_eval_eq_zero_of_valuation_sub_lt_one w (G.map (aeval T).toRingHom) (fun n => ?_) _ _ (hQ'le _) ?_ ?_ ?_ ?_ ?_
    · rw [Polynomial.coeff_map]; exact valuation_aeval_le_one w hw T hT1 _
    · rw [show y = pθ + (y - pθ) by ring]; exact Valuation.map_add_le w (hP1 _) hyθ.le
    · rw [show y - Q' ⟨θ, hθR⟩ = (y - pθ) - (Q' ⟨θ, hθR⟩ - P ⟨θ, hθR⟩) by rw [hpθdef]; ring]
      exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt hyθ (hQ'1 _))
    · rw [hevd, ← hQ'τ]
      exact valuation_eq_one_of_mul_eq_one w Q' hQ'le _ γinv (Subtype.ext (by
        simp only [hγinvdef, Subalgebra.coe_mul, hcoe, OneMemClass.coe_one]; exact mul_inv_cancel₀ hγ0))
    · rw [hev, ← hQ'τ, hΓR, map_zero]
    · rw [hev]; exact hy0
  have hQ'x : ∀ l, Q' ⟨C'.x l, hx'R l⟩ = P ⟨C'.x l, hx'R l⟩ * (1 + ee (.inl l)) := fun l => by
    rw [hQ't (.inl l) _ rfl, hTdef]
    show P ⟨C'.x l, hx'R l⟩ + P ⟨C'.x l, hx'R l⟩ * ee (.inl l) = _
    ring
  have hQ'm : ∀ z : Fin C'.r → ℕ, ∏ l, Q' ⟨C'.x l, hx'R l⟩ ^ z l =
      (∏ l, P ⟨C'.x l, hx'R l⟩ ^ z l) * ∏ l, (1 + ee (.inl l)) ^ z l := fun z => by
    simp only [hQ'x, mul_pow, Finset.prod_mul_distrib]
  have hQ'u : ∀ i, Q' (uR i) * ∏ l, (1 + ee (.inl l)) ^ a i l = q i * ∏ l, (1 + ee (.inl l)) ^ b i l := by
    intro i
    have hyi' := hyi (e i)
    simp only [hgEdef, hEdef, haEdef, hbEdef, hqEdef, Equiv.symm_apply_apply] at hyi'
    rw [← hyeq, ← hQ'τ, ← hQ'τ] at hyi'
    change Q' (gR i) * _ = q i * (Q' (hR' i) * _) at hyi'
    have hh0' : Q' (hR' i) ≠ 0 := fun h0 => by
      have := valuation_eq_one_of_mul_eq_one w Q' hQ'le (hR' i) ⟨(hR' i : Ω)⁻¹, C'.inv_mem (hR' i).2 (by rw [hR'def]; simp only; rw [hcoe]; exact hh1 i)⟩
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
    have := hee (.inl l)
    rw [show ee (.inl l) = -1 by linear_combination h0, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  refine ⟨Q', fun i => ?_, hx0, hQ'1, fun i f n hf hn => ?_⟩
  · rw [hQ'm, hQ'm]
    have := hQ'u i
    simp only [huRdef] at this
    linear_combination (∏ l, P ⟨C'.x l, hx'R l⟩ ^ a i l) * (∏ l, P ⟨C'.x l, hx'R l⟩ ^ b i l) * this
  · obtain rfl : f = ⟨C'.coordinates i, C'.coordinates_mem i⟩ := Subtype.ext hf
    obtain rfl : n = νR i := Subtype.ext hn
    rw [hQ't i _ rfl, hTdef]
    simp only [hptdef, add_sub_cancel_left, map_mul, hpνdef]
    rw [mul_assoc, mul_comm δ]
    exact mul_le_mul' le_rfl (heb i)

end Desingularization.SemistableReduction.FormalFlows.BallLemma
