import Desingularization.SemistableReduction.SameTranscendenceDegree.NewtonHenselSquareSystem
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.NewtonHenselSystems

theorem existsExchangePoint_of_newtonHenselSquareSystem {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hH : ImmediateExtensions.NewtonHenselSquareSystem k Ω w) (hS : IsSeparableOfJacobianNeZero k Ω) (hF : ExistsFarPrimitiveElement k Ω w) :
    ExistsExchangePoint k Ω w := by
  classical
  intro l S θ G d i a T z hStd hDual ha hz hza
  obtain ⟨-, -, hG0, hG1, hR⟩ := hStd
  have hk : ∀ c : k, w (algebraMap k Ω c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hw c hc).le
  have ht : ∀ j, S.coordinates j ∈ S.R := S.coordinates_mem
  have hθR : θ ∈ S.R := by
    rw [hR]; exact le_localizationAtCenterSubalgebra (w := w) _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have htl : ∀ j, S.coordinates j ∈ l := fun j => S.mem_field_of_mem_localRing (ht j)
  have hθl : θ ∈ l := S.mem_field_of_mem_localRing hθR
  have hνR : S.logNormalizer i ∈ S.R := by
    rcases i with i | i
    · exact (S.x_mem i).1
    · exact S.R.one_mem
  have hν0 : S.logNormalizer i ≠ 0 := by
    rcases i with i | i
    · exact S.monomialCoordinates_ne_zero i
    · exact one_ne_zero
  have hν1 : w (S.logNormalizer i) ≤ 1 := S.valuation_le_one hνR
  have ht1 : ∀ j, w (S.coordinates j) ≤ 1 := fun j => S.valuation_le_one (ht j)
  have hθ1 : w θ ≤ 1 := S.valuation_le_one hθR
  have ha1 : w (a : Ω) ≤ 1 := S.valuation_le_one ha
  have ha' := ha
  rw [hR] at ha'
  obtain ⟨g, hg, h, hh, hh1, hag⟩ := (mem_localizationAtCenterSubalgebra (w := w)).1 ha'
  obtain ⟨P, rfl⟩ := exists_specializeCoeffs_eval_of_mem_adjoin hg
  obtain ⟨Q, rfl⟩ := exists_specializeCoeffs_eval_of_mem_adjoin hh
  have hh0 : (specializeCoeffs Q S.coordinates).eval θ ≠ 0 := fun h0 => by rw [h0, map_zero] at hh1; exact zero_ne_one hh1
  have haQ : (a : Ω) * (specializeCoeffs Q S.coordinates).eval θ = (specializeCoeffs P S.coordinates).eval θ := by rw [hag]; field_simp
  let φ : S.CoordinateIndex → MvPolynomial (Fin 2) Ω := Function.update (fun j => MvPolynomial.C (S.coordinates j)) i (MvPolynomial.X 0)
  have hφu : ∀ y : Fin 2 → Ω, (fun j => MvPolynomial.eval y (φ j)) = updateCoord S i (y 0) := by
    intro y; funext j
    by_cases hj : j = i
    · subst hj; simp [φ, updateCoord]
    · simp [φ, updateCoord, Function.update_apply, hj]
  let b : Fin 2 → Ω := ![S.coordinates i, θ]
  have hb : updateCoord S i (b 0) = S.coordinates := by funext j; simp [b, updateCoord]
  have hV : ∀ H : (MvPolynomial S.CoordinateIndex k)[X], MvPolynomial.eval b (substRingHom φ H) = (specializeCoeffs H S.coordinates).eval θ := by
    intro H; rw [NewtonHenselSystems.eval_substRingHom, hφu, hb]; rfl
  have hφ1 : ∀ j, MvPolynomial.pderiv 1 (φ j) = 0 := by
    intro j; by_cases hj : j = i
    · subst hj; simp [φ, MvPolynomial.pderiv_X]
    · simp [φ, Function.update_apply, hj]
  have hφ0 : ∀ j, MvPolynomial.eval b (MvPolynomial.pderiv 0 (φ j)) = if j = i then 1 else 0 := by
    intro j; by_cases hj : j = i
    · subst hj; simp [φ, MvPolynomial.pderiv_X]
    · simp [φ, Function.update_apply, hj]
  have hH1 : ∀ H : (MvPolynomial S.CoordinateIndex k)[X], MvPolynomial.eval b (MvPolynomial.pderiv 1 (substRingHom φ H)) =
      (derivative (specializeCoeffs H S.coordinates)).eval θ := by
    intro H; rw [eval_pderiv_one_substRingHom hφ1, hφu, hb]; rfl
  let sl : S.CoordinateIndex → l := fun j => ⟨S.coordinates j, htl j⟩
  let θl : l := ⟨θ, hθl⟩
  have hch : ∀ H : (MvPolynomial S.CoordinateIndex k)[X], d i (evalInField sl θl H) = MvPolynomial.eval b (MvPolynomial.pderiv 0 (substRingHom φ H)) * S.logNormalizer i +
      MvPolynomial.eval b (MvPolynomial.pderiv 1 (substRingHom φ H)) * d i θl := by
    refine derivation_evalInField_eq_pderiv (d i) sl θl φ b (S.logNormalizer i) (fun j => ?_) rfl (fun j => ?_)
    · have := congrFun (hφu b) j; rw [hb] at this; exact this
    · rw [hDual i j (sl j) rfl, hφ0, hφ1]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Ne.symm hj]
  have hevl : ∀ H : (MvPolynomial S.CoordinateIndex k)[X], ((evalInField sl θl H : l) : Ω) = (specializeCoeffs H S.coordinates).eval θ := fun H => coe_evalInField sl θl H
  have hb1 : ∀ j, w (b j) ≤ 1 := by intro j; fin_cases j <;> simp [b, ht1, hθ1]
  have hφI : ∀ j, φ j ∈ coeffSubring w.integer := by
    intro j; by_cases hj : j = i
    · subst hj; simp only [φ, Function.update_self]; exact X_mem_coeffSubring _ 0
    · simp only [φ, Function.update_of_ne hj]; exact C_mem_coeffSubring (ht1 j)
  have hsI : ∀ H : (MvPolynomial S.CoordinateIndex k)[X], substRingHom φ H ∈ coeffSubring w.integer := substRingHom_mem_coeffSubring hk hφI
  have hpd : ∀ (H : (MvPolynomial S.CoordinateIndex k)[X]) j, w (MvPolynomial.eval b (MvPolynomial.pderiv j (substRingHom φ H))) ≤ 1 :=
    fun H j => valuation_eval_le_one w (pderiv_mem_coeffSubring (hsI H) j) hb1
  have hGz : evalInField sl θl G = 0 := Subtype.ext (by rw [hevl]; exact hG0)
  have e1 := hch G
  rw [hGz, map_zero] at e1
  have e2 := hch P
  have e3 := hch Q
  have e4 : (a : Ω) * d i (evalInField sl θl Q) + (specializeCoeffs Q S.coordinates).eval θ * d i a = d i (evalInField sl θl P) := by
    have hl : a * evalInField sl θl Q = evalInField sl θl P := Subtype.ext (by push_cast; rw [hevl, hevl]; exact haQ)
    have := congrArg (d i) hl
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply,
      IntermediateField.algebraMap_apply, hevl] at this
    exact this
  have hG1' : w (MvPolynomial.eval b (MvPolynomial.pderiv 1 (substRingHom φ G))) = 1 := by rw [hH1]; exact hG1
  have hDθ : w (d i θl) ≤ 1 := by
    have h' : MvPolynomial.eval b (MvPolynomial.pderiv 1 (substRingHom φ G)) * d i θl =
        -(MvPolynomial.eval b (MvPolynomial.pderiv 0 (substRingHom φ G)) * S.logNormalizer i) := by linear_combination -e1
    have := congrArg w h'
    rw [map_mul, hG1', one_mul, Valuation.map_neg, map_mul] at this
    rw [this]; exact mul_le_one' (hpd G 0) hν1
  have hDH : ∀ H : (MvPolynomial S.CoordinateIndex k)[X], w (d i (evalInField sl θl H)) ≤ 1 := by
    intro H; rw [hch H]
    refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_one' (hpd H 0) hν1
    · exact mul_le_one' (hpd H 1) hDθ
  have hDa1 : w (d i a) ≤ 1 := by
    have h' : (specializeCoeffs Q S.coordinates).eval θ * d i a = d i (evalInField sl θl P) - (a : Ω) * d i (evalInField sl θl Q) := by
      linear_combination e4
    have := congrArg w h'
    rw [map_mul, hh1, one_mul] at this
    rw [this]
    refine w.map_sub_le (hDH P) ?_
    rw [map_mul]; exact mul_le_one' ha1 (hDH Q)
  have hDa0 : 0 < w (d i a) := by
    have : 0 < w (d i a) ^ 2 := lt_of_le_of_lt zero_le hza
    exact pos_of_ne_zero (fun h => by rw [h] at this; simp at this)
  have hza1 : w (z - a) < w (d i a) := lt_of_lt_of_le hza (by
    rw [sq]; exact mul_le_of_le_one_left' hDa1)
  have hz1 : w z ≤ 1 := by
    have e : z = (z - a) + a := by ring
    rw [e]; exact (w.map_add _ _).trans (max_le (hza1.le.trans hDa1) ha1)
  let U : Fin 2 → MvPolynomial (Fin 2) Ω := ![substRingHom φ G, substRingHom φ P - MvPolynomial.C z * substRingHom φ Q]
  have hUMemInteger : ∀ m, U m ∈ coeffSubring w.integer := by
    intro m; fin_cases m
    · exact hsI G
    · exact _root_.sub_mem (hsI P) (mul_mem (C_mem_coeffSubring hz1) (hsI Q))
  set G1 := MvPolynomial.eval b (MvPolynomial.pderiv 1 (substRingHom φ G)) with hG1d
  set P1 := MvPolynomial.eval b (MvPolynomial.pderiv 1 (substRingHom φ P)) with hP1d
  set Q1 := MvPolynomial.eval b (MvPolynomial.pderiv 1 (substRingHom φ Q)) with hQ1d
  have hjac : S.logNormalizer i * jacobianDet U b = -(MvPolynomial.eval b (MvPolynomial.pderiv 1 (substRingHom φ G)) *
      ((specializeCoeffs Q S.coordinates).eval θ * d i a + ((a : Ω) - z) * d i (evalInField sl θl Q))) := by
    rw [jacobianDet_eq]
    simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, MvPolynomial.pderiv_C_mul,
      map_mul, MvPolynomial.eval_C]
    linear_combination G1 * e4 + G1 * e2 - G1 * z * e3 - (P1 - z * Q1) * e1
  have hwJ : w (S.logNormalizer i * jacobianDet U b) = w (d i a) := by
    have hlt : w (((a : Ω) - z) * d i (evalInField sl θl Q)) < w ((specializeCoeffs Q S.coordinates).eval θ * d i a) := by
      rw [map_mul, map_mul, hh1, one_mul, Valuation.map_sub_swap w]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hDH Q)) hza1
    rw [hjac, Valuation.map_neg, map_mul, hG1', one_mul, w.map_add_eq_of_lt_left hlt, map_mul, hh1,
      one_mul]
  have hδ : ∀ m, w (MvPolynomial.eval b (U m)) ≤ w (z - a) := by
    intro m; fin_cases m
    · simp only [U, Fin.zero_eta, Matrix.cons_val_zero]; have h0 : (specializeCoeffs G S.coordinates).eval θ = 0 := hG0
      rw [hV, h0]; simp
    · simp only [U, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, MvPolynomial.eval_C]
      rw [hV, hV, ← haQ]
      have e : (a : Ω) * (specializeCoeffs Q S.coordinates).eval θ - z * (specializeCoeffs Q S.coordinates).eval θ = (specializeCoeffs Q S.coordinates).eval θ * ((a : Ω) - z) := by ring
      rw [e, map_mul, hh1, one_mul, Valuation.map_sub_swap w]
  obtain ⟨u, hu0, hub0, hub1, hubd, hujac, huniq⟩ :=
    exists_unique_zero_of_newtonHenselSquareSystem hH U hUMemInteger b hb1 (S.logNormalizer i) hν0 hν1 (w (z - a)) hδ (by rw [hwJ]; exact hza)
  rw [hwJ] at hub0 hub1 hubd huniq
  have hb0 : b 0 = S.coordinates i := rfl
  have hb1' : b 1 = θ := rfl
  rw [hb0] at hub0 hubd
  rw [hb1'] at hub1
  rw [hb0, hb1'] at huniq
  have hUu : ∀ H : (MvPolynomial S.CoordinateIndex k)[X], MvPolynomial.eval u (substRingHom φ H) = (specializeCoeffs H (updateCoord S i (u 0))).eval (u 1) := by
    intro H; rw [NewtonHenselSystems.eval_substRingHom, hφu]
  let A' : Subring Ω := (Algebra.adjoin k (Set.range (updateCoord S i T))).toSubring
  have hφA : ∀ j, φ j ∈ coeffSubring A' := by
    intro j; by_cases hj : j = i
    · subst hj; simp only [φ, Function.update_self]; exact X_mem_coeffSubring _ 0
    · simp only [φ, Function.update_of_ne hj]
      refine C_mem_coeffSubring (Algebra.subset_adjoin ⟨j, ?_⟩)
      simp [updateCoord, Function.update_of_ne hj]
  have hkA : ∀ c : k, algebraMap k Ω c ∈ A' := fun c => Subalgebra.algebraMap_mem _ c
  have hUA : ∀ m, U m ∈ coeffSubring A' := by
    intro m; fin_cases m
    · exact substRingHom_mem_coeffSubring hkA hφA G
    · exact _root_.sub_mem (substRingHom_mem_coeffSubring hkA hφA P) (mul_mem (C_mem_coeffSubring hz) (substRingHom_mem_coeffSubring hkA hφA Q))
  have hUF : ∀ m d, (U m).coeff d ∈ IntermediateField.adjoin k (Set.range (updateCoord S i T)) :=
    fun m d => IntermediateField.algebra_adjoin_le_adjoin k _ (coeff_mem_of_mem_coeffSubring (hUA m) d)
  have hsep := hS _ U u hUF hu0 hujac
  have hu2 : (![u 0, u 1] : Fin 2 → Ω) = u := by funext n; fin_cases n <;> rfl
  have hρ1 : w (S.logNormalizer i) * w (d i a) ≤ 1 := mul_le_one' hν1 hDa1
  have hu1 : ∀ j, w (u j) ≤ 1 := by
    intro j; fin_cases j
    · show w (u 0) ≤ 1
      have e : u 0 = (u 0 - S.coordinates i) + S.coordinates i := by ring
      rw [e]; exact (w.map_add _ _).trans (max_le (hub0.le.trans hρ1) (ht1 i))
    · show w (u 1) ≤ 1
      have e : u 1 = (u 1 - θ) + θ := by ring
      rw [e]; exact (w.map_add _ _).trans (max_le (hub1.le.trans hDa1) hθ1)
  have hD1u : w (MvPolynomial.eval u (MvPolynomial.pderiv 1 (U 0))) = 1 := by
    have hI := pderiv_mem_coeffSubring (hUMemInteger 0) 1
    have hlt := valuation_eval_sub_eval_lt w hI hu1 hb1 (r := 1) (fun j => by
      fin_cases j
      · exact lt_of_lt_of_le hub0 hρ1
      · exact lt_of_lt_of_le hub1 hDa1)
    have hb' : w (MvPolynomial.eval b (MvPolynomial.pderiv 1 (U 0))) = 1 := hG1'
    have e : MvPolynomial.eval u (MvPolynomial.pderiv 1 (U 0)) = MvPolynomial.eval b (MvPolynomial.pderiv 1 (U 0)) +
        (MvPolynomial.eval u (MvPolynomial.pderiv 1 (U 0)) - MvPolynomial.eval b (MvPolynomial.pderiv 1 (U 0))) := by ring
    rw [e, w.map_add_eq_of_lt_left (by rw [hb']; exact hlt), hb']
  obtain ⟨q, f, hCf, hFar, hw₀, hθ₀⟩ := hF _ (u 0) (u 1) (w (S.logNormalizer i) * w (d i a)) (U 0) (hsep 0) (hsep 1)
    (hu1 0) (hu1 1) hρ1 (fun d => ⟨hUF 0 d, (Valuation.mem_integer_iff _ _).1 (coeff_mem_of_mem_coeffSubring (hUMemInteger 0) d)⟩)
    (by rw [hu2]; exact hu0 0) (by rw [hu2]; exact hD1u) (by
    intro u' v' hrel h0 h1
    have hz' : ∀ m, MvPolynomial.eval ![u', v'] (U m) = 0 :=
      fun m => hrel (U m) (hUF m) (by rw [hu2]; exact hu0 m)
    have hρ : w (S.logNormalizer i) * w (d i a) ≤ w (d i a) := mul_le_of_le_one_left' hν1
    have := huniq ![u', v'] hz' (by
        have e : (![u', v'] : Fin 2 → Ω) 0 - S.coordinates i = (u' - u 0) + (u 0 - S.coordinates i) := by simp
        rw [e]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt h0 hub0)) (by
        have e : (![u', v'] : Fin 2 → Ω) 1 - θ = (v' - u 1) + (u 1 - θ) := by simp
        rw [e]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt (lt_of_lt_of_le h1 hρ) hub1))
    exact ⟨by simpa using congrFun this 0, by simpa using congrFun this 1⟩)
  obtain ⟨D, -, hD0, hDc⟩ := exists_ne_zero_mul_coeff_mem_adjoin _ f hCf
  have hQR : (specializeCoeffs Q S.coordinates).eval θ ∈ S.R := by rw [hR]; exact le_localizationAtCenterSubalgebra (w := w) _ hh
  refine ⟨u 0, u 1, q, Polynomial.C D * f, ?_, ?_, hDa1, ?_, ?_, ?_, ?_, isIsolatedSimpleRoot_C_mul hFar hD0, ?_, ?_⟩
  · have := hu0 0
    simp only [U, Fin.zero_eta, Matrix.cons_val_zero] at this
    rw [hUu] at this; exact this
  · rw [Valuation.map_sub_swap w]; exact lt_of_lt_of_le hub1 hDa1
  · rw [Valuation.map_sub_swap w]; exact hub0
  · rw [Valuation.map_sub_swap w]; exact hubd
  · intro σ hσt hσθ g' hg'
    let sR : S.CoordinateIndex → S.R := fun j => ⟨S.coordinates j, ht j⟩
    let θR : S.R := ⟨θ, hθR⟩
    have hev := algHom_evalInSubalgebra σ sR θR (updateCoord S i (u 0)) (u 1) (fun j => hσt j (sR j) rfl) (hσθ θR rfl)
    have hgq : g' * evalInSubalgebra sR θR Q = evalInSubalgebra sR θR P := Subtype.ext (by
      rw [Subalgebra.coe_mul, coe_evalInSubalgebra, coe_evalInSubalgebra, hg']; exact haQ)
    have hinv : evalInSubalgebra sR θR Q * ⟨((specializeCoeffs Q S.coordinates).eval θ)⁻¹, S.inv_mem hQR hh1⟩ = 1 := Subtype.ext (by
      rw [Subalgebra.coe_mul, coe_evalInSubalgebra]; exact mul_inv_cancel₀ hh0)
    have hQu : (specializeCoeffs Q (updateCoord S i (u 0))).eval (u 1) ≠ 0 := by
      have := congrArg σ hinv
      rw [map_mul, map_one, hev] at this
      exact left_ne_zero_of_mul_eq_one this
    have hPz : (specializeCoeffs P (updateCoord S i (u 0))).eval (u 1) = z * (specializeCoeffs Q (updateCoord S i (u 0))).eval (u 1) := by
      have := hu0 1
      simp only [U, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul,
        MvPolynomial.eval_C] at this
      rw [hUu, hUu] at this; exact sub_eq_zero.1 this
    have := congrArg σ hgq
    rw [map_mul, hev, hev, hPz] at this
    exact mul_right_cancel₀ hQu this
  · intro n; rw [Polynomial.coeff_C_mul]; exact hDc n
  · rw [← sup_adjoin_simple_eq_adjoin_insert]; exact hw₀
  · rw [← sup_adjoin_simple_eq_adjoin_insert]; exact hθ₀

end Desingularization.SemistableReduction.GoodCharts
