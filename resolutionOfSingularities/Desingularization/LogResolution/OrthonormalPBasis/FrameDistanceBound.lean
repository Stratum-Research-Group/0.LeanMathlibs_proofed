import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalPBasis.FrameReductionDegreeBound
open scoped NNReal Topology
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.PivotBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K}

lemma matrix_ext_of_map_evalRingHom {m : ℕ} {A B : Matrix (Fin m) (Fin m) Rg}
    (h : ∀ n, A.map (evalRingHom Rg n) = B.map (evalRingHom Rg n)) : A = B := by
  funext a l
  exact ext_evalRingHom fun n => congrFun (congrFun (h n) a) l

theorem norm_proj_apply_le_one_of_unitriangularTransportIntegral {p : ℕ} [Fact p.Prime] (hP : UnitriangularTransportIntegral.{u} p) {E : Type u} [NormedField E]
    [IsUltrametricDist E] [CharP E p] (F : PerfectPBasisTriangularFrame p E) (hW : IsWound (frameReduction F.M F.I)) {e : ℕ}
    (hc : ScaledUltralimitData H t U K Rg π) (T₁ T₂ : ∀ n, E →+* H n) (b₁ : ∀ n, Fin e → H n) (μ : ℕ → ℝ)
    (hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖) (hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖)
    (hag : ∀ n x, x ∈ F.B ∨ x ∈ F.P → T₁ n x = T₂ n x)
    (hμt : ∀ n, μ n ≤ t n) (hμl : Filter.Tendsto (fun n => μ n / t n) U (𝓝 0))
    (ha₁ : ∀ n, IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ n (F.u s)) (b₁ n)) (Real.exp (μ n)))
    {d : ℕ} (G : Fin d → MvPolynomial (Fin F.m) E) (Gt : Fin d → MvPolynomial (Fin F.m) (normValuationSubring E))
    (β : Fin d → Fin F.m →₀ ℕ) (hGt : ∀ s, map (normValuationSubring E).subtype (Gt s) = G s)
    (hGV : ∀ s, linearSubst F.M (G s) ∈ Submodule.span E F.I)
    (hGp : ∀ s s', coeff (β s') (G s) = if s = s' then 1 else 0)
    (hGsp : ∀ Q, linearSubst F.M Q ∈ Submodule.span E F.I → Q = ∑ s, coeff (β s) Q • G s)
    (τR τ'R : Matrix (Fin F.m) (Fin F.m) Rg)
    (hτ : ∀ n, τR.map (evalRingHom Rg n) = F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹)
    (hτ' : ∀ n, τ'R.map (evalRingHom Rg n) = F.M.map (T₂ n) * (F.M.map (T₁ n))⁻¹) :
    ∀ a l, ‖π (τR a l)‖ ≤ 1 := by
  have := charP_normResidueField (E := E) p
  have hMd : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hdiag : ∀ n a, T₁ n (F.M a a) = T₂ n (F.M a a) := fun n a => hag n _ (Or.inr (F.diag a).1)
  have hI : ∀ n, ∀ P ∈ F.I, ∀ α, T₁ n (P.coeff α) = T₂ n (P.coeff α) := fun n P hP α =>
    hag n _ (Or.inl (F.rat P hP α))
  have hI' : ∀ n, ∀ P ∈ F.I, ∀ α, T₂ n (P.coeff α) = T₁ n (P.coeff α) := fun n P hP α =>
    (hI n P hP α).symm
  have hPB := isPBasis_residue_pBasisInValuationSubring p F.opb
  have hBdd := totalDegreeBounded_frameReduction F.M F.I G Gt β hGt hGsp
  have hroots := exists_norm_eq_and_forall_exists_pow_pow_eq p hc T₁ hT₁ F.P F.perf F.onto
  have hnorm : ∀ x, x ≠ 0 → ‖residueFieldHom hc T₁ hT₁ x‖ = 1 ∧ ‖residueFieldHom hc T₂ hT₂ x‖ = 1 := fun x hx =>
    ⟨norm_residueFieldHom_of_ne_zero hc T₁ hT₁ x hx, norm_residueFieldHom_of_ne_zero hc T₂ hT₂ x hx⟩
  have hb : ∀ s n, ‖b₁ n s‖ ≤ Real.exp (0 * t n) := fun s n => by
    rw [zero_mul, Real.exp_zero]; exact (ha₁ n).1 (Sum.inr s)
  let b₁R : Fin e → Rg := fun s => ofBound hc (fun n => b₁ n s) 0 (hb s)
  let w : Fin F.j ⊕ Fin e → Rg := Sum.elim (fun s => valuationSubringHom hc T₁ hT₁ (pBasisInValuationSubring p F.opb s)) b₁R
  have hw : ∀ n, (fun i => evalRingHom Rg n (w i)) = Sum.elim (fun s => T₁ n (F.u s)) (b₁ n) :=
    fun n => by funext i; cases i <;> rfl
  have hopb0 := isOrthonormalPBasis_of_isAlmostOrthonormalPBasis p hc w μ hμt hμl (fun n => by rw [hw n]; exact ha₁ n)
  have hwK : (fun i => π (w i)) = Sum.elim
      (fun s => residueFieldHom hc T₁ hT₁ (IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p F.opb s)))
      (fun s => π (b₁R s)) := by funext i; cases i <;> rfl
  rw [hwK] at hopb0
  have hm := fun n => isLowerUnitriangular_mul_inv_and_mul_eq_one F.tri hMd (T₁ n) (T₂ n) (hdiag n)
  have hτ1 : τ'R * τR = 1 := matrix_ext_of_map_evalRingHom fun n => by
    rw [Matrix.map_mul, hτ, hτ', (hm n).2, Matrix.map_one _ (map_zero _) (map_one _)]
  have hUT : IsLowerUnitriangular (τR.map π) := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · have : τR a a = 1 := ext_evalRingHom fun n => by
        have := congrFun (congrFun (hτ n) a) a
        rw [Matrix.map_apply] at this
        rw [this, (hm n).1.1 a, map_one]
      simp [Matrix.map_apply, this]
    · have : τR a l = 0 := ext_evalRingHom fun n => by
        have := congrFun (congrFun (hτ n) a) l
        rw [Matrix.map_apply] at this
        rw [this, (hm n).1.2 a l hal, map_zero]
      simp [Matrix.map_apply, this]
  have hττ' : τ'R.map π * τR.map π = 1 := by
    rw [← Matrix.map_mul, hτ1, Matrix.map_one _ (map_zero _) (map_one _)]
  have e12 := map_linearSubst_spanMap_eq_spanMap (residueFieldHom hc T₁ hT₁) (residueFieldHom hc T₂ hT₂) (frameReduction F.M F.I) _ _ (τR.map π)
    (τ'R.map π) hττ'
    (spanMap_frameReduction_eq_span (residueFieldHom hc T₁ hT₁) F.M F.I G Gt β hGt hGV hGsp)
    (spanMap_frameReduction_eq_span (residueFieldHom hc T₂ hT₂) F.M F.I G Gt β hGt hGV hGsp)
    (linearSubst_map_residueFieldHom_mem_span hc T₁ T₂ hT₁ hT₂ F.I hI F.M F.tri hMd G Gt β hGt hGV hGp hGsp τR hτ)
    (linearSubst_map_residueFieldHom_mem_span hc T₂ T₁ hT₂ hT₁ F.I hI' F.M F.tri hMd G Gt β hGt hGV hGp hGsp τ'R hτ')
  intro a l
  have := hP (Desingularization.NonarchimedeanAnalysis.NormResidueField E) F.j F.m _ (frameReduction F.M F.I) hPB hBdd hW K hroots (residueFieldHom hc T₁ hT₁)
    (residueFieldHom hc T₂ hT₂) e (fun s => π (b₁R s)) hnorm hopb0 (τR.map π) hUT e12 a l
  simpa [Matrix.map_apply] using this

end

section

theorem false_of_isFrameDistLE_of_not_isFrameDistLE {p : ℕ} [Fact p.Prime] (hC : RescaledUltralimitExists.{u}) (hP : UnitriangularTransportIntegral.{u} p) {E : Type u}
    [NormedField E] [IsUltrametricDist E] [CharP E p] (F : PerfectPBasisTriangularFrame p E) (hW : IsWound (frameReduction F.M F.I))
    {e : ℕ} (H : ℕ → Type u) [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
    (T₁ T₂ : ∀ n, E →+* H n) (b₁ b₂ : ∀ n, Fin e → H n) (μ : ℕ → ℝ)
    (hiso : ∀ n x, ‖T₁ n x‖ = ‖x‖ ∧ ‖T₂ n x‖ = ‖x‖)
    (hag : ∀ n x, x ∈ F.B ∨ x ∈ F.P → T₁ n x = T₂ n x) (hμ : ∀ n, 0 ≤ μ n)
    (ha₁ : ∀ n, IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ n (F.u s)) (b₁ n)) (Real.exp (μ n)))
    (ha₂ : ∀ n, IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ n (F.u s)) (b₂ n)) (Real.exp (μ n)))
    (hwin : ∀ n, IsFrameDistLE (F.M.map (T₁ n)) (F.M.map (T₂ n)) (Real.exp (1 / ((n : ℝ) + 1))))
    (hnw : ∀ n, ¬ IsFrameDistLE (F.M.map (T₁ n)) (F.M.map (T₂ n)) (Real.exp (((n : ℝ) + 1) * μ n))) :
    False := by
  have hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖ := fun n x => (hiso n x).1
  have hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖ := fun n x => (hiso n x).2
  set τ : ∀ n, Matrix (Fin F.m) (Fin F.m) (H n) := fun n => F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹
  set τ' : ∀ n, Matrix (Fin F.m) (Fin F.m) (H n) := fun n => F.M.map (T₂ n) * (F.M.map (T₁ n))⁻¹
  have hne0 : ∃ a l, ¬ (‖τ 0 a l‖ ≤ Real.exp ((((0 : ℕ) : ℝ) + 1) * μ 0) ∧
      ‖τ' 0 a l‖ ≤ Real.exp ((((0 : ℕ) : ℝ) + 1) * μ 0)) := by
    have := hnw 0; unfold IsFrameDistLE at this; push Not at this ⊢
    exact this
  obtain ⟨a0, _, _⟩ := hne0
  have : Nonempty (Fin F.m) := ⟨a0⟩
  have hne : (Finset.univ : Finset (Fin F.m × Fin F.m × Bool)).Nonempty := Finset.univ_nonempty
  let g : ∀ n, Fin F.m × Fin F.m × Bool → ℝ := fun n i =>
    if i.2.2 then ‖τ n i.1 i.2.1‖ else ‖τ' n i.1 i.2.1‖
  let D : ℕ → ℝ := fun n => Finset.univ.sup' hne (g n)
  have hgD : ∀ n i, g n i ≤ D n := fun n i => Finset.le_sup' (g n) (Finset.mem_univ i)
  have hDg : ∀ n, ∃ i, D n = g n i := fun n => by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (g n); exact ⟨i, hi⟩
  have hDwin : ∀ n : ℕ, D n ≤ Real.exp (1 / ((n : ℝ) + 1)) := fun n =>
    Finset.sup'_le hne _ fun i _ => by
      simp only [g]; split_ifs
      · exact (hwin n i.1 i.2.1).1
      · exact (hwin n i.1 i.2.1).2
  have hDnw : ∀ n : ℕ, Real.exp (((n : ℝ) + 1) * μ n) < D n := fun n => by
    have := hnw n; unfold IsFrameDistLE at this; push Not at this
    obtain ⟨a, l, h⟩ := this
    by_cases h1 : ‖τ n a l‖ ≤ Real.exp (((n : ℝ) + 1) * μ n)
    · exact lt_of_lt_of_le (h h1) (hgD n (a, l, false))
    · exact lt_of_lt_of_le (not_le.1 h1) (hgD n (a, l, true))
  have hDpos : ∀ n, 0 < D n := fun n => lt_trans (Real.exp_pos _) (hDnw n)
  set t : ℕ → ℝ := fun n => Real.log (D n) with ht
  have hexpt : ∀ n, Real.exp (t n) = D n := fun n => Real.exp_log (hDpos n)
  have htμ : ∀ n : ℕ, ((n : ℝ) + 1) * μ n < t n := fun n =>
    (Real.lt_log_iff_exp_lt (hDpos n)).2 (hDnw n)
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hμ1 : ∀ n : ℕ, μ n ≤ ((n : ℝ) + 1) * μ n := fun n => by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
    nlinarith [hμ n]
  have htpos : ∀ n, 0 < t n := fun n => lt_of_le_of_lt (by nlinarith [hμ n, hn1 n]) (htμ n)
  have htle : ∀ n : ℕ, t n ≤ 1 / ((n : ℝ) + 1) := fun n =>
    (Real.log_le_iff_le_exp (hDpos n)).2 (hDwin n)
  have hμt : ∀ n, μ n ≤ t n := fun n => (hμ1 n).trans (htμ n).le
  have hμtle : ∀ n : ℕ, μ n / t n ≤ 1 / ((n : ℝ) + 1) := fun n => by
    rw [div_le_div_iff₀ (htpos n) (hn1 n)]
    nlinarith [htμ n]
  have ht0 := tendsto_hyperfilter_zero_of_le_inv_succ (fun n => (htpos n).le) htle
  have hμl := tendsto_hyperfilter_zero_of_le_inv_succ (fun n => div_nonneg (hμ n) (htpos n).le) hμtle
  obtain ⟨K, _, _, Rg, π, hsurj, hmem, hlim⟩ := hC H t (Filter.hyperfilter ℕ) htpos
  have hc : ScaledUltralimitData H t (Filter.hyperfilter ℕ) K Rg π := ⟨hmem, hlim, htpos, ht0, hsurj⟩
  have hbτ : ∀ a l n, ‖τ n a l‖ ≤ Real.exp (1 * t n) := fun a l n => by
    rw [one_mul, hexpt]; exact hgD n (a, l, true)
  have hbτ' : ∀ a l n, ‖τ' n a l‖ ≤ Real.exp (1 * t n) := fun a l n => by
    rw [one_mul, hexpt]; exact hgD n (a, l, false)
  let τR : Matrix (Fin F.m) (Fin F.m) Rg := fun a l => ofBound hc (fun n => τ n a l) 1 (hbτ a l)
  let τ'R : Matrix (Fin F.m) (Fin F.m) Rg := fun a l => ofBound hc (fun n => τ' n a l) 1 (hbτ' a l)
  have hτ : ∀ n, τR.map (evalRingHom Rg n) = F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹ := fun n => by
    funext a l; rfl
  have hτ' : ∀ n, τ'R.map (evalRingHom Rg n) = F.M.map (T₂ n) * (F.M.map (T₁ n))⁻¹ := fun n => by
    funext a l; rfl
  have hMd : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hfd := finiteDimensional_comap_linearSubst_span F.M F.tri hMd F.I F.deg
  obtain ⟨d, G, β, hGV, hGle, hGp, hGsp⟩ := hasPivotBasis_of_finrank_le _ _ hfd le_rfl
  choose Gt hGt using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G s) (hGle s)
  have hGV' : ∀ s, linearSubst F.M (G s) ∈ Submodule.span E F.I := fun s => hGV s
  have hGsp' : ∀ Q, linearSubst F.M Q ∈ Submodule.span E F.I → Q = ∑ s, coeff (β s) Q • G s :=
    fun Q hQ => hGsp Q hQ
  have side1 := norm_proj_apply_le_one_of_unitriangularTransportIntegral hP F hW hc T₁ T₂ b₁ μ hT₁ hT₂ hag hμt hμl ha₁ G Gt β hGt hGV' hGp hGsp'
    τR τ'R hτ hτ'
  have side2 := norm_proj_apply_le_one_of_unitriangularTransportIntegral hP F hW hc T₂ T₁ b₂ μ hT₂ hT₁ (fun n x hx => (hag n x hx).symm) hμt hμl
    ha₂ G Gt β hGt hGV' hGp hGsp' τ'R τR hτ' hτ
  obtain ⟨⟨a, l, bb⟩, hS⟩ := exists_setOf_mem_ultrafilter_of_finite (Filter.hyperfilter ℕ) (fun n i => D n = g n i) hDg
  have h1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero; linarith
  cases bb with
  | true =>
    have := norm_proj_eq_exp_one_of_eventually_norm_eq_exp hc (τR a l) (Filter.mem_of_superset hS fun n hn => by
      show ‖τ n a l‖ = Real.exp (t n)
      rw [hexpt]; exact hn.symm)
    have := side1 a l
    linarith
  | false =>
    have := norm_proj_eq_exp_one_of_eventually_norm_eq_exp hc (τ'R a l) (Filter.mem_of_superset hS fun n hn => by
      show ‖τ' n a l‖ = Real.exp (t n)
      rw [hexpt]; exact hn.symm)
    have := side2 a l
    linarith

end
end Desingularization.LogResolution.AdditivePolynomials.PivotBasis
