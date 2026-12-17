import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.HahnEmbeddingExistence
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace MixedCharHahnEmbedding

theorem exists_algebraicIndependent_fin_of_not_isRkFinite {k K : Type u} [Field k] [Field K] [Algebra k K]
    (h : ¬ (AlgebraicIndependent.matroid k K).IsRkFinite Set.univ) (n : ℕ) :
    ∃ a : Fin n → K, AlgebraicIndependent k a := by
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid k K).exists_isBasis' Set.univ
  have hinf : I.Infinite := fun hfin => h (hI.isRkFinite_of_finite hfin)
  obtain ⟨t, ht, htc⟩ := hinf.exists_subset_card_eq n
  have hind : (AlgebraicIndependent.matroid k K).Indep (t : Set K) := hI.indep.subset ht
  have h2 : AlgebraicIndependent k (fun x : (t : Set K) => (x : K)) := hind
  let eq : Fin n ≃ (t : Set K) := (finCongr htc.symm).trans t.equivFin.symm
  exact ⟨fun i => ((eq i : (t : Set K)) : K), h2.comp eq eq.injective⟩

theorem exists_finset_isAlgebraic_adjoin_of_finite_trdeg {k K : Type u} [Field k] [Field K] [Algebra k K] (h : Algebra.trdeg k K < Cardinal.aleph0) :
    ∃ t : Finset K, ∀ x : K, IsAlgebraic (IntermediateField.adjoin k (t : Set K)) x := by
  have : FinTrdeg k K := finTrdeg_iff_trdeg.2 h
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k K
  have halg := hs.isAlgebraic_field
  refine ⟨(Set.finite_range (Subtype.val : s → K)).toFinset, fun x => ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact halg.isAlgebraic x

theorem exists_finset_isAlgebraic_adjoin_subfield_of_trdeg_lt {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (F₁ : Subfield Ω)
    (hF : ∀ c : k, algebraMap k Ω c ∈ F₁) (L : IntermediateField k Ω) (h : Algebra.trdeg k L < Cardinal.aleph0) :
    ∃ t : Finset Ω, ∀ x ∈ L, IsAlgebraic (IntermediateField.adjoin F₁ (t : Set Ω)) x := by
  classical
  obtain ⟨t', ht'⟩ := exists_finset_isAlgebraic_adjoin_of_finite_trdeg h
  refine ⟨t'.image (fun y : L => (y : Ω)), fun x hx => ?_⟩
  let M := IntermediateField.adjoin F₁ ((t'.image (fun y : L => (y : Ω)) : Finset Ω) : Set Ω)
  let N : IntermediateField k L := Subfield.toIntermediateField (Subfield.comap (L.val : L →+* Ω) M.toSubfield) (fun c => by
    show ((algebraMap k L c : L) : Ω) ∈ M
    exact M.algebraMap_mem ⟨algebraMap k Ω c, hF c⟩)
  have hle : IntermediateField.adjoin k (t' : Set L) ≤ N := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    show (y : Ω) ∈ M
    exact IntermediateField.subset_adjoin F₁ _ (by
      rw [Finset.coe_image]; exact ⟨y, hy, rfl⟩)
  let f : IntermediateField.adjoin k (t' : Set L) →+* M :=
    { toFun := fun r => ⟨((r : L) : Ω), hle r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (ht' ⟨x, hx⟩).ringHom_of_comp_eq f (L.val : L →+* Ω) f.injective (RingHom.ext fun _ => rfl)

section
variable {kk : Type u} [Field kk] (g : RankOneBase kk)

theorem exists_valuation_eq_uniformizer_zpow : ∀ c ∈ g.E₀, c ≠ 0 → ∃ n : ℤ, g.vE c = g.vE g.π ^ n := by
  have aux : ∀ n : ℕ, ∀ c ∈ g.E₀, g.vE c ≤ 1 → g.vE g.π ^ n < g.vE c → ∃ m : ℕ, g.vE c = g.vE g.π ^ m := by
    intro n
    induction n with
    | zero => intro c _ h1 h2; rw [pow_zero] at h2; exact absurd h1 (not_le.2 h2)
    | succ n ih =>
      intro c hc h1 h2
      by_cases h : g.vE c = 1
      · exact ⟨0, by rw [h, pow_zero]⟩
      · obtain ⟨y, hy, hy1, rfl⟩ := g.unif c hc (lt_of_le_of_ne h1 h)
        rw [map_mul, pow_succ'] at h2
        obtain ⟨m, hm⟩ := ih y hy hy1 (lt_of_mul_lt_mul_left h2 zero_le)
        exact ⟨m + 1, by rw [map_mul, hm, pow_succ']⟩
  have key : ∀ c ∈ g.E₀, c ≠ 0 → g.vE c ≤ 1 → ∃ m : ℕ, g.vE c = g.vE g.π ^ m := by
    intro c hc hc0 h1
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff g.vE).2 hc0)) g.π_lt
    exact aux n c hc h1 hn
  intro c hc hc0
  by_cases h1 : g.vE c ≤ 1
  · obtain ⟨m, hm⟩ := key c hc hc0 h1
    exact ⟨m, by rw [zpow_natCast]; exact hm⟩
  · have h2 : g.vE c⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h1).le
    obtain ⟨m, hm⟩ := key c⁻¹ (inv_mem hc) (inv_ne_zero hc0) h2
    refine ⟨-(m : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast, ← hm, map_inv₀, inv_inv]

theorem log_valuation_uniformizer_zpow (n : ℤ) : Real.log (((g.vE g.π ^ n : ℝ≥0) : ℝ)) = -(n : ℝ) := by
  rw [NNReal.coe_zpow, g.nrm, Real.log_zpow, Real.log_exp]; ring

theorem exists_log_valuation_eq_neg_of_mem_discreteSubfield (c : g.Eb) (hc : c ∈ g.E₀) (hc0 : c ≠ 0) : ∃ n : ℤ, Real.log ((g.vE c : ℝ≥0) : ℝ) = -(n : ℝ) := by
  obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow g c hc hc0
  exact ⟨n, by rw [hn, log_valuation_uniformizer_zpow]⟩

theorem valuation_pos (x : g.Eb) (hx : x ≠ 0) : 0 < ((g.vE x : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff g.vE).2 hx))

theorem exists_rat_valuation_eq_exp_neg (x : g.Eb) (hx : x ≠ 0) : ∃ q : ℚ, ((g.vE x : ℝ≥0) : ℝ) = Real.exp (-(q : ℝ)) := by
  classical
  obtain ⟨P, hP0, hPx⟩ := g.isAlgebraic_discreteSubfield x
  set d := P.natDegree
  let T : ℕ → g.Eb := fun i => ((P.coeff i : g.E₀) : g.Eb) * x ^ i
  have hsum : ∑ i ∈ Finset.range (d + 1), T i = 0 := by
    rw [← hPx, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have hvT : ∀ i, g.vE (T i) = g.vE ((P.coeff i : g.E₀) : g.Eb) * g.vE x ^ i := fun i => by
    simp only [T, map_mul, map_pow]
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range (d + 1)) (fun i => g.vE (T i)) ⟨0, by simp⟩
  have hlc : (P.coeff d : g.Eb) ≠ 0 := by
    have : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
    exact_mod_cast this
  have hTd : g.vE (T d) ≠ 0 := by
    rw [hvT]; exact mul_ne_zero ((Valuation.ne_zero_iff _).2 hlc) (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx))
  have hT0 : g.vE (T i0) ≠ 0 := by
    intro h0
    have := hmax d (by simp)
    rw [h0] at this
    exact hTd (le_antisymm this zero_le)
  have hj : ∃ j ∈ Finset.range (d + 1), j ≠ i0 ∧ g.vE (T j) = g.vE (T i0) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ j ∈ (Finset.range (d + 1)).erase i0, g.vE (T j) < g.vE (T i0) := fun j hj =>
      lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj)) (hno j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have h1 := Valuation.map_sum_lt g.vE hT0 hlt
    have h2 := Finset.add_sum_erase (Finset.range (d + 1)) T hi0
    rw [hsum] at h2
    have h3 : ∑ j ∈ (Finset.range (d + 1)).erase i0, T j = - T i0 := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
    rw [h3, Valuation.map_neg] at h1
    exact lt_irrefl _ h1
  obtain ⟨j, -, hji, hvj⟩ := hj
  have hne : ∀ i, g.vE (T i) ≠ 0 → ((P.coeff i : g.E₀) : g.Eb) ≠ 0 := fun i h h0 => h (by rw [hvT, (Valuation.zero_iff _).2 h0, zero_mul])
  have hc0 := hne i0 hT0
  have hcj := hne j (hvj ▸ hT0)
  obtain ⟨n0, hn0⟩ := exists_log_valuation_eq_neg_of_mem_discreteSubfield g _ (P.coeff i0).2 hc0
  obtain ⟨nj, hnj⟩ := exists_log_valuation_eq_neg_of_mem_discreteSubfield g _ (P.coeff j).2 hcj
  have hX := valuation_pos g x hx
  have hA0 := valuation_pos g _ hc0
  have hAj := valuation_pos g _ hcj
  have hlog := congrArg (fun z : ℝ≥0 => Real.log (z : ℝ)) hvj
  simp only [hvT, NNReal.coe_mul, NNReal.coe_pow] at hlog
  rw [Real.log_mul hAj.ne' (pow_pos hX _).ne', Real.log_mul hA0.ne' (pow_pos hX _).ne', Real.log_pow, Real.log_pow, hn0, hnj] at hlog
  have hd : ((i0 : ℝ) - (j : ℝ)) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hji.symm)
  refine ⟨-(((n0 : ℚ) - nj) / ((i0 : ℚ) - j)), ?_⟩
  rw [← Real.exp_log hX]
  congr 1
  push_cast
  field_simp
  linarith

theorem exists_valuation_eq_exp_neg_ratCast (q : ℚ) : ∃ y : g.Eb, y ≠ 0 ∧ ((g.vE y : ℝ≥0) : ℝ) = Real.exp (-(q : ℝ)) := by
  have hb : 0 < q.den := q.den_pos
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (g.π ^ q.num) hb
  have hz : g.π ^ q.num ≠ 0 := zpow_ne_zero _ g.π_ne
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hb.ne'] at hy; exact hz hy.symm
  refine ⟨y, hy0, ?_⟩
  have hY := valuation_pos g y hy0
  have h1 := congrArg (fun z : g.Eb => Real.log ((g.vE z : ℝ≥0) : ℝ)) hy
  simp only [map_pow, map_zpow₀, NNReal.coe_pow] at h1
  rw [Real.log_pow, log_valuation_uniformizer_zpow] at h1
  rw [← Real.exp_log hY]
  congr 1
  rw [Rat.cast_def]
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  linarith

end

theorem isAlgClosed_fieldRange {K L : Type u} [Field K] [Field L] [IsAlgClosed K] (f : K →+* L) : IsAlgClosed f.fieldRange :=
  IsAlgClosed.of_ringEquiv K f.fieldRange f.rangeRestrictFieldEquiv

theorem algebraicIndependent_fieldRange {kk κ : Type u} [Field kk] [Field κ] [Algebra kk κ] {n : ℕ} (a : Fin n → κ)
    (h : AlgebraicIndependent kk a) : AlgebraicIndependent (algebraMap kk κ).fieldRange a :=
  (algebraicIndependent_ringHom_iff_of_comp_eq (algebraMap kk κ).rangeRestrictFieldEquiv (RingHom.id κ)
    Function.injective_id (RingHom.ext fun _ => rfl)).2 h

@[reducible] noncomputable def toValuedField {kk : Type u} [Field kk] (g : RankOneBase kk) (p : ℕ) (e : ℝ)
    (hv : ((g.vE (p : g.Eb) : ℝ≥0) : ℝ) = Real.exp (-e)) : TeichmullerExpansion.TeichmullerSeries.MixedCharValuedField p e kk where
  F := g.Eb
  v := g.vE
  ρ := g.ρ
  ρ_surj := g.ρ_surj
  ρ_ker := g.ρ_ker
  v_p := hv

def valueGroup {p : ℕ} {e : ℝ} {kF : Type u} [Field kF] (D : TeichmullerExpansion.TeichmullerSeries.MixedCharValuedField p e kF) : AddSubgroup ℝ where
  carrier := {γ | D.IsValue γ}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x * y, ?_⟩
    rw [map_mul, NNReal.coe_mul, hx, hy, ← Real.exp_add]
    congr 1; ring
  neg_mem' := by
    rintro a ⟨x, hx⟩
    refine ⟨x⁻¹, ?_⟩
    rw [map_inv₀, NNReal.coe_inv, hx, ← Real.exp_neg]

theorem mixedCharHahnEmbedding_exists_of_isometricEmbedding (hE : TeichmullerExpansion.TeichmullerSeries.ExistsIsometricEmbedding.{u}) : MixedCharHahnEmbeddingExists.{u} := by
  intro kk _ _ g p _ _ _ e κ _ _ _ _ _ _ _ he hv
  have : IsAlgClosed (toValuedField g p e hv).F := g.ground.1
  obtain ⟨s, j, -, hiso, hres, hsub⟩ :=
    hE p e he kk κ (toValuedField g p e hv) (algebraMap kk κ) (valueGroup (toValuedField g p e hv)) (fun _ => Iff.rfl)
  let inst : Algebra g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ) := j.toAlgebra
  have hW : IsMixedCharHahnEmbedding g p e κ :=
    { compat := fun c => hiso c
      res := fun x => hres x
      coef := fun c γ => by
        have hs : ∀ γ, (j c).coeff γ ∈ (algebraMap kk κ).fieldRange.toSubring ∧ ((j c).coeff γ ≠ 0 → γ ∈ valueGroup (toValuedField g p e hv)) := hsub c
        obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 (hs γ).1
        exact ⟨a, ha.symm⟩
      supp := fun c γ hne => by
        have hs : ∀ γ, (j c).coeff γ ∈ (algebraMap kk κ).fieldRange.toSubring ∧ ((j c).coeff γ ≠ 0 → γ ∈ valueGroup (toValuedField g p e hv)) := hsub c
        obtain ⟨x, hx⟩ := (hs γ).2 hne
        have hx0 : x ≠ 0 := by
          rintro rfl
          have : ((g.vE (0 : g.Eb) : ℝ≥0) : ℝ) = Real.exp (-γ) := hx
          rw [map_zero, NNReal.coe_zero] at this
          exact (Real.exp_pos _).ne' this.symm
        obtain ⟨q, hq⟩ := exists_rat_valuation_eq_exp_neg g x hx0
        have : ((g.vE x : ℝ≥0) : ℝ) = Real.exp (-γ) := hx
        rw [hq] at this
        exact ⟨q, by linarith [Real.exp_injective this]⟩ }
  exact ⟨inst, hW⟩

end MixedCharHahnEmbedding
end Desingularization.SemistableReduction.LevelIdeals
