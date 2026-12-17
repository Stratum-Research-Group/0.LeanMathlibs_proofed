import Desingularization.SemistableReduction.AdditivePolynomials.IntegralClassesAndOrbits
import Desingularization.SemistableReduction.TaylorPolydiscs.HullPointsJacobian
import Desingularization.SemistableReduction.TaylorPolydiscs.ValuationResidue
import Desingularization.SemistableReduction.LevelSubgroups.RestrictedPowerSeries
import Desingularization.CompleteValuedFields.TruncBoxSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.PerfectSubfieldTaylorSubstitution

section
variable {p : ℕ} {σ : Type} {P : Type u} [NormedField P]

lemma charP_mvPowerSeries [CharP P p] : CharP (MvPowerSeries σ P) p :=
  charP_of_injective_algebraMap (algebraMap P (MvPowerSeries σ P)).injective p

lemma eq_C_of_forall_exists_pow_pow_eq [Fact p.Prime] [CharP P p] {R : Type*} [CommRing R] (τ : R →+* MvPowerSeries σ P)
    (ι : R →+* P) (hc : ∀ y, constantCoeff (τ y) = ι y) (x : R) (hx : ∀ N : ℕ, ∃ y, y ^ p ^ N = x) :
    τ x = C (ι x) := by
  classical
  haveI := charP_mvPowerSeries (σ := σ) (P := P) (p := p)
  ext I
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, hc, coeff_zero_C]
  rw [coeff_C, if_neg hI]
  obtain ⟨y, hy⟩ := hx I.degree
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hdeg : I.degree < p ^ I.degree := Nat.lt_pow_self hp
  set g := τ y - C (ι y) with hg
  have hg0 : constantCoeff g = 0 := by rw [hg, map_sub, hc, constantCoeff_C, sub_self]
  have hsupp : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := by
    intro J hJ
    have : J = 0 := by
      exact (Finsupp.degree_eq_zero_iff J).1 (by omega)
    subst this; rw [coeff_zero_eq_constantCoeff_apply, hg0]
  have hpow := hsupp.pow (p ^ I.degree)
  rw [one_mul] at hpow
  have : τ x = C (ι y) ^ p ^ I.degree + g ^ p ^ I.degree := by
    rw [← hy, map_pow, ← add_pow_char_pow, hg, add_sub_cancel]
  rw [this, map_add, ← map_pow, coeff_C, if_neg hI, zero_add, hpow I hdeg]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ)

lemma hasSubst_originLift : HasSubst Y.T.lift := hasSubst_of_constantCoeff_zero fun a => (Y.T.lift_int a).2

noncomputable def taylorSubst : Y.T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P :=
  (substAlgHom (hasSubst_originLift Y)).toRingHom.comp Y.T.taylor

lemma taylorSubst_apply (x : Y.T.KK) : taylorSubst Y x = subst Y.T.lift (Y.T.taylor x) := by
  simp [taylorSubst, coe_substAlgHom]

lemma taylorSubst_map_eq_expansion (h : K) : taylorSubst Y ⟨η h, Y.T.L_le h⟩ = Y.T.H.ex ⟨h, trivial⟩ := by
  rw [taylorSubst_apply]; exact Y.T.lift_L h

lemma norm_coeff_taylorSubst_le (x : Y.T.KK) (I) : ‖coeff I (taylorSubst Y x)‖ ≤ ‖x‖ := by
  rw [taylorSubst_apply]
  exact Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.norm_coeff_subst_le (fun a => (Y.T.lift_int a).2)
    (fun a => (Y.T.lift_int a).1) (norm_nonneg _) (Y.T.norm_coeff_taylor_le x) I

lemma constantCoeff_taylorSubst (x : Y.T.KK) : constantCoeff (taylorSubst Y x) = x := by
  classical
  rw [taylorSubst_apply, constantCoeff_subst (hasSubst_originLift Y), finsum_eq_single _ 0]
  · simp [Y.T.constantCoeff_taylor x]
  · intro d hd
    have : ∃ s, d s ≠ 0 := by
      by_contra h; push_neg at h; exact hd (Finsupp.ext h)
    obtain ⟨s, hs⟩ := this
    simp only [smul_eq_mul]
    convert mul_zero _
    rw [map_finsuppProd]
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hs) (by simp only [map_pow, (Y.T.lift_int s).2, zero_pow hs])

lemma constantCoeff_toDisc (i : Fin j) : constantCoeff (Y.T.st i) = 0 := by
  rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma taylorSubst_coeffField (x : Y.T.K') : taylorSubst Y ⟨x, Y.T.le₂ x.2⟩ = (C (x : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) := by
  rw [taylorSubst_apply, Y.tay'_eq, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_toDisc Y))
    (hasSubst_originLift Y)]
  have : (fun i => subst Y.T.lift (Y.T.st i)) = (0 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) := by
    funext i; exact Y.T.lift_st i
  rw [this, subst_zero_eq_C_constantCoeff, Y.tay'_c]
  ext I; simp [coeff_map]

lemma taylorSubst_of_mem_coeffField {x : Y.T.KK} (hx : (x : P) ∈ Y.T.K') : taylorSubst Y x = (C (x : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) :=
  taylorSubst_coeffField Y ⟨x, hx⟩

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]

lemma exists_sum_mul_of_mem_closure_union_range (η : K →ₐ[k] P) (A : Subring P) {y : P}
    (hy : y ∈ Subring.closure ((A : Set P) ∪ Set.range η)) :
    ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → K), (∀ i, c i ∈ A) ∧ y = ∑ i, c i * η (h i) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨g, rfl⟩
    · exact ⟨1, fun _ => x, fun _ => 1, fun _ => hx, by simp⟩
    · exact ⟨1, fun _ => 1, fun _ => g, fun _ => A.one_mem, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  | one => exact ⟨1, fun _ => 1, fun _ => 1, fun _ => A.one_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, c, h, hc, rfl⟩ := hx
    obtain ⟨r', c', h', hc', rfl⟩ := hy
    refine ⟨r + r', Fin.append c c', Fin.append h h', fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact hc i
      · rw [Fin.append_right]; exact hc' i
    · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  | neg x _ hx =>
    obtain ⟨r, c, h, hc, rfl⟩ := hx
    exact ⟨r, fun i => -c i, h, fun i => A.neg_mem (hc i), by simp [Finset.sum_neg_distrib]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, c, h, hc, rfl⟩ := hx
    obtain ⟨r', c', h', hc', rfl⟩ := hy
    refine ⟨r * r', fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2,
      fun i => h (finProdFinEquiv.symm i).1 * h' (finProdFinEquiv.symm i).2,
      fun i => A.mul_mem (hc _) (hc' _), ?_⟩
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun q => by
      simp only [Equiv.symm_apply_apply, map_mul]; ring
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ)

lemma coeffField_smul_eq_C_mul (c : Y.T.K') (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) : c • f = C (c : P) * f := by
  rw [Subfield.smul_def, smul_eq_C_mul]

lemma exists_taylorSubst_eq_of_mem_span {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} (hf : f ∈ Submodule.span Y.T.K' (Set.range Y.T.H.ex)) :
    ∃ y : Y.T.KK, (y : P) ∈ Subring.closure ((Y.T.K' : Set P) ∪ Set.range η) ∧ taylorSubst Y y = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    refine ⟨⟨η g.1, Y.T.L_le g.1⟩, Subring.subset_closure (Or.inr ⟨g.1, rfl⟩), ?_⟩
    exact taylorSubst_map_eq_expansion Y g.1
  | zero => exact ⟨0, Subring.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Subring.add_mem _ ha hb, map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨⟨c, Y.T.le₂ c.2⟩ * a, Subring.mul_mem _ (Subring.subset_closure (Or.inl c.2)) ha, ?_⟩
    rw [map_mul, taylorSubst_coeffField, coeffField_smul_eq_C_mul]

lemma exists_pow_pow_eq_of_mem_perfectField {x : P} (hx : x ∈ Y.T.P₀) (N : ℕ) : ∃ y ∈ Y.T.P₀, y ^ p ^ N = x := by
  induction N generalizing x with
  | zero => exact ⟨x, hx, by simp⟩
  | succ N ih =>
    obtain ⟨z, hz, rfl⟩ := Y.T.P₀_perf x hx
    obtain ⟨y, hy, rfl⟩ := ih hz
    exact ⟨y, hy, by rw [← pow_mul, pow_succ]⟩

lemma mem_ambientField_of_mem_perfectField {x : P} (hx : x ∈ Y.T.P₀) : x ∈ Y.T.KK := Y.T.le₂ (Y.T.le₁ hx)

lemma taylor_of_mem_perfectField [Fact p.Prime] [CharP P p] {x : P} (hx : x ∈ Y.T.P₀) :
    Y.T.taylor ⟨x, mem_ambientField_of_mem_perfectField Y hx⟩ = C x := by
  have := eq_C_of_forall_exists_pow_pow_eq (p := p) Y.T.taylor Y.T.KK.subtype Y.T.constantCoeff_taylor ⟨x, mem_ambientField_of_mem_perfectField Y hx⟩ fun N => by
    obtain ⟨y, hy, hyx⟩ := exists_pow_pow_eq_of_mem_perfectField Y hx N
    exact ⟨⟨y, mem_ambientField_of_mem_perfectField Y hy⟩, Subtype.ext (by simpa using hyx)⟩
  simpa using this

end

lemma charP_of_algebra {k P : Type u} [Field k] [Field P] [Algebra k P] (p : ℕ) [CharP k p] : CharP P p :=
  charP_of_injective_algebraMap (algebraMap k P).injective p

end Desingularization.SemistableReduction.AdditivePolynomials.PerfectSubfieldTaylorSubstitution
