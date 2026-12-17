import Desingularization.SemistableReduction.TaylorPolydiscs.ResidueSubfield
open Polynomial

namespace Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {P : Type*} [NormedField P] [IsUltrametricDist P]

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (t : ι → P) (h : ∀ i, ‖t i‖ ≤ 1) :
    ‖∑ i ∈ s, t i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_le_one (h a) ih

lemma residue_sum {ι : Type*} (s : Finset ι) (t : ι → P) (h : ∀ i, ‖t i‖ ≤ 1) :
    residue (∑ i ∈ s, t i) = ∑ i ∈ s, residue (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residue_add (h a) (norm_sum_le_one s t h), ih]

variable {E₂ : Type*} [NormedField E₂] [IsUltrametricDist E₂]

lemma exists_graphFst_near_of_monic_eval_lt_one {A : Subfield P} {G : Subring (P × E₂)} (hG : IsIsometricGraph A G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (u : P) :
    ∀ n, ∀ f : G[X], f.Monic → f.natDegree = n → ‖f.eval₂ (graphFst G) u‖ < 1 →
      ∃ c : G, ‖u - graphFst G c‖ < 1 := by
  intro n
  induction n with
  | zero =>
    intro f hf hn h
    have h1 : f = 1 := by
      have hc := hf.coeff_natDegree
      rw [hn] at hc
      rw [eq_C_of_natDegree_eq_zero hn, hc, C_1]
    rw [h1, eval₂_one, norm_one] at h
    exact absurd h (lt_irrefl _)
  | succ n ih =>
    intro f hf hn h
    obtain ⟨c, hc⟩ := hroot f (by omega)
    set q := f /ₘ (X - C c)
    have e : (X - C c) * q = f := mul_divByMonic_eq_iff_isRoot.2 hc
    have hq : q.Monic := (monic_X_sub_C c).of_mul_monic_left (by rw [e]; exact hf)
    have hdeg := (monic_X_sub_C c).natDegree_mul' hq.ne_zero
    rw [e, natDegree_X_sub_C] at hdeg
    by_cases hc1 : ‖u - graphFst G c‖ < 1
    · exact ⟨c, hc1⟩
    · push Not at hc1
      refine ih q hq (by omega) ?_
      rw [← e, eval₂_mul, norm_mul] at h
      simp only [eval₂_sub, eval₂_X, eval₂_C] at h
      exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) hc1) h

lemma exists_graphFst_near_of_residue_isRoot {A : Subfield P} {G : Subring (P × E₂)} (hG : IsIsometricGraph A G)
    (hroot : ∀ p : G[X], 0 < p.natDegree → ∃ c : G, p.IsRoot c) (u : P) (hu : ‖u‖ ≤ 1)
    (q : (Desingularization.NonarchimedeanAnalysis.NormResidueField P)[X]) (hq : q.Monic) (hq0 : 0 < q.natDegree) (hqc : ∀ i, ∃ c : G, ‖graphFst G c‖ ≤ 1 ∧ residue (graphFst G c) = q.coeff i)
    (hqu : q.eval (residue u) = 0) : ∃ c : G, ‖u - graphFst G c‖ < 1 := by
  set n := q.natDegree
  choose c hc1 hc2 using fun i : Fin n => hqc i
  let f : G[X] := X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
  have hdl : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
    degree_sum_fin_lt _
  have hf : f.Monic := monic_X_pow_add hdl
  have hfn : f.natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine exists_graphFst_near_of_monic_eval_lt_one hG hroot u n f hf hfn ?_
  have hev : f.eval₂ (graphFst G) u = u ^ n + ∑ i : Fin n, graphFst G (c i) * u ^ (i : ℕ) := by
    simp [f, eval₂_finsetSum]
  have hpow : ∀ i : ℕ, ‖u ^ i‖ ≤ 1 := fun i => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  have hterm : ∀ i : Fin n, ‖graphFst G (c i) * u ^ (i : ℕ)‖ ≤ 1 := fun i =>
    norm_mul_le_one (hc1 i) (hpow i)
  have hun : ‖u ^ n‖ ≤ 1 := hpow n
  have hle : ‖f.eval₂ (graphFst G) u‖ ≤ 1 := by
    rw [hev]; exact norm_add_le_one hun (norm_sum_le_one _ _ hterm)
  rw [← residue_eq_zero_iff_norm_lt_one hle, hev, residue_add hun (norm_sum_le_one _ _ hterm), residue_pow hu,
    residue_sum _ _ hterm]
  simp only [fun i : Fin n => residue_mul (hc1 i) (hpow (i : ℕ)), residue_pow hu, hc2]
  have := hq.as_sum
  rw [this, eval_add, eval_pow, eval_X, eval_finsetSum] at hqu
  simp only [eval_mul, eval_C, eval_pow, eval_X] at hqu
  rw [← hqu, Fin.sum_univ_eq_sum_range (fun i => q.coeff i * residue u ^ i)]

end Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs
