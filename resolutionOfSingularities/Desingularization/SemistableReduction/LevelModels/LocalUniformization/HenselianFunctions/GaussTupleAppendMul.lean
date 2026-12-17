import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdmissibleEvalPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppend
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F] {N : ℕ}

theorem isGaussTuple_mul_of_isGaussTuple {L : IntermediateField k F} {b : Fin N → F} {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) L.val b ρ) (lam : Fin N → L) :
    IsGaussTuple (normValuation F) L.val (fun i => b i * lam i) (fun i => ρ i * ‖(lam i : F)‖₊) := by
  classical
  have hb := (norm_le_norm_eval₂_of_isGaussTuple hG).1
  refine isGaussTuple_of_norm_le (fun i => by rw [norm_mul, hb]; simp) fun p d => ?_
  let q : MvPolynomial (Fin N) L := ∑ e ∈ p.support, monomial e (p.coeff e * ∏ i, lam i ^ e i)
  have hq : eval₂ (L.val : L →+* F) b q = eval₂ (L.val : L →+* F) (fun i => b i * lam i) p := by
    rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.eval₂_eq_sum_support L.val (fun i => b i * lam i) p]
    simp only [q, eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [RingHom.coe_coe, map_mul, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
    simp only [IntermediateField.coe_val]
    ring
  have hqd : q.coeff d = p.coeff d * ∏ i, lam i ^ d i := by
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' p.support d]
    split_ifs with hd
    · rfl
    · rw [notMem_support_iff.1 hd, zero_mul]
  have hG' := (norm_le_norm_eval₂_of_isGaussTuple hG).2 q d
  rw [hqd, hq] at hG'
  refine le_trans (le_of_eq ?_) hG'
  change ‖((p.coeff d : L) : F)‖ * _ = ‖(((p.coeff d * ∏ i, lam i ^ d i : L)) : F)‖ * _
  simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, IntermediateField.coe_pow,
    norm_mul, norm_prod, norm_pow]
  simp only [mul_pow, Finset.prod_mul_distrib]; ring

theorem append_comp_finAddFlip {α : Type*} {m n : ℕ} (x : Fin m → α) (y : Fin n → α) :
    Fin.append x y ∘ finAddFlip = Fin.append y x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [finAddFlip_apply_castAdd]
  · simp [finAddFlip_apply_natAdd]

theorem isGaussTuple_append_mul_of_isGaussTuple {e : ℕ} {L L' : IntermediateField k F} {τ c : Fin e → F} {u : F} {ru : ℝ≥0} (hru : 0 < ru)
    (h1 : IsGaussTuple (normValuation F) L.val (Fin.append τ c) (Fin.append (fun _ => ru⁻¹) 1))
    (hL' : L ⊔ adjoin k (range (Fin.append τ c)) ≤ L')
    (h2 : IsGaussTuple (normValuation F) L'.val ![u] ![ru]) :
    IsGaussTuple (normValuation F) L.val (Fin.append ![u] (Fin.append (fun i => u * τ i) c)) (Fin.append ![ru] 1) := by
  have h2' := isGaussTuple_of_le hL' h2
  have h3 := CompatibleFamilies.isGaussTuple_append h1 h2'
  have h4 := isGaussTuple_comp_of_injective h3 finAddFlip.injective
  rw [append_comp_finAddFlip, append_comp_finAddFlip] at h4
  have h5 := isGaussTuple_sup_adjoin_of_append h4
  have hu : u ∈ L ⊔ adjoin k (range ![u]) :=
    (le_sup_right : adjoin k (range ![u]) ≤ _) (subset_adjoin _ _ ⟨0, rfl⟩)
  let lam : Fin (e + e) → (L ⊔ adjoin k (range ![u]) : IntermediateField k F) :=
    Fin.append (fun _ => ⟨u, hu⟩) (fun _ => 1)
  have h6 := isGaussTuple_mul_of_isGaussTuple h5 lam
  have hu0 : ‖u‖₊ = ru := by
    have := (norm_le_norm_eval₂_of_isGaussTuple h2).1 0
    ext; simpa using this
  have e1 : (fun i => Fin.append τ c i * ((lam i : _) : F)) = Fin.append (fun i => u * τ i) c := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [lam, mul_comm]
    · simp only [lam, Fin.append_right]; simp
  have e2 : (fun i => Fin.append (fun _ => ru⁻¹) (1 : Fin e → ℝ≥0) i * ‖((lam i : _) : F)‖₊) =
      (1 : Fin (e + e) → ℝ≥0) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [lam, hu0, inv_mul_cancel₀ hru.ne']
    · simp only [lam, Fin.append_right]; simp
  rw [e1, e2] at h6
  have h7 : IsGaussTuple (normValuation F) L.val ![u] ![ru] := isGaussTuple_of_le (le_sup_left.trans hL') h2
  exact CompatibleFamilies.isGaussTuple_append h7 h6

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
