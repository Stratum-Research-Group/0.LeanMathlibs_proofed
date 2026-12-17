import Desingularization.SemistableReduction.LevelSubgroups.CoefficientsInSubfield
import Desingularization.SemistableReduction.LevelSubgroups.MonoidAlgebraLift
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

lemma norm_algEquiv_apply_eq {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (g : P ≃ₐ[k] P) (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have h1 := hg x hx
  have e : g x = (g x - x) + x := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne, max_eq_right h1.le]

lemma residue_mem_residueSubfield_of_mem {P : Type u} [NormedField P] [IsUltrametricDist P] {A : Subfield P} {a : P}
    (ha : a ∈ A) : residue a ∈ residueSubfield A := by
  by_cases h : ‖a‖ ≤ 1
  · exact residue_mem_residueSubfield ha h
  · rw [residue, dif_neg h]; exact (residueSubfield A).zero_mem

section
variable {κ : Type u} [Field κ] {m : ℕ} {F : Subfield κ}

lemma coeffsMemSubfield_mul {p q : MvPolynomial (Fin m) κ} (hp : CoeffsMemSubfield F p) (hq : CoeffsMemSubfield F q) : CoeffsMemSubfield F (p * q) := by
  rw [coeffsMemSubfield_iff_mem_range_map] at hp hq ⊢
  obtain ⟨p', rfl⟩ := hp; obtain ⟨q', rfl⟩ := hq
  exact ⟨p' * q', map_mul _ _ _⟩

lemma coeffsMemSubfield_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) κ) (h : ∀ i ∈ s, CoeffsMemSubfield F (f i)) :
    CoeffsMemSubfield F (∑ i ∈ s, f i) := fun I => by
  rw [MvPolynomial.coeff_sum]; exact F.sum_mem fun i hi => h i hi I

lemma coeffsMemSubfield_C {a : κ} (ha : a ∈ F) : CoeffsMemSubfield F (MvPolynomial.C a : MvPolynomial (Fin m) κ) := fun I => by
  rw [MvPolynomial.coeff_C]; split_ifs
  · exact ha
  · exact F.zero_mem

end

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

lemma isSmallSubfield_of_card_le (A : Subfield P) (hN : ∀ x ∈ S.N, x ∈ A) (hc : S.expansionCoeffSet ⊆ A) (hcard : #A ≤ max #S.N ℵ₀) :
    S.IsSmallSubfield A where
  K'A := fun x hx => hN x (S.K'_N hx)
  exA := fun h I => hc ⟨h, I, rfl⟩
  small := by
    have h1 : #(residueSubfield A) ≤ max #S.N ℵ₀ :=
      (card_residueSubfield_le A).trans (max_le hcard (le_max_right _ _))
    exact max_lt (h1.trans_lt (max_lt S.small.2 S.small.1)) S.small.1

lemma coeffsMemSubfield_reduction {A : Subfield P} {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hA : ∀ I, coeff I f ∈ A) :
    CoeffsMemSubfield (residueSubfield A) (reduction f) := fun I => by rw [coeff_reduction hf]; exact residue_mem_residueSubfield_of_mem (hA I)

lemma coeffsMemSubfield_reduction_sum_smul_expansion {A : Subfield P} (hA : S.IsSmallSubfield A) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ A) (h : Fin r → M) :
    CoeffsMemSubfield (residueSubfield A) (reduction (∑ s, c s • S.ex (h s))) :=
  coeffsMemSubfield_reduction (S.isRestricted_sum_smul_expansion c h) fun I => by
    rw [map_sum]
    exact A.sum_mem fun s _ => by rw [map_smul, smul_eq_mul]; exact A.mul_mem (hc s) (hA.exA _ _)

lemma coeffsMemSubfield_reducedActionPolynomial {A : Subfield P} (hA : S.IsSmallSubfield A) (C : S.CoordinateFrame) (hq : ∀ l t, C.q l t ∈ A)
    {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) (l : Fin m) : CoeffsMemSubfield (residueSubfield A) (S.reducedActionPolynomial C δ l) :=
  coeffsMemSubfield_sum _ _ fun t _ => coeffsMemSubfield_mul (coeffsMemSubfield_C (residue_mem_residueSubfield_of_mem (hq l t)))
    (S.coeffsMemSubfield_reduction_sum_smul_expansion hA _ (fun l' => hA.K'A (S.extendByZero_mem_baseField hδ ((C.F l).hA t l'))) _)

variable [CompleteSpace P]

lemma movesResiduePoint_zero_of_residue_eq_zero {A : Subfield P} (hA : S.IsSmallSubfield A) {δ : S.AA ≃+* S.AA} {w : Fin m → P} (hw : ∀ l, ‖w l‖ ≤ 1)
    (hmov : MovesResiduePoint η S.ex S.K' δ 0 w) (h0 : ∀ l, residue (w l) = 0) : MovesResiduePoint η S.ex S.K' δ 0 0 := by
  intro r c h hc hle
  have hm := hmov r c h hc hle
  set f := ∑ s, (c s : P) • S.ex (h s)
  have hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f := S.isRestricted_sum_smul_expansion _ _
  have hf1 : IsIntegralSeries f := S.isIntegralSeries_sum_smul_expansion hA _ hc _ hle
  have hz0 : ∀ l, ‖(0 : Fin m → P) l‖ ≤ 1 := fun l => by simp
  have eX : ∑ s, (c s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum w (S.ex (h s)) = Desingularization.NonarchimedeanAnalysis.evalTsum w f :=
    (eval_sum_smul _ _ (fun s => S.restr _) hw).symm
  have eY : ∑ s, (c s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum 0 (S.ex (h s)) = Desingularization.NonarchimedeanAnalysis.evalTsum 0 f :=
    (eval_sum_smul _ _ (fun s => S.restr _) hz0).symm
  have hX1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum w f‖ ≤ 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hw f (isBounded_of_isRestricted hf)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf1)
  have hY1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum 0 f‖ ≤ 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz0 f (isBounded_of_isRestricted hf)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf1)
  have hXY : ‖Desingularization.NonarchimedeanAnalysis.evalTsum w f - Desingularization.NonarchimedeanAnalysis.evalTsum 0 f‖ < 1 := by
    rw [← residue_eq_residue_iff hX1 hY1, residue_eval hf hf1 hw, residue_eval hf hf1 hz0]
    rw [show (fun l => residue (w l)) = fun l => residue ((0 : Fin m → P) l) from funext fun l => by
      rw [h0 l]; simp [residue_zero]]
  rw [eX] at hm
  rw [eY]
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum 0 f - ∑ s, (δ (c s) : P) * Desingularization.NonarchimedeanAnalysis.evalTsum 0 (S.ex (h s)) =
      -(Desingularization.NonarchimedeanAnalysis.evalTsum w f - Desingularization.NonarchimedeanAnalysis.evalTsum 0 f) + (Desingularization.NonarchimedeanAnalysis.evalTsum w f - ∑ s, (δ (c s) : P) * Desingularization.NonarchimedeanAnalysis.evalTsum 0 (S.ex (h s))) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hm)
  rwa [norm_neg]

lemma eval_reduction_extendByZero_eq_of_eval_invariant {δ : S.AA ≃+* S.AA} (u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    (hfix : ∀ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') →
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
      MvPolynomial.eval u (reduction (∑ s, (δ (c s) : P) • S.ex (h s))) =
        MvPolynomial.eval u (reduction (∑ s, (c s : P) • S.ex (h s)))) {r : ℕ} {h : Fin r → M} (F : S.Frame h)
    (t : Fin F.D) :
    MvPolynomial.eval u (reduction (∑ l', S.extendByZero δ (F.A t l') • S.ex (F.h' l'))) =
      MvPolynomial.eval u (reduction (∑ l', S.extendByZero 1 (F.A t l') • S.ex (F.h' l'))) := by
  have h1 := hfix _ (fun l' => ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩) F.h' (fun l' => F.hA t l') (F.orth.1 t)
  have e1 : ∑ l', S.extendByZero δ (F.A t l') • S.ex (F.h' l') =
      ∑ l', (δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩ : P) • S.ex (F.h' l') :=
    Finset.sum_congr rfl fun l' _ => by rw [← S.extendByZero_coe δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩]
  have e2 : ∑ l', S.extendByZero 1 (F.A t l') • S.ex (F.h' l') =
      ∑ l', ((⟨F.A t l', S.K'_AA _ (F.hA t l')⟩ : S.AA) : P) • S.ex (F.h' l') :=
    Finset.sum_congr rfl fun l' _ => by rw [S.extendByZero_one_apply _ (S.K'_AA _ (F.hA t l'))]
  rw [e1, e2]; exact h1

lemma eval_reducedActionPolynomial_eq_of_eval_invariant (C : S.CoordinateFrame) {δ : S.AA ≃+* S.AA} (u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    (hfix : ∀ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') →
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
      MvPolynomial.eval u (reduction (∑ s, (δ (c s) : P) • S.ex (h s))) =
        MvPolynomial.eval u (reduction (∑ s, (c s : P) • S.ex (h s)))) (l : Fin m) :
    MvPolynomial.eval u (S.reducedActionPolynomial C δ l) = MvPolynomial.eval u (S.reducedActionPolynomial C 1 l) := by
  rw [reducedActionPolynomial, reducedActionPolynomial, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, map_mul, S.eval_reduction_extendByZero_eq_of_eval_invariant u hfix (C.F l) t]

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
