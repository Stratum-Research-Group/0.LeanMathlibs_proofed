import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ExtensionFieldMembership
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LatticeConjugation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

lemma isometry_of_mem {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (g : P ≃ₐ[k] P) (hg : MemValueGroup g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have h1 := hg x hx
  have e : g x = (g x - x) + x := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne, max_eq_right h1.le]

lemma restrict_mem {P : Type u} [NormedField P] [IsUltrametricDist P] {A : Subfield P} {a : P}
    (ha : a ∈ A) : residueElement a ∈ residueFieldMap A := by
  by_cases h : ‖a‖ ≤ 1
  · exact reduction_mem_reductionField ha h
  · rw [residueElement, dif_neg h]; exact (residueFieldMap A).zero_mem

section
variable {κ : Type u} [Field κ] {m : ℕ} {F : Subfield κ}

lemma mul_mem {p q : MvPolynomial (Fin m) κ} (hp : MemExtensionField F p) (hq : MemExtensionField F q) : MemExtensionField F (p * q) := by
  rw [mem_iff] at hp hq ⊢
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  exact ⟨p' * q', map_mul _ _ _⟩

lemma sum_mem {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) κ) (h : ∀ i ∈ s, MemExtensionField F (f i)) :
    MemExtensionField F (∑ i ∈ s, f i) := fun I => by
  rw [MvPolynomial.coeff_sum]; exact F.sum_mem fun i hi => h i hi I

lemma C_mem {a : κ} (ha : a ∈ F) : MemExtensionField F (MvPolynomial.C a : MvPolynomial (Fin m) κ) := fun I => by
  rw [MvPolynomial.coeff_C]; split_ifs
  · exact ha
  · exact F.zero_mem

end

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExtensionData k P η M m)

lemma isSmooth_of_spec (A : Subfield P) (hN : ∀ x ∈ S.N, x ∈ A) (hc : S.coefficients ⊆ A) (hcard : #A ≤ max #S.N ℵ₀) :
    S.Smallness A where
  K'A := fun x hx => hN x (S.K'_N hx)
  exA := fun h I => hc ⟨h, I, rfl⟩
  small := by
    have h1 : #(residueFieldMap A) ≤ max #S.N ℵ₀ :=
      (card_reductionField A).trans (max_le hcard (le_max_right _ _))
    exact max_lt (h1.trans_lt (max_lt S.small.2 S.small.1)) S.small.1

lemma reduction_mem {A : Subfield P} {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hA : ∀ I, coeff I f ∈ A) :
    MemExtensionField (residueFieldMap A) (reducedSeries f) := fun I => by rw [coeff_seriesReduction hf]; exact restrict_mem (hA I)

lemma reduction_linear_mem {A : Subfield P} (hA : S.Smallness A) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ A) (h : Fin r → M) :
    MemExtensionField (residueFieldMap A) (reducedSeries (∑ s, c s • S.ex (h s))) :=
  reduction_mem (S.isRestricted_linear c h) fun I => by
    rw [map_sum]
    exact A.sum_mem fun s _ => by rw [map_smul, smul_eq_mul]; exact A.mul_mem (hc s) (hA.exA _ _)

lemma operator_mem {A : Subfield P} (hA : S.Smallness A) (C : S.CoordinateFrame) (hq : ∀ l t, C.q l t ∈ A)
    {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) (l : Fin m) : MemExtensionField (residueFieldMap A) (S.derivative C δ l) :=
  sum_mem _ _ fun t _ => mul_mem (C_mem (restrict_mem (hq l t)))
    (S.reduction_linear_mem hA _ (fun l' => hA.K'A (S.action_mem hδ ((C.F l).hA t l'))) _)

variable [CompleteSpace P]

lemma map_zero {A : Subfield P} (hA : S.Smallness A) {δ : S.AA ≃+* S.AA} {w : Fin m → P} (hw : ∀ l, ‖w l‖ ≤ 1)
    (hmov : MovedSet η S.ex S.K' δ 0 w) (h0 : ∀ l, residueElement (w l) = 0) : MovedSet η S.ex S.K' δ 0 0 := by
  intro r c h hc hle
  have hm := hmov r c h hc hle
  set f := ∑ s, (c s : P) • S.ex (h s)
  have hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f := S.isRestricted_linear _ _
  have hf1 : IsIntegralElement f := S.isIntegral_linear hA _ hc _ hle
  have hz0 : ∀ l, ‖(0 : Fin m → P) l‖ ≤ 1 := fun l => by simp
  have eX : ∑ s, (c s : P) * evalAt w (S.ex (h s)) = evalAt w f :=
    (isLinearMap_eval _ _ (fun s => S.restr _) hw).symm
  have eY : ∑ s, (c s : P) * evalAt 0 (S.ex (h s)) = evalAt 0 f :=
    (isLinearMap_eval _ _ (fun s => S.restr _) hz0).symm
  have hX1 : ‖evalAt w f‖ ≤ 1 := (norm_eval_le hw f (hasBoundedCoeffs_of_isRestricted hf)).trans (supNorm_le zero_le_one hf1)
  have hY1 : ‖evalAt 0 f‖ ≤ 1 := (norm_eval_le hz0 f (hasBoundedCoeffs_of_isRestricted hf)).trans (supNorm_le zero_le_one hf1)
  have hXY : ‖evalAt w f - evalAt 0 f‖ < 1 := by
    rw [← reduction_eq_iff hX1 hY1, reduction_eval hf hf1 hw, reduction_eval hf hf1 hz0]
    rw [show (fun l => residueElement (w l)) = fun l => residueElement ((0 : Fin m → P) l) from funext fun l => by
      rw [h0 l]; simp [reduction_zero]]
  rw [eX] at hm
  rw [eY]
  have e : evalAt 0 f - ∑ s, (δ (c s) : P) * evalAt 0 (S.ex (h s)) =
      -(evalAt w f - evalAt 0 f) + (evalAt w f - ∑ s, (δ (c s) : P) * evalAt 0 (S.ex (h s))) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hm)
  rwa [norm_neg]

lemma operator_term {δ : S.AA ≃+* S.AA} (u : Fin m → residue P)
    (hfix : ∀ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') →
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
      MvPolynomial.eval u (reducedSeries (∑ s, (δ (c s) : P) • S.ex (h s))) =
        MvPolynomial.eval u (reducedSeries (∑ s, (c s : P) • S.ex (h s)))) {r : ℕ} {h : Fin r → M} (F : S.Frame h)
    (t : Fin F.D) :
    MvPolynomial.eval u (reducedSeries (∑ l', S.derivationAction δ (F.A t l') • S.ex (F.h' l'))) =
      MvPolynomial.eval u (reducedSeries (∑ l', S.derivationAction 1 (F.A t l') • S.ex (F.h' l'))) := by
  have h1 := hfix _ (fun l' => ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩) F.h' (fun l' => F.hA t l') (F.orth.1 t)
  have e1 : ∑ l', S.derivationAction δ (F.A t l') • S.ex (F.h' l') =
      ∑ l', (δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩ : P) • S.ex (F.h' l') :=
    Finset.sum_congr rfl fun l' _ => by rw [← S.action_eq δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩]
  have e2 : ∑ l', S.derivationAction 1 (F.A t l') • S.ex (F.h' l') =
      ∑ l', ((⟨F.A t l', S.K'_AA _ (F.hA t l')⟩ : S.AA) : P) • S.ex (F.h' l') :=
    Finset.sum_congr rfl fun l' _ => by rw [S.action_one _ (S.K'_AA _ (F.hA t l'))]
  rw [e1, e2]; exact h1

lemma operator_apply_eq_self (C : S.CoordinateFrame) {δ : S.AA ≃+* S.AA} (u : Fin m → residue P)
    (hfix : ∀ (r : ℕ) (c : Fin r → S.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ S.K') →
      ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
      MvPolynomial.eval u (reducedSeries (∑ s, (δ (c s) : P) • S.ex (h s))) =
        MvPolynomial.eval u (reducedSeries (∑ s, (c s : P) • S.ex (h s)))) (l : Fin m) :
    MvPolynomial.eval u (S.derivative C δ l) = MvPolynomial.eval u (S.derivative C 1 l) := by
  rw [derivative, derivative, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, map_mul, S.operator_term u hfix (C.F l) t]

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
