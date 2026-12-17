import Desingularization.LogResolution.FFiniteResolution.GroundChange.RestrictedMultipliersSpan
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {σ τ : Type} {E : Type u} [CommRing E]

open Classical in
lemma coeff_rename_of_embedding (f : σ ↪ τ) (G : MvPowerSeries σ E) (K : τ →₀ ℕ) :
    coeff K (rename f G) =
      if ∀ t ∉ Set.range f, K t = 0 then coeff (Finsupp.comapDomain f K f.injective.injOn) G else 0 := by
  classical
  split_ifs with h
  · have hK : Finsupp.mapDomain f (Finsupp.comapDomain f K f.injective.injOn) = K := by
      apply Finsupp.mapDomain_comapDomain f f.injective
      intro t ht
      by_contra hn
      exact (Finsupp.mem_support_iff.1 ht) (h t hn)
    conv_lhs => rw [← hK]
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]
  · apply coeff_rename_eq_zero
    rintro ⟨I, rfl⟩
    apply h
    intro t ht
    exact Finsupp.mapDomain_of_notMem_range _ _ ht

end

section
variable {E Pf : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]

lemma evalFrame_eq_evalSeriesVia {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (G : MvPowerSeries (Fin m) E) :
    evalFrame ι x G = evalSeriesVia ι x G := by
  unfold evalFrame Desingularization.NonarchimedeanAnalysis.evalTsum evalSeriesVia monomialValue
  simp only [coeff_map]

lemma evalFrame_coe {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (Q : MvPolynomial (Fin m) E) :
    evalFrame ι x (Q : MvPowerSeries (Fin m) E) = MvPolynomial.eval₂ ι x Q := by
  rw [evalFrame_eq_evalSeriesVia, evalSeriesVia_coe]

lemma evalFrame_C {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (c : E) : evalFrame ι x (C c) = ι c := by
  rw [← MvPolynomial.coe_C, evalFrame_coe, MvPolynomial.eval₂_C]

lemma evalFrame_one {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) : evalFrame ι x 1 = 1 := by
  have := evalFrame_C ι x 1; rwa [map_one, map_one] at this

lemma evalFrame_X {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (l : Fin m) : evalFrame ι x (X l) = x l := by
  rw [← MvPolynomial.coe_X, evalFrame_coe, MvPolynomial.eval₂_X]

lemma isRestricted_X {m : ℕ} (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (X l : MvPowerSeries (Fin m) E) := by
  rw [← MvPolynomial.coe_X]; exact isRestricted_coe _

lemma evalFrame_rename {m m' : ℕ} (ι : E →+* Pf) (f : Fin m ↪ Fin m') (x : Fin m → Pf) (x' : Fin m' → Pf)
    (hx : ∀ l, x' (f l) = x l) (G : MvPowerSeries (Fin m) E) : evalFrame ι x' (rename f G) = evalFrame ι x G := by
  classical
  unfold evalFrame Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [← rename_map]
  symm
  rw [← (Finsupp.mapDomain_injective f.injective).tsum_eq
    (f := fun K => coeff K (rename f (map ι G)) * K.prod fun l e => x' l ^ e)]
  · congr 1
    funext I
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, Finsupp.embDomain_eq_mapDomain,
      Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]
    simp only [hx]
  · intro K hK
    by_contra hn
    apply hK
    show coeff K (rename f (map ι G)) * _ = 0
    rw [coeff_rename_eq_zero _ _ hn, zero_mul]

variable [CompleteSpace Pf] {m : ℕ} {ι : E →+* Pf} {x : Fin m → Pf}

lemma evalFrame_add (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) {G H : MvPowerSeries (Fin m) E}
    (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) : evalFrame ι x (G + H) = evalFrame ι x G + evalFrame ι x H := by
  simp only [evalFrame_eq_evalSeriesVia]; exact evalSeriesVia_add hι norm_one.le hx hG hH

lemma evalFrame_sub (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) {G H : MvPowerSeries (Fin m) E}
    (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) : evalFrame ι x (G - H) = evalFrame ι x G - evalFrame ι x H := by
  simp only [evalFrame_eq_evalSeriesVia]; exact evalSeriesVia_sub hι norm_one.le hx hG hH

lemma evalFrame_mul (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) {G H : MvPowerSeries (Fin m) E}
    (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) : evalFrame ι x (G * H) = evalFrame ι x G * evalFrame ι x H := by
  simp only [evalFrame_eq_evalSeriesVia]; exact evalSeriesVia_mul hι norm_one.le hx hG hH

lemma evalFrame_sum (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) {ι' : Type*} (s : Finset ι')
    (G : ι' → MvPowerSeries (Fin m) E) (hG : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (G i)) :
    evalFrame ι x (∑ i ∈ s, G i) = ∑ i ∈ s, evalFrame ι x (G i) := by
  simp only [evalFrame_eq_evalSeriesVia]; exact evalSeriesVia_sum hι norm_one.le hx s G hG

lemma norm_evalFrame_le_supNorm (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) {G : MvPowerSeries (Fin m) E}
    (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) : ‖evalFrame ι x G‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := by
  rw [evalFrame_eq_evalSeriesVia]; exact norm_evalSeriesVia_le hι norm_one.le hx (supNorm_nonneg G) (norm_coeff_le_supNorm hG)

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m M1 : ℕ}

noncomputable def setYZeroRingHom : MvPowerSeries (Fin m ⊕ Fin M1) E →+* MvPowerSeries (Fin m) E :=
  (killCompl (R := E) (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1)).toRingHom

lemma restrictYZero_eq_setYZeroRingHom (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero f = setYZeroRingHom f := by
  ext J
  simp [setYZeroRingHom, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
  exact rfl

lemma setYZeroRingHom_frameCoordInl (l : Fin m) : setYZeroRingHom (M1 := M1) (frameCoordInl l : MvPowerSeries (Fin m ⊕ Fin M1) E) = frameCoord l := by
  unfold frameCoordInl frameCoord; split_ifs
  · exact map_one _
  · exact killCompl_X (R := E) (e := (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1)) l

lemma setYZeroRingHom_X_inr (r : Fin M1) : setYZeroRingHom (m := m) (X (Sum.inr r) : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 :=
  killCompl_X_eq_zero (R := E) (e := (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1))
    (by rintro ⟨l, hl⟩; cases hl)

lemma setYZeroRingHom_C (c : E) : setYZeroRingHom (m := m) (M1 := M1) (C c) = C c := killCompl_C (R := E) c

lemma isRestricted_frameCoord (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (frameCoord l : MvPowerSeries (Fin m) E) := by
  unfold frameCoord; split_ifs
  · exact isRestricted_one
  · exact isRestricted_X l

lemma isRestricted_restrictYZero {R ε : ℝ} (hR : 1 ≤ R) {f : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : IsWeightedRestricted R ε f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero f) := by
  intro δ hδ
  apply ((hf δ hδ).preimage (Finsupp.mapDomain_injective Sum.inl_injective).injOn).subset
  intro J hJ
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hJ ⊢
  change δ ≤ ‖coeff (Finsupp.mapDomain Sum.inl J) f‖ at hJ
  rw [coeff_apply] at hJ
  have h0 : (Finsupp.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin M1) J).sum
      (fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) = 0 := by
    rw [Finsupp.sum_mapDomain_index (by intro i; rcases i <;> rfl) (by intro i m1 m2; rcases i <;> simp)]
    simp [Finsupp.sum]
  rw [h0, pow_zero, mul_one]
  exact hJ.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR))

lemma restrictYZero_rename {m' M1' : ℕ} (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1')
    (G : MvPowerSeries (Fin m ⊕ Fin M1) E) :
    restrictYZero (rename (e.sumMap e1) G) = rename e (restrictYZero G) := by
  classical
  ext J
  change coeff (Finsupp.mapDomain Sum.inl J) (rename (e.sumMap e1) G) = _
  rw [coeff_rename_of_embedding, coeff_rename_of_embedding]
  have hcond : (∀ t ∉ Set.range (e.sumMap e1), (Finsupp.mapDomain Sum.inl J : Fin m' ⊕ Fin M1' →₀ ℕ) t = 0) ↔
      ∀ k ∉ Set.range e, J k = 0 := by
    constructor
    · intro h k hk
      have := h (Sum.inl k) (by
        rintro ⟨i, hi⟩
        rcases i with l | r
        · exact hk ⟨l, by simpa using hi⟩
        · simp at hi)
      rwa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at this
    · intro h t ht
      rcases t with k | r
      · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        exact h k (by rintro ⟨l, rfl⟩; exact ht ⟨Sum.inl l, rfl⟩)
      · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨l, hl⟩; cases hl)
  by_cases hc : ∀ k ∉ Set.range e, J k = 0
  · rw [if_pos (hcond.2 hc), if_pos hc]
    change _ = coeff (Finsupp.mapDomain Sum.inl _) G
    refine congrArg (fun K => coeff K G) (Finsupp.ext fun i => ?_)
    rcases i with l | r
    · rw [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.comapDomain_apply]
      change (Finsupp.mapDomain Sum.inl J : Fin m' ⊕ Fin M1' →₀ ℕ) (Sum.inl (e l)) = _
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    · rw [Finsupp.comapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨l, hl⟩; cases hl)]
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨l, hl⟩; cases hl)).symm
  · rw [if_neg (fun h => hc (hcond.1 h)), if_neg hc]

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
