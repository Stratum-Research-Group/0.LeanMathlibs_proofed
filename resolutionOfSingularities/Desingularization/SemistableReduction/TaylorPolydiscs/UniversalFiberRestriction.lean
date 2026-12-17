import Desingularization.SemistableReduction.TaylorPolydiscs.VirtualCoordinatesUniversalFiber
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
  {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P}

theorem exists_restrictFiber_isUniversalPolydiscFiber (hVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (j : ℕ) (b : Desingularization.NonarchimedeanAnalysis.FinBelow n j → L) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → L)
    (hrel : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k L) (Sum.elim b y))
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ (b m))) :
    ∃ Ψ : L →ₐ[k] MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P, (∀ h, Ψ h = restrictToFrameVariables (j := j) (Φ h)) ∧
      IsUniversalPolydiscFiber (IntermediateField.adjoin k (Set.range b)) y η Ψ := by
  classical
  let e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j ↪ Fin n := Function.Embedding.subtype _
  let Ψ : L →ₐ[k] MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P := ((killCompl (R := P) e).restrictScalars k).comp Φ
  have hΨ : ∀ h, Ψ h = killCompl e (Φ h) := fun h => rfl
  have hfib : ∀ h, Ψ h = restrictToFrameVariables (j := j) (Φ h) := fun h => by
    ext I; rw [hΨ, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]; rfl
  have hΨc : ∀ h, constantCoeff (Ψ h) = η h := fun h => by
    rw [← coeff_zero_eq_constantCoeff_apply, hΨ, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hVC.const]
  have hcoef1 : ∀ (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) h, coeff (Finsupp.single v 1) (Ψ h) =
      coeff (Finsupp.single (v : Fin n) 1) (Φ h) := fun v h => by
    rw [hΨ, coeff_killCompl, Finsupp.embDomain_single]; rfl
  have hΨb : ∀ i, Ψ (b i) = C (η (b i)) := fun i => by
    ext I
    rw [hΨ, coeff_killCompl, coeff_C]
    split_ifs with hI
    · subst hI; rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, hVC.const]
    · by_contra hne
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 hI
      have := hb i _ hne (e v) (by rw [Finsupp.support_embDomain]; exact Finset.mem_map_of_mem e hv)
      have h2 := v.2
      simp only [Set.mem_ofPred_eq] at this
      exact absurd this (by simp [e]; omega)
  set T : Set L := ↑(⊥ : IntermediateField k L) ∪ Set.range (Sum.elim b y) with hTdef
  have hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k T) g :=
    fun g => isSeparable_adjoin_union_of_isSeparable_adjoin ⊥ _ g (hrel.2 g)
  have hTC : ∀ x ∈ T, x ∈ Set.range y ∨ x ∈ (⊥ : IntermediateField k L) ∨ ∃ i, x = b i := by
    intro x hx
    rcases hx with hx | ⟨z, rfl⟩
    · exact Or.inr (Or.inl hx)
    · rcases z with i | a
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
      · exact Or.inl ⟨a, rfl⟩
  have hgenΨ : ∀ v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      ∀ v', ∑ s, a s * coeff (Finsupp.single v' 1) (Ψ (h s)) = if v' = v then 1 else 0 := by
    intro v
    obtain ⟨r, h, a, hh⟩ := exists_linear_combination_coeff_eq_single hVC (v : Fin n)
    refine ⟨r, h, a, fun v' => ?_⟩
    simp only [hcoef1, hh, Subtype.val_inj]
  have het : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0 := by
    intro h0
    unfold Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin at h0
    obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hc0
    refine eq_zero_of_tangentDerivation_eq_zero Ψ η hΨc T hsep hgenΨ c fun x hx => ?_
    rcases hTC x hx with ⟨a, rfl⟩ | hbot | ⟨i, rfl⟩
    · have := congrFun hMc a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [tangentDerivation_apply, ← this]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    · exact tangentDerivation_eq_zero_of_eq_C Ψ c (eq_C_of_mem_bot Ψ η hbot)
    · exact tangentDerivation_eq_zero_of_eq_C Ψ c (hΨb i)
  let Ck : P →ₐ[k] MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P :=
    AlgHom.mk (C : P →+* MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P) (fun c => (MvPowerSeries.algebraMap_apply).symm)
  have hcst : ∀ x ∈ IntermediateField.adjoin k (Set.range b), Ψ x = C (η x) := by
    intro x hx
    exact algHom_eq_on_adjoin Ψ (Ck.comp η) (Set.range b) (by rintro _ ⟨i, rfl⟩; exact hΨb i) x hx
  refine ⟨Ψ, hfib, ?_⟩
  refine ⟨⟨hΨc, fun h I => ?_, hcst⟩, het, ?_⟩
  · rw [hΨ, coeff_killCompl]; exact hVC.contr h _
  · intro Q _ _ _ i hi σ' _ Ψ' hctr
    obtain ⟨ρ, hρ1, hρ⟩ := exists_subst_map_eq Ψ η hΨc y het T hsep Q i Ψ' (fun h => hctr.const h)
      (fun x hx => by
        rcases hTC x hx with hr | hbot | ⟨i', rfl⟩
        · exact Or.inl hr
        · exact Or.inr ⟨eq_C_of_mem_bot Ψ η hbot, hctr.cst x (bot_le (a := IntermediateField.adjoin k
            (Set.range b)) hbot)⟩
        · exact Or.inr ⟨hΨb i', hctr.cst _ (IntermediateField.subset_adjoin k _ ⟨i', rfl⟩)⟩)
    refine ⟨ρ, fun v => ⟨coeffsNormLeOne_of_approx Ψ η Q i hi ρ hρ1 Ψ' hρ
      (fun h I => (hctr.contr h I).trans (le_of_eq (hi _))) v (fun d c hc => ?_),
      isOrderAtLeast_one_iff.1 (hρ1 v)⟩, hρ⟩
    obtain ⟨r, h, a, ha, hord⟩ := exists_bounded_approx_X hVC (v : Fin n) d c hc
    refine ⟨r, h, a, ha, ?_⟩
    have := isOrderAtLeast_killCompl e hord
    have hx : (X (v : Fin n) : MvPowerSeries (Fin n) P) = X (e v) := rfl
    rwa [map_sub, map_sum, hx, killCompl_X] at this

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers
