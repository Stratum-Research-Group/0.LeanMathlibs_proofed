import Desingularization.LogResolution.OrthonormalFrames.VirtualCoordinateConjugation
import Desingularization.LogResolution.ContractionFlows.JacobianChainRule
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_det_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Q)
    (h : ∀ a b, ‖M a b‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_mul]
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : Q)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  refine mul_le_one₀ hs (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _

variable {n j : ℕ}

lemma coeff_single_castLE_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (b : Fin j) :
    coeff (Finsupp.single (Fin.castLE hj b) 1) (DeckTransformations.baseToAll hj f) = coeff (Finsupp.single b 1) f := by
  have := coeff_embDomain_rename (R := Q) (baseEmbedding hj) f (Finsupp.single b 1)
  rw [Finsupp.embDomain_single] at this
  rw [baseToAll_eq_rename]; exact this

lemma coeff_single_vertical_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (b : Fin n) (hb : j ≤ (b : ℕ)) :
    coeff (Finsupp.single b 1) (DeckTransformations.baseToAll hj f) = 0 := by
  rw [baseToAll_eq_rename, coeff_rename_eq_zero]
  rintro ⟨I', hI'⟩
  have h1 : (Finsupp.mapDomain (baseEmbedding hj) I') b = 1 := by rw [hI']; simp
  rw [Finsupp.mapDomain_of_notMem_range] at h1
  · exact one_ne_zero h1.symm
  · rintro ⟨y, rfl⟩; exact absurd y.2 (not_lt.2 hb)

theorem exists_det_linearPart_eq_mul_of_base (hj : j ≤ n) (F : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (hFG : ∀ m, F (Fin.castLE hj m) = DeckTransformations.baseToAll hj (G m)) :
    ∃ d : Q, (linearPart F).det = (linearPart G).det * d ∧ ((∀ m, CoeffNormLeOne (F m)) → ‖d‖ ≤ 1) := by
  classical
  set p : Fin n → Prop := fun i => (i : ℕ) < j
  have hz : ∀ i, p i → ∀ i', ¬p i' → linearPart F i i' = 0 := by
    intro i hi i' hi'
    have : i = Fin.castLE hj ⟨i, hi⟩ := rfl
    simp only [linearPart, Matrix.of_apply]
    rw [this, hFG]
    exact coeff_single_vertical_baseToAll hj _ i' (not_lt.1 hi')
  refine ⟨(Matrix.toSquareBlockProp (linearPart F) fun i => ¬p i).det, ?_, ?_⟩
  · rw [Matrix.twoBlockTriangular_det' (linearPart F) p hz]
    congr 1
    let e : Fin j ≃ {a : Fin n // p a} :=
      { toFun := fun m => ⟨Fin.castLE hj m, m.2⟩
        invFun := fun a => ⟨a.1, a.2⟩
        left_inv := fun m => rfl
        right_inv := fun a => rfl }
    rw [← Matrix.det_reindex_self e.symm]
    congr 1
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.toSquareBlockProp_def,
      Matrix.of_apply, linearPart]
    show coeff (Finsupp.single (Fin.castLE hj b) 1) (F (Fin.castLE hj a)) = _
    rw [hFG, coeff_single_castLE_baseToAll]
  · intro hF
    exact norm_det_le_one _ fun a b => hF a.1 _

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n j : ℕ}

lemma constantCoeff_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : constantCoeff (DeckTransformations.baseToAll hj f) = constantCoeff f := by
  rw [baseToAll_eq_rename, constantCoeff_rename]

lemma subst_baseToAll (hj : j ≤ n) (A : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hA : ∀ m, constantCoeff (A m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    subst A (DeckTransformations.baseToAll hj f) = subst (fun m => A (Fin.castLE hj m)) f := by
  unfold DeckTransformations.baseToAll
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)
    (hasSubst_of_constantCoeff_zero hA)]
  congr 1; funext m
  rw [subst_X (hasSubst_of_constantCoeff_zero hA)]

lemma baseToAll_subst (hj : j ≤ n) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hσ : ∀ m, constantCoeff (σ m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    DeckTransformations.baseToAll hj (subst σ f) = subst (fun m => DeckTransformations.baseToAll hj (σ m)) f := by
  unfold DeckTransformations.baseToAll
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hσ)
    (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]

theorem exists_isAutFixingOrigin_base_subst (hj : j ≤ n) (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hτ : ∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0)
    (hτd : ‖(linearPart τ).det‖ = 1) (β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hβ : (linearPart β).det ≠ 0)
    (h : ∀ a, DeckTransformations.baseToAll hj (β' a) = subst τ (DeckTransformations.baseToAll hj (β a))) :
    ∃ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, IsAutFixingOrigin σ ∧ (∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m)) ∧
      ∀ a, β' a = subst σ (β a) := by
  set σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => killCompl (baseEmbedding hj) (τ (Fin.castLE hj m)) with hσdef
  have hσ0 : ∀ m, constantCoeff (σ m) = 0 := fun m => by
    rw [hσdef, constantCoeff_killCompl, (hτ _).2]
  have hσI : ∀ m, CoeffNormLeOne (σ m) := fun m I => by
    rw [hσdef, coeff_killCompl]; exact (hτ _).1 _
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => (hτ m).2
  have h1 : ∀ a, β' a = subst σ (β a) := by
    intro a
    have := congrArg (killCompl (baseEmbedding hj)) (h a)
    rw [baseToAll_eq_rename, killCompl_rename_app] at this
    rw [this, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτ0, baseToAll_eq_rename, Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.killCompl_comp_rename hj τ (β a)]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ0 _
  have h2 : (fun m => τ (Fin.castLE hj m)) = fun m => DeckTransformations.baseToAll hj (σ m) := by
    refine Desingularization.FiniteGeneration.SubstitutionOrder.eq_of_subst_eq_of_det_ne_zero hβ (fun m => hτ0 _) (fun m => by rw [constantCoeff_baseToAll, hσ0]) fun a => ?_
    rw [← subst_baseToAll hj τ hτ0, ← h a, h1 a, baseToAll_subst hj σ hσ0]
  refine ⟨σ, ⟨⟨fun m => ⟨hσI m, by rw [hσ0, norm_zero]; exact zero_lt_one⟩, ?_⟩, hσ0⟩,
    fun m => congrFun h2 m, h1⟩
  obtain ⟨d, hd, hdn⟩ := exists_det_linearPart_eq_mul_of_base hj τ σ (fun m => congrFun h2 m)
  have hd1 := hdn fun m => (hτ m).1
  have hs1 := norm_det_linearPart_le_one (τ := σ) hσI
  rw [constantCoeff_jacobian]
  rw [hd, norm_mul] at hτd
  refine le_antisymm hs1 ?_
  by_contra hlt
  push Not at hlt
  have : ‖(linearPart σ).det‖ * ‖d‖ ≤ ‖(linearPart σ).det‖ := mul_le_of_le_one_right (norm_nonneg _) hd1
  linarith

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
