import Desingularization.PowerSeriesOrder.SubstCoeffBounds
import Desingularization.SemistableReduction.OrthonormalFrames.FieldTower
import Desingularization.SemistableReduction.PthRootSeries.SeparatingTranscendenceBasisAdjoin
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FiberConjugation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

section
variable {k : Type u} [Field k]

theorem isSeparatingTranscendenceBasis_comp_equiv {L : Type u} [Field L] [Algebra k L] {ι : Type} {n : ℕ} (x : ι → L)
    (e : Fin n ≃ ι) (h : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k L) x) : IsSeparatingTranscendenceBasis k (x ∘ e) := by
  constructor
  · have h1 : AlgebraicIndependent k x :=
      h.1.restrictScalars (algebraMap k (⊥ : IntermediateField k L)).injective
    exact h1.comp e e.injective
  · intro g
    have hr : Set.range (x ∘ e) = Set.range x := (e.surjective.range_comp x)
    set F₀ := IntermediateField.adjoin k (Set.range (x ∘ e))
    have hBC : (⊥ : IntermediateField k L) ≤ F₀ := bot_le
    have hadj : IntermediateField.adjoin (⊥ : IntermediateField k L) (Set.range x) ≤
        IntermediateField.extendScalars hBC := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_extendScalars]
      exact IntermediateField.subset_adjoin k _ (by rw [hr]; exact ⟨l, rfl⟩)
    let θ : IntermediateField.adjoin (⊥ : IntermediateField k L) (Set.range x) →+* F₀ :=
      { toFun := fun z => ⟨z, (IntermediateField.mem_extendScalars hBC).1 (hadj z.2)⟩
        map_one' := rfl
        map_mul' := fun a b => rfl
        map_zero' := rfl
        map_add' := fun a b => rfl }
    exact Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemRenaming.isSeparable_map_of_isSeparable θ (RingHom.id L) (fun z => rfl) (h.2 g)

def baseVerticalEquiv (n j : ℕ) : Fin n ≃ Desingularization.NonarchimedeanAnalysis.FinBelow n j ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n j where
  toFun m := if h : (m : ℕ) < j then Sum.inl ⟨m, h⟩ else Sum.inr ⟨m, not_lt.1 h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv m := by by_cases h : (m : ℕ) < j <;> simp [h]
  right_inv x := by
    rcases x with ⟨m, h⟩ | ⟨m, h⟩
    · simp [h]
    · simp [not_lt.2 h]

lemma baseVerticalEquiv_of_lt {n j : ℕ} (m : Fin n) (h : (m : ℕ) < j) : baseVerticalEquiv n j m = Sum.inl ⟨m, h⟩ := by
  simp [baseVerticalEquiv, h]

end

section
variable {k : Type u} [Field k] {p : ℕ}
variable {L Q : Type u} [Field L] [Algebra k L] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n : ℕ}

lemma isContractiveFiberMap_comp_of_isVirtualCoordinates (η' : L →ₐ[k] Q) (Φ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hΦ' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η' Φ')
    (i : Q →ₐ[k] Q) (η : L →ₐ[k] Q) (hi : ∀ h, i (η h) = η' h) : IsContractivePolydiscMap ⊥ (i.comp η) Φ' where
  const h := by rw [hΦ'.const, AlgHom.comp_apply, hi]
  contr h I := by rw [AlgHom.comp_apply, hi]; exact hΦ'.contr h I
  cst b hb := by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
    rw [AlgHom.commutes, AlgHom.comp_apply, AlgHom.commutes, AlgHom.commutes,
      MvPowerSeries.algebraMap_apply]

theorem exists_subst_map_of_tangentSystems (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) (η η' : L →ₐ[k] Q) (Φ Φ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)
    (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (hΦ' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η' Φ') (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) (hgη : ∀ h, g (η h) = η' h)
    (t : Fin n → L) (ht : IsSeparatingTranscendenceBasis k t) :
    ∃ τ τ₂ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, (∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
      (∀ m, CoeffsNormLeOne (τ₂ m) ∧ constantCoeff (τ₂ m) = 0) ∧
      (∀ h, Φ' h = subst τ (map (g : Q →+* Q) (Φ h))) ∧
      (∀ h, Φ h = subst τ₂ (map (g.symm : Q →+* Q) (Φ' h))) ∧
      jacobianAtOrigin (fun a => Φ (t a)) ≠ 0 ∧ jacobianAtOrigin (fun a => Φ' (t a)) ≠ 0 := by
  have hF := (hVC L Q n η Φ hΦ).1 t ht
  have hF' := (hVC L Q n η' Φ' hΦ').1 t ht
  have hgs : IsIsometric (g.symm : Q → Q) := fun x => by
    have := hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  obtain ⟨τ, hτ, heq⟩ := hF.univ Q g.toAlgHom hg (Fin n) Φ'
    (isContractiveFiberMap_comp_of_isVirtualCoordinates η' Φ' hΦ' g.toAlgHom η hgη)
  obtain ⟨τ₂, hτ₂, heq₂⟩ := hF'.univ Q g.symm.toAlgHom hgs (Fin n) Φ
    (isContractiveFiberMap_comp_of_isVirtualCoordinates η Φ hΦ g.symm.toAlgHom η' (fun h => by
      simp [← hgη]))
  exact ⟨τ, τ₂, hτ, hτ₂, heq, heq₂, hF.et, hF'.et⟩

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n : ℕ}

noncomputable def linearPartMatrix (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : Matrix (Fin n) (Fin n) Q :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)

lemma constantCoeff_jac_eq_det_linearPartMatrix (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ) = (linearPartMatrix τ).det := by
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, linearPartMatrix]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, Finsupp.coe_zero,
    Pi.zero_apply, zero_add, Nat.cast_one, one_mul]

lemma linearPartMatrix_subst (τ A : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hA : ∀ i, constantCoeff (A i) = 0) :
    linearPartMatrix (fun a => subst A (τ a)) = linearPartMatrix τ * linearPartMatrix A := by
  ext a b
  simp only [linearPartMatrix, Matrix.of_apply, Matrix.mul_apply]
  exact Desingularization.FiniteGeneration.SubstitutionOrder.coeff_subst_of_degree_eq_one A hA (τ a) _ (Finsupp.degree_single b 1)

lemma linearPartMatrix_X : linearPartMatrix (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)) = 1 := by
  ext a b
  simp only [linearPartMatrix, Matrix.of_apply, coeff_X, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm

lemma norm_det_linearPartMatrix_le_one {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) : ‖(linearPartMatrix τ).det‖ ≤ 1 := by
  rw [← constantCoeff_jac_eq_det_linearPartMatrix]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian h)

lemma isAutFixingOrigin_of_subst_eq_X {A B : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hA : ∀ m, CoeffsNormLeOne (A m) ∧ constantCoeff (A m) = 0)
    (hB : ∀ m, CoeffsNormLeOne (B m) ∧ constantCoeff (B m) = 0)
    (hc : (fun m => subst A (B m)) = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)) : IsAutFixingOrigin A := by
  have hdet : (linearPartMatrix B).det * (linearPartMatrix A).det = 1 := by
    rw [← Matrix.det_mul, ← linearPartMatrix_subst B A (fun i => (hA i).2), hc, linearPartMatrix_X, Matrix.det_one]
  have h1 := norm_det_linearPartMatrix_le_one (τ := B) fun m => (hB m).1
  have h2 := norm_det_linearPartMatrix_le_one (τ := A) fun m => (hA m).1
  have hn : ‖(linearPartMatrix B).det‖ * ‖(linearPartMatrix A).det‖ = 1 := by rw [← norm_mul, hdet, norm_one]
  refine ⟨⟨fun m => ⟨(hA m).1, by rw [(hA m).2, norm_zero]; exact zero_lt_one⟩, ?_⟩, fun m => (hA m).2⟩
  rw [constantCoeff_jac_eq_det_linearPartMatrix]
  refine le_antisymm h2 ?_
  by_contra hlt
  push_neg at hlt
  have : ‖(linearPartMatrix B).det‖ * ‖(linearPartMatrix A).det‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hlt
  linarith

end

section
variable {k : Type u} [Field k] {p : ℕ}
variable {L Q : Type u} [Field L] [Algebra k L] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n : ℕ}

lemma map_map_symm (g : Q ≃ₐ[k] Q) {σ : Type} (f : MvPowerSeries σ Q) :
    map (g : Q →+* Q) (map (g.symm : Q →+* Q) f) = f := by
  ext I; simp [coeff_map]

lemma map_symm_map (g : Q ≃ₐ[k] Q) {σ : Type} (f : MvPowerSeries σ Q) :
    map (g.symm : Q →+* Q) (map (g : Q →+* Q) f) = f := by
  ext I; simp [coeff_map]

lemma coeffsNormLeOne_map (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {σ : Type} {f : MvPowerSeries σ Q} (hf : CoeffsNormLeOne f) :
    CoeffsNormLeOne (map (g : Q →+* Q) f) := fun I => by
  rw [coeff_map]; exact (hg _).le.trans (hf I)

lemma constantCoeff_map_eq_zero (g : Q ≃ₐ[k] Q) {σ : Type} {f : MvPowerSeries σ Q} (hf : constantCoeff f = 0) :
    constantCoeff (map (g : Q →+* Q) f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf, map_zero]

lemma isIsometric_symm (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) : IsIsometric (g.symm : Q → Q) := fun x => by
  have := hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm

lemma subst_map_subst_eq_X {ι : Type} [Fintype ι] [DecidableEq ι] (g : Q ≃ₐ[k] Q) (F : ι → MvPowerSeries ι Q)
    (hF : jacobianAtOrigin F ≠ 0)
    (τ τ₂ : ι → MvPowerSeries ι Q) (hτ : ∀ m, constantCoeff (τ m) = 0) (hτ₂ : ∀ m, constantCoeff (τ₂ m) = 0)
    (G : ι → MvPowerSeries ι Q) (h1 : ∀ a, F a = subst τ (map (g : Q →+* Q) (G a)))
    (h2 : ∀ a, G a = subst τ₂ (map (g.symm : Q →+* Q) (F a))) :
    (fun m => subst τ (map (g : Q →+* Q) (τ₂ m))) = fun m => (X m : MvPowerSeries ι Q) := by
  have hs₂ : HasSubst (fun m => map (g : Q →+* Q) (τ₂ m)) :=
    hasSubst_of_constantCoeff_zero fun m => constantCoeff_map_eq_zero g (hτ₂ m)
  have hs : HasSubst τ := hasSubst_of_constantCoeff_zero hτ
  refine Desingularization.FiniteGeneration.SubstitutionOrder.eq_of_subst_eq_of_det_ne_zero hF (fun m => constantCoeff_subst_eq_zero hs hτ (constantCoeff_map_eq_zero g (hτ₂ m)))
    (fun m => constantCoeff_X m) fun a => ?_
  rw [subst_self, id]
  conv_rhs => rw [h1 a, h2 a, map_subst (hasSubst_of_constantCoeff_zero hτ₂), map_map_symm]
  rw [subst_comp_subst_apply hs₂ hs]

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberConjugation
