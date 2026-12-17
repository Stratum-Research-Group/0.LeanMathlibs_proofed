import Desingularization.PowerSeriesOrder.SubstCoeffBounds
import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
import Desingularization.LogResolution.ContractionFlows.UniversalPolydisc
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.OrthonormalFrames.SeparatingBasisOfPBasis
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

section
variable {k : Type u} [Field k]

theorem isSeparatingBasis_comp_of_isRelativePBasis [PerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] {L : Type u} [Field L] [Algebra k L]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (x : ι → L)
    (e : Fin n ≃ ι) (h : IsRelativePBasis (⊥ : IntermediateField k L) x) : IsSeparatingBasis k (x ∘ e) :=
  isSeparatingBasis_of_isRelativePBasis_perfectField p x e h

def finEquivBaseSumVertical (n j : ℕ) : Fin n ≃ Desingularization.NonarchimedeanAnalysis.FinBelow n j ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n j where
  toFun m := if h : (m : ℕ) < j then Sum.inl ⟨m, h⟩ else Sum.inr ⟨m, not_lt.1 h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv m := by by_cases h : (m : ℕ) < j <;> simp [h]
  right_inv x := by
    rcases x with ⟨m, h⟩ | ⟨m, h⟩
    · simp [h]
    · simp [not_lt.2 h]

lemma finEquivBaseSumVertical_of_lt {n j : ℕ} (m : Fin n) (h : (m : ℕ) < j) : finEquivBaseSumVertical n j m = Sum.inl ⟨m, h⟩ := by
  simp [finEquivBaseSumVertical, h]

end

section
variable {k : Type u} [Field k] {p : ℕ}
variable {L Q : Type u} [Field L] [Algebra k L] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n : ℕ}

lemma isContractingPolydisc_of_isVirtualCoordinates (η' : L →ₐ[k] Q) (Φ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hΦ' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η' Φ')
    (i : Q →ₐ[k] Q) (η : L →ₐ[k] Q) (hi : ∀ h, i (η h) = η' h) : IsContractingPolydisc ⊥ (i.comp η) Φ' where
  const h := by rw [hΦ'.const, AlgHom.comp_apply, hi]
  contr h I := by rw [AlgHom.comp_apply, hi]; exact hΦ'.contr h I
  cst b hb := by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
    rw [AlgHom.commutes, AlgHom.comp_apply, AlgHom.commutes, AlgHom.commutes,
      MvPowerSeries.algebraMap_apply]

theorem exists_subst_map_eq_both_ways (hVC : VirtualCoordinatesIsFiberSystem k p) (η η' : L →ₐ[k] Q) (Φ Φ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)
    (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (hΦ' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η' Φ') (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) (hgη : ∀ h, g (η h) = η' h)
    (t : Fin n → L) (ht : IsSeparatingBasis k t) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η))
    (hsm' : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η')) :
    ∃ τ τ₂ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, (∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
      (∀ m, CoeffNormLeOne (τ₂ m) ∧ constantCoeff (τ₂ m) = 0) ∧
      (∀ h, Φ' h = subst τ (map (g : Q →+* Q) (Φ h))) ∧
      (∀ h, Φ h = subst τ₂ (map (g.symm : Q →+* Q) (Φ' h))) ∧
      jacobianAtOrigin (fun a => Φ (t a)) ≠ 0 ∧ jacobianAtOrigin (fun a => Φ' (t a)) ≠ 0 := by
  have hF := (hVC L Q n η Φ hΦ hsm).1 t ht
  have hF' := (hVC L Q n η' Φ' hΦ' hsm').1 t ht
  have hgs : IsIsometric (g.symm : Q → Q) := fun x => by
    have := hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  obtain ⟨τ, hτ, heq⟩ := hF.univ Q g.toAlgHom hg (Fin n) Φ'
    (isContractingPolydisc_of_isVirtualCoordinates η' Φ' hΦ' g.toAlgHom η hgη)
  obtain ⟨τ₂, hτ₂, heq₂⟩ := hF'.univ Q g.symm.toAlgHom hgs (Fin n) Φ
    (isContractingPolydisc_of_isVirtualCoordinates η Φ hΦ g.symm.toAlgHom η' (fun h => by
      simp [← hgη]))
  exact ⟨τ, τ₂, hτ, hτ₂, heq, heq₂, hF.et, hF'.et⟩

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n : ℕ}

noncomputable def linearPart (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : Matrix (Fin n) (Fin n) Q :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)

lemma constantCoeff_jacobian (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ) = (linearPart τ).det := by
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, linearPart]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, Finsupp.coe_zero,
    Pi.zero_apply, zero_add, Nat.cast_one, one_mul]

lemma linearPart_subst (τ A : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hA : ∀ i, constantCoeff (A i) = 0) :
    linearPart (fun a => subst A (τ a)) = linearPart τ * linearPart A := by
  ext a b
  simp only [linearPart, Matrix.of_apply, Matrix.mul_apply]
  exact Desingularization.FiniteGeneration.SubstitutionOrder.coeff_subst_of_degree_eq_one A hA (τ a) _ (Finsupp.degree_single b 1)

lemma linearPart_X : linearPart (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)) = 1 := by
  ext a b
  simp only [linearPart, Matrix.of_apply, coeff_X, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm

lemma norm_det_linearPart_le_one {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) : ‖(linearPart τ).det‖ ≤ 1 := by
  rw [← constantCoeff_jacobian]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian h)

lemma isAutFixingOrigin_of_subst_eq_X {A B : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hA : ∀ m, CoeffNormLeOne (A m) ∧ constantCoeff (A m) = 0)
    (hB : ∀ m, CoeffNormLeOne (B m) ∧ constantCoeff (B m) = 0)
    (hc : (fun m => subst A (B m)) = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)) : IsAutFixingOrigin A := by
  have hdet : (linearPart B).det * (linearPart A).det = 1 := by
    rw [← Matrix.det_mul, ← linearPart_subst B A (fun i => (hA i).2), hc, linearPart_X, Matrix.det_one]
  have h1 := norm_det_linearPart_le_one (τ := B) fun m => (hB m).1
  have h2 := norm_det_linearPart_le_one (τ := A) fun m => (hA m).1
  have hn : ‖(linearPart B).det‖ * ‖(linearPart A).det‖ = 1 := by rw [← norm_mul, hdet, norm_one]
  refine ⟨⟨fun m => ⟨(hA m).1, by rw [(hA m).2, norm_zero]; exact zero_lt_one⟩, ?_⟩, fun m => (hA m).2⟩
  rw [constantCoeff_jacobian]
  refine le_antisymm h2 ?_
  by_contra hlt
  push_neg at hlt
  have : ‖(linearPart B).det‖ * ‖(linearPart A).det‖ < 1 :=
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

lemma coeffNormLeOne_map (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {σ : Type} {f : MvPowerSeries σ Q} (hf : CoeffNormLeOne f) :
    CoeffNormLeOne (map (g : Q →+* Q) f) := fun I => by
  rw [coeff_map]; exact (hg _).le.trans (hf I)

lemma constantCoeff_map_eq_zero (g : Q ≃ₐ[k] Q) {σ : Type} {f : MvPowerSeries σ Q} (hf : constantCoeff f = 0) :
    constantCoeff (map (g : Q →+* Q) f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf, map_zero]

lemma isIsometric_symm (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) : IsIsometric (g.symm : Q → Q) := fun x => by
  have := hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm

lemma subst_map_comp_eq_X {ι : Type} [Fintype ι] [DecidableEq ι] (g : Q ≃ₐ[k] Q) (F : ι → MvPowerSeries ι Q)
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
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
