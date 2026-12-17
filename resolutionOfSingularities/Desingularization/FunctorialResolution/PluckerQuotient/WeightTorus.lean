import Desingularization.FunctorialResolution.PluckerQuotient.PluckerPoint
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.PluckerCoordinates Desingularization.FunctorialResolution.OrbitSeparation

noncomputable section

variable {k : Type u} [Field k] {r n dl : ℕ}

def weightTorus (e' : Fin r → ℕ) {D : Type u} [CommRing D] (u : Dˣ) : GL (Fin r) D where
  val := diagonal fun i => (u : D) ^ e' i
  inv := diagonal fun i => ((u⁻¹ : Dˣ) : D) ^ e' i
  val_inv := by rw [diagonal_mul_diagonal]; simp [← mul_pow]
  inv_val := by rw [diagonal_mul_diagonal]; simp [← mul_pow]

lemma coe_weightTorus (e' : Fin r → ℕ) {D : Type u} [CommRing D] (u : Dˣ) :
    ((weightTorus e' u : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) = diagonal fun i => (u : D) ^ e' i := rfl

lemma coe_weightTorus_inv (e' : Fin r → ℕ) {D : Type u} [CommRing D] (u : Dˣ) :
    (((weightTorus e' u)⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) = diagonal fun i => ((u⁻¹ : Dˣ) : D) ^ e' i := rfl

lemma weightTorus_mul (e' : Fin r → ℕ) {D : Type u} [CommRing D] (u u' : Dˣ) : weightTorus e' (u * u') = weightTorus e' u * weightTorus e' u' := by
  ext : 1
  rw [Units.val_mul, coe_weightTorus, coe_weightTorus, coe_weightTorus, diagonal_mul_diagonal]
  simp [Units.val_mul, mul_pow]

lemma weightTorus_one (e' : Fin r → ℕ) {D : Type u} [CommRing D] : weightTorus e' (1 : Dˣ) = 1 := by
  ext : 1
  rw [coe_weightTorus]
  simp

variable (ρW : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k)) (e' : Fin r → ℕ) (j₀ : Fin dl ↪o Fin n)

def pluckerMultiplier {D : Type u} [CommRing D] [Algebra k D] (u : Dˣ) : D :=
  exteriorPowerMatrix dl (evaluateRepresentation ρW (weightTorus e' u)⁻¹ u⁻¹) j₀ j₀

def pluckerMatrix {D : Type u} [CommRing D] [Algebra k D] (g₀ : GL (Fin r) D) (u v : Dˣ) :
    Matrix (Fin (Fintype.card (Fin dl ↪o Fin n))) (Fin (Fintype.card (Fin dl ↪o Fin n))) D :=
  ((v : D) * pluckerMultiplier ρW e' j₀ u) • (exteriorPowerMatrix dl (evaluateRepresentation ρW g₀ u)).submatrix (sortedIndexEquiv dl n) (sortedIndexEquiv dl n)

def variableInclusion : GroupUnitVariables r → _root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r :=
  Sum.elim Sum.inl (Sum.elim (fun ij => Sum.inr (Sum.inl ij)) fun i => Sum.inr (Sum.inr (Fin.castLE (by decide) i)))

def variableSubstitution : GroupUnitVariables r → MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k :=
  Sum.elim (fun ij => if ij.1 = ij.2 then MvPolynomial.X (Sum.inr (Sum.inr 1)) ^ e' ij.1 else 0)
    (Sum.elim (fun ij => if ij.1 = ij.2 then MvPolynomial.X (Sum.inr (Sum.inr 0)) ^ e' ij.1 else 0)
      fun i => if i = 0 then MvPolynomial.X (Sum.inr (Sum.inr 1)) else MvPolynomial.X (Sum.inr (Sum.inr 0)))

def pluckerRepresentation : Matrix (Fin (Fintype.card (Fin dl ↪o Fin n))) (Fin (Fintype.card (Fin dl ↪o Fin n)))
    (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k) :=
  Matrix.of fun a b => MvPolynomial.X (Sum.inr (Sum.inr 2)) *
    ((ρW.map (MvPolynomial.bind₁ (variableSubstitution e'))).submatrix j₀ j₀).det *
    ((ρW.map (MvPolynomial.rename variableInclusion)).submatrix (sortedIndexEquiv dl n a) (sortedIndexEquiv dl n b)).det

abbrev groupVariableAssignment {D : Type u} [CommRing D] (g₀ : GL (Fin r) D) (u v : Dˣ) : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r → D :=
  Sum.elim (fun ij => (g₀ : Matrix (Fin r) (Fin r) D) ij.1 ij.2)
    (Sum.elim (fun ij => ((g₀⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) ij.1 ij.2)
      (fun i : Fin 4 => if i = 0 then (u : D) else if i = 1 then ((u⁻¹ : Dˣ) : D)
        else if i = 2 then (v : D) else ((v⁻¹ : Dˣ) : D)))

abbrev groupUnitAssignment {D : Type u} [CommRing D] (g₀ : GL (Fin r) D) (u : Dˣ) : GroupUnitVariables r → D :=
  Sum.elim (fun ij => (g₀ : Matrix (Fin r) (Fin r) D) ij.1 ij.2)
    (Sum.elim (fun ij => ((g₀⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) ij.1 ij.2)
      (fun i : Fin 2 => if i = 0 then (u : D) else ((u⁻¹ : Dˣ) : D)))

lemma groupVariableAssignment_comp_variableInclusion {D : Type u} [CommRing D] (g₀ : GL (Fin r) D) (u v : Dˣ) :
    groupVariableAssignment g₀ u v ∘ variableInclusion = groupUnitAssignment g₀ u := by
  funext x
  rcases x with ij | ij | i
  · rfl
  · rfl
  · fin_cases i <;> rfl

lemma aeval_variableSubstitution {D : Type u} [CommRing D] [Algebra k D] (g₀ : GL (Fin r) D) (u v : Dˣ) :
    (fun x => MvPolynomial.aeval (R := k) (groupVariableAssignment g₀ u v) (variableSubstitution e' x)) = groupUnitAssignment (weightTorus e' u)⁻¹ u⁻¹ := by
  funext x
  rcases x with ij | ij | i
  · simp only [groupUnitAssignment, Sum.elim_inl]
    rw [coe_weightTorus_inv]
    by_cases h : ij.1 = ij.2
    · obtain ⟨i, j⟩ := ij
      dsimp only at h
      subst h
      simp [variableSubstitution]
    · simp [variableSubstitution, h]
  · by_cases h : ij.1 = ij.2
    · simp [variableSubstitution, groupUnitAssignment, coe_weightTorus, h]
    · simp [variableSubstitution, groupUnitAssignment, coe_weightTorus, h]
  · fin_cases i <;> simp [variableSubstitution, groupUnitAssignment]

lemma representationEval_pluckerRepresentation {D : Type u} [CommRing D] [Algebra k D] (g₀ : GL (Fin r) D) (u v : Dˣ) :
    _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval (pluckerRepresentation ρW e' j₀) g₀ u v = pluckerMatrix ρW e' j₀ g₀ u v := by
  ext a b
  simp only [_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval,
    pluckerRepresentation, pluckerMatrix, pluckerMultiplier, exteriorPowerMatrix,
    Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, map_mul,
    MvPolynomial.aeval_X, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map, Matrix.map_map]
  have h₁ : (⇑(MvPolynomial.aeval (R := k) (groupVariableAssignment g₀ u v)) ∘
      ⇑(MvPolynomial.bind₁ (variableSubstitution e'))) =
      ⇑(MvPolynomial.aeval (R := k) (groupUnitAssignment (weightTorus e' u)⁻¹ u⁻¹)) := by
    funext p
    simp only [Function.comp_apply, MvPolynomial.aeval_bind₁]
    rw [aeval_variableSubstitution e' g₀ u v]
  have h₂ : (⇑(MvPolynomial.aeval (R := k) (groupVariableAssignment g₀ u v)) ∘
      ⇑(MvPolynomial.rename variableInclusion)) =
      ⇑(MvPolynomial.aeval (R := k) (groupUnitAssignment g₀ u)) := by
    funext p
    simp only [Function.comp_apply, MvPolynomial.aeval_rename]
    rw [groupVariableAssignment_comp_variableInclusion]
  rw [h₁, h₂]
  rfl

lemma diag_mul_apply_self {D : Type u} [CommRing D] {A B : Matrix (Fin dl ↪o Fin n) (Fin dl ↪o Fin n) D}
    (hA : A.IsDiag) : (A * B) j₀ j₀ = A j₀ j₀ * B j₀ j₀ := by
  rw [← hA.diagonal_diag, diagonal_mul, diag_apply, hA.diagonal_diag]

variable {ρW}

lemma isRepresentation_pluckerRepresentation (hW : IsDiagonalPreservingRepresentation ρW) : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation (pluckerRepresentation ρW e' j₀) := by
  intro D _ _
  obtain ⟨h₁, hmul, hdiag⟩ := hW D
  have hwt : ∀ u : Dˣ, (((weightTorus e' u)⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D).IsDiag := by
    intro u
    rw [coe_weightTorus_inv]
    exact isDiag_diagonal _
  have hmult : ∀ u u' : Dˣ, pluckerMultiplier ρW e' j₀ (u * u') =
      pluckerMultiplier ρW e' j₀ u * pluckerMultiplier ρW e' j₀ u' := by
    intro u u'
    simp only [pluckerMultiplier]
    rw [weightTorus_mul, _root_.mul_inv_rev, _root_.mul_inv_rev, hmul, exteriorPowerMatrix_mul,
      diag_mul_apply_self j₀ (exteriorPowerMatrix_isDiag (hdiag _ _ (hwt u'))), mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro g₀ g₁ u u' v v'
    simp only [representationEval_pluckerRepresentation, pluckerMatrix]
    rw [smul_mul_smul_comm, Matrix.submatrix_mul_equiv, hmul, exteriorPowerMatrix_mul, hmult]
    congr 1
    push_cast
    ring
  · intro v
    simp only [representationEval_pluckerRepresentation, pluckerMatrix, pluckerMultiplier]
    rw [inv_one, weightTorus_one, inv_one, h₁, exteriorPowerMatrix_one, Matrix.submatrix_one_equiv]
    simp
  · intro g₀ u v hg
    rw [representationEval_pluckerRepresentation]
    exact ((exteriorPowerMatrix_isDiag (hdiag g₀ u hg)).submatrix (sortedIndexEquiv dl n).injective).smul _

end

end Desingularization.FunctorialResolution.PluckerQuotient
