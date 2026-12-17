import Desingularization.FunctorialResolution.JetTubes.CharacterGradings.GroupLikeElements
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient AddMonoidAlgebra

universe u

namespace Desingularization.FunctorialResolution.JetTubes.CharacterGradings

noncomputable section

variable {k : Type u} [Field k] {r L1 : ℕ}
variable (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k))

theorem comul_diagonalEntry_generator (hρ1 : IsRepresentation ρ1) (i : Fin L1) : mapDomainAlg ((AddMonoidHom.id (CharacterLattice r)).prod (AddMonoidHom.id (CharacterLattice r))) (diagonalEntry ρ1 i (latticeGenerator (k := k))) =
    mapDomainAlg (AddMonoidHom.inl (CharacterLattice r) (CharacterLattice r)) (diagonalEntry ρ1 i latticeGenerator) * mapDomainAlg (AddMonoidHom.inr (CharacterLattice r) (CharacterLattice r)) (diagonalEntry ρ1 i latticeGenerator) := by
  rw [diagonalEntry_map, diagonalEntry_map, diagonalEntry_map, ← diagonalEntry_mul ρ1 i hρ1]
  congr 1
  funext a
  simp only [latticeGenerator, Pi.mul_apply, mapDomainAlg_singleUnit, ← singleUnit_add]
  congr 1
  simp

theorem counit_diagonalEntry_generator (hρ1 : IsRepresentation ρ1) (i : Fin L1) : _root_.Desingularization.FunctorialResolution.JetTubes.CharacterGradings.counit (CharacterLattice r) (diagonalEntry ρ1 i (latticeGenerator (k := k))) = 1 := by
  rw [diagonalEntry_map]
  have h : (fun a => Units.map (_root_.Desingularization.FunctorialResolution.JetTubes.CharacterGradings.counit (k := k) (CharacterLattice r) : AddMonoidAlgebra k (CharacterLattice r) →* k) (latticeGenerator a)) = 1 := by
    funext a
    apply Units.ext
    show _root_.Desingularization.FunctorialResolution.JetTubes.CharacterGradings.counit (k := k) (CharacterLattice r) (single (Pi.single a 1) 1) = 1
    exact counit_single _ _
  rw [h, diagonalEntry_one ρ1 i hρ1]

def characterHom : Multiplicative (CharacterLattice r) →* TorusFunctionField k L1 r where
  toFun m := laurentMonomial (r + 2) (ExtendedFunctionField k L1 r) (Multiplicative.toAdd m)
  map_one' := by rw [toAdd_one]; exact laurentMonomial_zero
  map_mul' a b := by rw [toAdd_mul]; exact laurentMonomial_add _ _

def characterAlg : AddMonoidAlgebra k (CharacterLattice r) →ₐ[k] TorusFunctionField k L1 r := lift k (TorusFunctionField k L1 r) (CharacterLattice r) characterHom

theorem characterAlg_single (m : CharacterLattice r) (c : k) :
    characterAlg (k := k) (L1 := L1) (r := r) (single m c) = c • laurentMonomial (r + 2) (ExtendedFunctionField k L1 r) m := by
  show lift k (TorusFunctionField k L1 r) (CharacterLattice r) characterHom (single m c) = _
  rw [lift_single]
  rfl

def torusUnits : Fin (r + 2) → (TorusFunctionField k L1 r)ˣ := fun a => Units.mk0 (torusCoordinate k L1 r a) (torusCoordinate_ne_zero a)

theorem characterAlg_generator (a : Fin (r + 2)) :
    Units.map (characterAlg (k := k) (L1 := L1) (r := r) : AddMonoidAlgebra k (CharacterLattice r) →* TorusFunctionField k L1 r) (latticeGenerator a) = torusUnits a := by
  apply Units.ext
  show characterAlg (k := k) (L1 := L1) (r := r) (single (Pi.single a 1) 1) = torusCoordinate k L1 r a
  rw [characterAlg_single, one_smul]
  unfold laurentMonomial
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem diagonalUnits_torusUnits : diagonalUnits (torusUnits (k := k) (L1 := L1) (r := r)) = genericTorusMatrix := by
  apply Units.ext
  rw [diagonalUnits_val, genericTorusMatrix_coe]
  rfl

theorem exists_weight_diagonal_entry (hρ1 : IsRepresentation ρ1) (i : Fin L1) : ∃ w : Fin (r + 2) → ℤ,
    representationEval ρ1 (genericTorusMatrix (k := k) (r := r) (L1 := L1)) genericTorusUnit genericTorusSecondUnit i i = ∏ a, torusCoordinate k L1 r a ^ w a := by
  classical
  obtain ⟨m, hm⟩ := eq_single_of_isGroupLike (diagonalEntry ρ1 i (latticeGenerator (k := k)))
    (comul_diagonalEntry_generator ρ1 hρ1 i) (counit_diagonalEntry_generator ρ1 hρ1 i)
  refine ⟨m, ?_⟩
  have h1 := congrArg (characterAlg (k := k) (L1 := L1) (r := r)) hm
  rw [diagonalEntry_map, characterAlg_single, one_smul] at h1
  have h2 : (fun a => Units.map (characterAlg (k := k) (L1 := L1) (r := r) : AddMonoidAlgebra k (CharacterLattice r) →* TorusFunctionField k L1 r) (latticeGenerator a)) = torusUnits :=
    funext characterAlg_generator
  rw [h2] at h1
  unfold diagonalEntry at h1
  rw [diagonalUnits_torusUnits] at h1
  exact h1

end

end Desingularization.FunctorialResolution.JetTubes.CharacterGradings

namespace Desingularization.FunctorialResolution.JetTubes

variable {k : Type u} [Field k] {r L1 : ℕ}

theorem exists_torus_grading_of_diagonal_representation (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (hρ1 : IsRepresentation ρ1) (M : ℕ) :
    ∃ G : Desingularization.LogRegularModels.TorusGrading k (ExtendedFunctionField k L1 r) (r + 2), ∀ l f, f ∈ G.pc l ↔ IsWeightVector (extendedCoaction ρ1 hρ1 M) l f := by
  exact exists_torus_grading_chartField ρ1 hρ1 M (fun i => CharacterGradings.exists_weight_diagonal_entry ρ1 hρ1 i)

end Desingularization.FunctorialResolution.JetTubes
