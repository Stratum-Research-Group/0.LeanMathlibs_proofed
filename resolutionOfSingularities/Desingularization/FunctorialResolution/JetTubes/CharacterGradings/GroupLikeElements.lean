import Desingularization.FunctorialResolution.JetTubes.TorusGradingOfChartFields
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient AddMonoidAlgebra

universe u

namespace Desingularization.FunctorialResolution.JetTubes.CharacterGradings

noncomputable section

variable {k : Type u} [Field k] {r L1 : ℕ}

def diagonalUnits {D : Type u} [CommRing D] (s : Fin (r + 2) → Dˣ) : GL (Fin r) D where
  val := Matrix.diagonal fun a => (s (Fin.castAdd 2 a) : D)
  inv := Matrix.diagonal fun a => (((s (Fin.castAdd 2 a))⁻¹ : Dˣ) : D)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp

theorem diagonalUnits_val {D : Type u} [CommRing D] (s : Fin (r + 2) → Dˣ) :
    ((diagonalUnits s : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) = Matrix.diagonal fun a => (s (Fin.castAdd 2 a) : D) := rfl

theorem diagonalUnits_mul {D : Type u} [CommRing D] (s s' : Fin (r + 2) → Dˣ) : diagonalUnits (s * s') = diagonalUnits s * diagonalUnits s' := by
  apply Units.ext
  rw [Units.val_mul, diagonalUnits_val, diagonalUnits_val, diagonalUnits_val,
    Matrix.diagonal_mul_diagonal]
  simp only [Pi.mul_apply, Units.val_mul]

theorem diagonalUnits_one {D : Type u} [CommRing D] : diagonalUnits (1 : Fin (r + 2) → Dˣ) = 1 := by
  apply Units.ext
  rw [diagonalUnits_val, Units.val_one]
  simp only [Pi.one_apply, Units.val_one]
  exact Matrix.diagonal_one

theorem diagonalUnits_map {D D' : Type u} [CommRing D] [Algebra k D] [CommRing D'] [Algebra k D'] (χ : D →ₐ[k] D')
    (s : Fin (r + 2) → Dˣ) :
    Matrix.GeneralLinearGroup.map (χ : D →+* D') (diagonalUnits s) = diagonalUnits (fun a => Units.map (χ : D →* D') (s a)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [Matrix.GeneralLinearGroup.map_apply, diagonalUnits_val, diagonalUnits_val,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

variable (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (i : Fin L1)

def diagonalEntry {D : Type u} [CommRing D] [Algebra k D] (s : Fin (r + 2) → Dˣ) : D :=
  representationEval ρ1 (diagonalUnits s) (s (Fin.natAdd r 0)) (s (Fin.natAdd r 1)) i i

theorem diagonalEntry_map {D D' : Type u} [CommRing D] [Algebra k D] [CommRing D'] [Algebra k D'] (χ : D →ₐ[k] D')
    (s : Fin (r + 2) → Dˣ) : χ (diagonalEntry ρ1 i s) = diagonalEntry ρ1 i (fun a => Units.map (χ : D →* D') (s a)) := by
  unfold diagonalEntry
  rw [← diagonalUnits_map]
  unfold representationEval
  simp only [Matrix.map_apply]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
  congr 1
  funext x
  rcases x with ⟨a, b⟩ | ⟨a, b⟩ | c
  · simp only [Sum.elim_inl, Matrix.GeneralLinearGroup.map_apply]
    rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← map_inv (Matrix.GeneralLinearGroup.map (χ : D →+* D')) (diagonalUnits s),
      Matrix.GeneralLinearGroup.map_apply]
    rfl
  · simp only [Sum.elim_inr]
    split_ifs <;> simp

theorem diagonalEntry_mul (hρ1 : IsRepresentation ρ1) {D : Type u} [CommRing D] [Algebra k D] (s s' : Fin (r + 2) → Dˣ) :
    diagonalEntry ρ1 i (s * s') = diagonalEntry ρ1 i s * diagonalEntry ρ1 i s' := by
  unfold diagonalEntry
  obtain ⟨hmul, -, hdiag⟩ := hρ1 D
  have hA := hdiag (diagonalUnits s) (s (Fin.natAdd r 0)) (s (Fin.natAdd r 1))
    (by rw [diagonalUnits_val]; exact Matrix.isDiag_diagonal _)
  rw [diagonalUnits_mul, Pi.mul_apply, Pi.mul_apply, hmul, Matrix.mul_apply,
    Finset.sum_eq_single i (fun j _ hj => by rw [hA (Ne.symm hj), zero_mul])
      (fun h => absurd (Finset.mem_univ i) h)]

theorem diagonalEntry_one (hρ1 : IsRepresentation ρ1) {D : Type u} [CommRing D] [Algebra k D] :
    diagonalEntry ρ1 i (1 : Fin (r + 2) → Dˣ) = 1 := by
  unfold diagonalEntry
  rw [diagonalUnits_one, Pi.one_apply, Pi.one_apply, (hρ1 D).2.1, Units.val_one, one_smul,
    Matrix.one_apply_eq]

def singleUnit {G : Type} [AddCommGroup G] (m : G) : (AddMonoidAlgebra k G)ˣ where
  val := single m 1
  inv := single (-m) 1
  val_inv := by rw [single_mul_single, add_neg_cancel, mul_one]; exact AddMonoidAlgebra.one_def.symm
  inv_val := by rw [single_mul_single, neg_add_cancel, mul_one]; exact AddMonoidAlgebra.one_def.symm

theorem singleUnit_add {G : Type} [AddCommGroup G] (m m' : G) : singleUnit (k := k) (m + m') = singleUnit m * singleUnit m' := by
  apply Units.ext
  rw [Units.val_mul]
  show single (m + m') (1 : k) = single m 1 * single m' 1
  rw [single_mul_single, mul_one]

abbrev mapDomainAlg {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (f : G →+ G') :
    AddMonoidAlgebra k G →ₐ[k] AddMonoidAlgebra k G' :=
  mapDomainAlgHom k k f

theorem mapDomainAlg_single {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (f : G →+ G') (m : G) (c : k) :
    mapDomainAlg f (single m c) = single (f m) c := by
  simp [mapDomainAlg]

theorem mapDomainAlg_singleUnit {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (f : G →+ G') (m : G) :
    Units.map (mapDomainAlg (k := k) f : AddMonoidAlgebra k G →* AddMonoidAlgebra k G') (singleUnit m) = singleUnit (f m) := by
  apply Units.ext
  rw [Units.coe_map]
  exact mapDomainAlg_single f m 1

abbrev CharacterLattice (r : ℕ) : Type := Fin (r + 2) → ℤ

abbrev latticeGenerator : Fin (r + 2) → (AddMonoidAlgebra k (CharacterLattice r))ˣ := fun a => singleUnit (Pi.single a 1)

def counit (G : Type) [AddCommGroup G] : AddMonoidAlgebra k G →ₐ[k] k := lift k k G 1

theorem counit_single {G : Type} [AddCommGroup G] (m : G) (c : k) : _root_.Desingularization.FunctorialResolution.JetTubes.CharacterGradings.counit G (single m c) = c := by
  simp [counit, lift_single]

theorem counit_eq_sum_coeff {G : Type} [AddCommGroup G] (F : AddMonoidAlgebra k G) : _root_.Desingularization.FunctorialResolution.JetTubes.CharacterGradings.counit G F = F.coeff.sum fun _ c => c := by
  show lift k k G 1 F = _
  rw [lift_apply]
  simp

theorem coeff_mapDomain_diagonal {G : Type} [AddCommGroup G] [DecidableEq G] (F : AddMonoidAlgebra k G) (x y : G) :
    (mapDomainAlg ((AddMonoidHom.id G).prod (AddMonoidHom.id G)) F).coeff (x, y) = if x = y then F.coeff x else 0 := by
  show Finsupp.mapDomain (⇑((AddMonoidHom.id G).prod (AddMonoidHom.id G))) F.coeff (x, y) = _
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply_of_injective (f := (AddMonoidHom.id G).prod (AddMonoidHom.id G))
      (fun a b hab => congrArg Prod.fst hab) F.coeff x
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨a, ha⟩
    simp only [AddMonoidHom.prod_apply, AddMonoidHom.id_apply, Prod.mk.injEq] at ha
    exact h (ha.1.symm.trans ha.2)

theorem coeff_mapDomain_inl_mul_inr {G : Type} [AddCommGroup G] (F F' : AddMonoidAlgebra k G) (x y : G) :
    (mapDomainAlg (AddMonoidHom.inl G G) F * mapDomainAlg (AddMonoidHom.inr G G) F').coeff (x, y) = F.coeff x * F'.coeff y := by
  classical
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      add_mul]
  | single a c =>
    induction F' using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add F₁ F₂ h₁ h₂ =>
      rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        mul_add]
    | single b d =>
      rw [mapDomainAlg_single, mapDomainAlg_single, single_mul_single]
      simp only [AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, Prod.mk_add_mk, add_zero,
        zero_add, coeff_single, Finsupp.single_apply, Prod.mk.injEq]
      split_ifs <;> simp_all

theorem eq_single_of_isGroupLike {G : Type} [AddCommGroup G] [DecidableEq G] (F : AddMonoidAlgebra k G)
    (hmul : mapDomainAlg ((AddMonoidHom.id G).prod (AddMonoidHom.id G)) F =
      mapDomainAlg (AddMonoidHom.inl G G) F * mapDomainAlg (AddMonoidHom.inr G G) F)
    (hone : _root_.Desingularization.FunctorialResolution.JetTubes.CharacterGradings.counit G F = 1) : ∃ m, F = single m 1 := by
  have key : ∀ x y, (if x = y then F.coeff x else 0) = F.coeff x * F.coeff y := fun x y => by
    rw [← coeff_mapDomain_diagonal F x y, hmul, coeff_mapDomain_inl_mul_inr]
  have hsum : F.coeff.sum (fun _ c => c) = 1 := by rw [← counit_eq_sum_coeff]; exact hone
  obtain ⟨m, hm⟩ : ∃ m, F.coeff m ≠ 0 := by
    by_contra h
    have h0 : F.coeff = 0 := Finsupp.ext fun m => not_not.mp fun hm => h ⟨m, hm⟩
    rw [h0, Finsupp.sum_zero_index] at hsum
    exact zero_ne_one hsum
  have hm1 : F.coeff m = 1 := by
    have h := key m m
    rw [if_pos rfl] at h
    exact mul_left_cancel₀ hm (h.symm.trans (mul_one _).symm)
  refine ⟨m, ?_⟩
  ext x
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with hx
  · subst hx
    exact hm1
  · have h := key x m
    rw [if_neg (Ne.symm hx), hm1, mul_one] at h
    exact h.symm

end

end Desingularization.FunctorialResolution.JetTubes.CharacterGradings
