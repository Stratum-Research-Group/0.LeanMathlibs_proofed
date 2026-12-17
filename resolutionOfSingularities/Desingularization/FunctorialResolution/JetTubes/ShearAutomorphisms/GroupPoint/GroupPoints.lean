import Desingularization.FunctorialResolution.JetTubes.WeightComponents.ActionOnPoints
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient

universe u

namespace Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms

noncomputable section

variable {k : Type u} [Field k] {r L1 : ℕ}

@[ext]
structure GroupPoint (r L1 : ℕ) (Λ : Type u) [CommRing Λ] where
  linearPart : GL (Fin r) Λ
  firstUnit : Λˣ
  secondUnit : Λˣ
  baseShift : Fin L1 → Λ
  fiberShift : Fin r → Λ

namespace GroupPoint

variable {Λ Λ' Λ'' : Type u} [CommRing Λ] [Algebra k Λ] [CommRing Λ'] [Algebra k Λ'] [CommRing Λ''] [Algebra k Λ'']
variable (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (M : ℕ)

def act (γ : GroupPoint r L1 Λ) (P : ExtendedVariables L1 r → Λ) : ExtendedVariables L1 r → Λ := WeightComponents.actionOnPoints ρ1 M γ.linearPart γ.firstUnit γ.secondUnit γ.baseShift γ.fiberShift P

def inv (γ : GroupPoint r L1 Λ) : GroupPoint r L1 Λ where
  linearPart := γ.linearPart⁻¹
  firstUnit := γ.firstUnit⁻¹
  secondUnit := γ.secondUnit⁻¹
  baseShift := -(((γ.firstUnit : Λ) ^ M) • (representationEval ρ1 γ.linearPart⁻¹ γ.firstUnit⁻¹ γ.secondUnit⁻¹).mulVec γ.baseShift)
  fiberShift := -(((γ.firstUnit : Λ) ^ M) • Matrix.vecMul γ.fiberShift (γ.linearPart : Matrix (Fin r) (Fin r) Λ))

def map (f : Λ →ₐ[k] Λ') (γ : GroupPoint r L1 Λ) : GroupPoint r L1 Λ' where
  linearPart := Matrix.GeneralLinearGroup.map (f : Λ →+* Λ') γ.linearPart
  firstUnit := Units.map (f : Λ →* Λ') γ.firstUnit
  secondUnit := Units.map (f : Λ →* Λ') γ.secondUnit
  baseShift := fun i => f (γ.baseShift i)
  fiberShift := fun j => f (γ.fiberShift j)

def coords (γ : GroupPoint r L1 Λ) : Coordinate r (L1 + r) → Λ
  | .linear a b => (γ.linearPart : Matrix (Fin r) (Fin r) Λ) a b
  | .firstTorus => (γ.firstUnit : Λ)
  | .secondTorus => (γ.secondUnit : Λ)
  | .translation l => Fin.addCases γ.baseShift γ.fiberShift l

theorem act_base_coords (γ : GroupPoint r L1 Λ) (P : ExtendedVariables L1 r → Λ) :
    (fun i => act ρ1 M γ P (Sum.inl i)) =
      (representationEval ρ1 γ.linearPart γ.firstUnit γ.secondUnit).mulVec (P ∘ Sum.inl) + ((γ.firstUnit : Λ) * P tVar) ^ M • γ.baseShift := rfl

theorem act_tCoordinate (γ : GroupPoint r L1 Λ) (P : ExtendedVariables L1 r → Λ) : act ρ1 M γ P tVar = (γ.firstUnit : Λ) * P tVar := rfl

theorem act_fiber_coords (γ : GroupPoint r L1 Λ) (P : ExtendedVariables L1 r → Λ) :
    (fun j => act ρ1 M γ P (Sum.inr (Sum.inr j))) =
      Matrix.vecMul (fun j => P (Sum.inr (Sum.inr j))) ((γ.linearPart⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) +
        ((γ.firstUnit : Λ) * P tVar) ^ M • γ.fiberShift := rfl

variable {ρ1}

theorem repMatrix_inv_mul (hρ : IsRepresentation ρ1) (g : GL (Fin r) Λ) (u v : Λˣ) :
    representationEval ρ1 g⁻¹ u⁻¹ v⁻¹ * representationEval ρ1 g u v = 1 := by
  rw [← (hρ Λ).1, inv_mul_cancel, inv_mul_cancel, inv_mul_cancel, (hρ Λ).2.1, Units.val_one, one_smul]

theorem repMatrix_mul_inv (hρ : IsRepresentation ρ1) (g : GL (Fin r) Λ) (u v : Λˣ) :
    representationEval ρ1 g u v * representationEval ρ1 g⁻¹ u⁻¹ v⁻¹ = 1 := by
  rw [← (hρ Λ).1, mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, (hρ Λ).2.1, Units.val_one, one_smul]

theorem linear_mul_inv_coe (g : GL (Fin r) Λ) :
    (g : Matrix (Fin r) (Fin r) Λ) * ((g⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) = 1 := by
  exact Units.mul_inv g

theorem linear_inv_mul_coe (g : GL (Fin r) Λ) :
    ((g⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) * (g : Matrix (Fin r) (Fin r) Λ) = 1 := by
  exact Units.inv_mul g

theorem inv_inv (hρ : IsRepresentation ρ1) (γ : GroupPoint r L1 Λ) : inv ρ1 M (inv ρ1 M γ) = γ := by
  obtain ⟨g, u, v, b, c⟩ := γ
  refine GroupPoint.ext (_root_.inv_inv g) (_root_.inv_inv u) (_root_.inv_inv v) ?_ ?_
  · funext i
    simp only [inv, _root_.inv_inv, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      repMatrix_mul_inv hρ, Matrix.one_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_neg, neg_neg, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  · funext j
    simp only [inv, Matrix.neg_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul, linear_mul_inv_coe,
      Matrix.vecMul_one, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_neg, neg_neg, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

theorem act_inv_act (hρ : IsRepresentation ρ1) (γ : GroupPoint r L1 Λ) (P : ExtendedVariables L1 r → Λ) :
    act ρ1 M (inv ρ1 M γ) (act ρ1 M γ P) = P := by
  funext w
  rcases w with i | (⟨⟩ | j)
  · suffices h : (fun i => act ρ1 M (inv ρ1 M γ) (act ρ1 M γ P) (Sum.inl i)) = P ∘ Sum.inl from congrFun h i
    rw [act_base_coords, show act ρ1 M γ P ∘ Sum.inl = _ from act_base_coords ρ1 M γ P, act_tCoordinate]
    simp only [inv]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, repMatrix_inv_mul hρ, Matrix.one_mulVec, Matrix.mulVec_smul,
      ← mul_assoc, Units.inv_mul, one_mul]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_eq_mul]
    ring
  · show ((γ.firstUnit⁻¹ : Λˣ) : Λ) * (((γ.firstUnit : Λˣ) : Λ) * P tVar) = P tVar
    rw [← mul_assoc, Units.inv_mul, one_mul]
  · suffices h : (fun j => act ρ1 M (inv ρ1 M γ) (act ρ1 M γ P) (Sum.inr (Sum.inr j))) =
        fun j => P (Sum.inr (Sum.inr j)) from congrFun h j
    rw [act_fiber_coords, act_fiber_coords, act_tCoordinate]
    simp only [inv, _root_.inv_inv]
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, linear_inv_mul_coe, Matrix.vecMul_one, Matrix.smul_vecMul,
      ← mul_assoc, Units.inv_mul, one_mul]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Matrix.neg_vecMul, Matrix.smul_vecMul, smul_eq_mul]
    ring

theorem map_linear_inv_apply (f : Λ →ₐ[k] Λ') (g : GL (Fin r) Λ) (a b : Fin r) :
    f (((g⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) a b) =
      (((Matrix.GeneralLinearGroup.map (f : Λ →+* Λ') g)⁻¹ : GL (Fin r) Λ') : Matrix (Fin r) (Fin r) Λ') a b := by
  rw [← _root_.map_inv]
  rfl

private theorem rep_map_apply (f : Λ →ₐ[k] Λ') (g : GL (Fin r) Λ) (u v : Λˣ) (i j : Fin L1) :
    f (representationEval ρ1 g u v i j) =
      representationEval ρ1 (Matrix.GeneralLinearGroup.map (f : Λ →+* Λ') g) (Units.map (f : Λ →* Λ') u)
        (Units.map (f : Λ →* Λ') v) i j := by
  unfold representationEval
  rw [Matrix.map_apply, Matrix.map_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun s => (aeval s) (ρ1 i j)) ?_
  funext x
  rcases x with x | x | x
  · rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    exact map_linear_inv_apply f g x.1 x.2
  · simp only [Sum.elim_inr]
    split_ifs <;> simp

private theorem map_mulVec_rep (f : Λ →ₐ[k] Λ') (g : GL (Fin r) Λ) (u v : Λˣ) (x : Fin L1 → Λ) (i : Fin L1) :
    f (Matrix.mulVec (representationEval ρ1 g u v) x i) =
      Matrix.mulVec (representationEval ρ1 (Matrix.GeneralLinearGroup.map (f : Λ →+* Λ') g) (Units.map (f : Λ →* Λ') u)
        (Units.map (f : Λ →* Λ') v)) (fun l => f (x l)) i := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, rep_map_apply]

private theorem map_vecMul_coe (f : Λ →ₐ[k] Λ') (g : GL (Fin r) Λ) (x : Fin r → Λ) (j : Fin r) :
    f (Matrix.vecMul x (g : Matrix (Fin r) (Fin r) Λ) j) =
      Matrix.vecMul (fun l => f (x l)) ((Matrix.GeneralLinearGroup.map (f : Λ →+* Λ') g : GL (Fin r) Λ') :
        Matrix (Fin r) (Fin r) Λ') j := by
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
  rfl

private theorem map_vecMul_inv_coe (f : Λ →ₐ[k] Λ') (g : GL (Fin r) Λ) (x : Fin r → Λ) (j : Fin r) :
    f (Matrix.vecMul x ((g⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) j) =
      Matrix.vecMul (fun l => f (x l)) (((Matrix.GeneralLinearGroup.map (f : Λ →+* Λ') g)⁻¹ : GL (Fin r) Λ') :
        Matrix (Fin r) (Fin r) Λ') j := by
  rw [map_vecMul_coe, _root_.map_inv]

theorem map_act (f : Λ →ₐ[k] Λ') (γ : GroupPoint r L1 Λ) (P : ExtendedVariables L1 r → Λ) (w : ExtendedVariables L1 r) :
    f (act ρ1 M γ P w) = act ρ1 M (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.GroupPoint.map f γ) (fun w => f (P w)) w := by
  rcases w with i | (⟨⟩ | j)
  · simp only [act, WeightComponents.actionOnPoints, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_mul, map_pow, map_mulVec_rep, GroupPoint.map, Function.comp_def]
    simp [tVar]
  · simp [act, WeightComponents.actionOnPoints, GroupPoint.map]
  · simp only [act, WeightComponents.actionOnPoints, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_mul, map_pow, map_vecMul_inv_coe, GroupPoint.map, Function.comp_def]
    simp [tVar]

theorem map_inv (f : Λ →ₐ[k] Λ') (γ : GroupPoint r L1 Λ) : _root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.GroupPoint.map f (inv ρ1 M γ) = inv ρ1 M (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.GroupPoint.map f γ) := by
  refine GroupPoint.ext (_root_.map_inv _ _) (_root_.map_inv _ _) (_root_.map_inv _ _) ?_ ?_
  · funext i
    simp only [GroupPoint.map, inv, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, map_neg, map_mul, map_pow,
      map_mulVec_rep, _root_.map_inv, Units.coe_map, MonoidHom.coe_coe]
  · funext j
    simp only [GroupPoint.map, inv, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, map_neg, map_mul, map_pow,
      map_vecMul_coe, Units.coe_map, MonoidHom.coe_coe]

theorem map_map (f : Λ →ₐ[k] Λ') (f' : Λ' →ₐ[k] Λ'') (γ : GroupPoint r L1 Λ) :
    _root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.GroupPoint.map f' (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.GroupPoint.map f γ) = _root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.GroupPoint.map (f'.comp f) γ := by
  rfl

theorem coords_map (f : Λ →ₐ[k] Λ') (γ : GroupPoint r L1 Λ) (x : Coordinate r (L1 + r)) :
    coords (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.GroupPoint.map f γ) x = f (coords γ x) := by
  rcases x with ⟨a, b⟩ | _ | _ | l
  · rfl
  · rfl
  · rfl
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · simp [coords, GroupPoint.map, Fin.addCases_left]
    · simp [coords, GroupPoint.map, Fin.addCases_right]

theorem ext_coords {γ γ' : GroupPoint r L1 Λ} (h : ∀ x, coords γ x = coords γ' x) : γ = γ' := by
  refine GroupPoint.ext (Units.ext (Matrix.ext fun a b => h (.linear a b))) (Units.ext (h .firstTorus))
    (Units.ext (h .secondTorus)) ?_ ?_
  · funext i
    simpa [coords] using h (.translation (Fin.castAdd r i))
  · funext j
    simpa [coords] using h (.translation (Fin.natAdd L1 j))

def ofCoords (c : Coordinate r (L1 + r) → Λ) (h : IsUnit (aeval (c ∘ embedVariables r (L1 + r)) (determinant r 0 k))) : GroupPoint r L1 Λ where
  linearPart := groupElement (aeval (c ∘ embedVariables r (L1 + r))) h
  firstUnit := unitU (aeval (c ∘ embedVariables r (L1 + r))) h
  secondUnit := unitV (aeval (c ∘ embedVariables r (L1 + r))) h
  baseShift := fun i => c (.translation (Fin.castAdd r i))
  fiberShift := fun j => c (.translation (Fin.natAdd L1 j))

theorem coords_ofCoords (c : Coordinate r (L1 + r) → Λ) (h : IsUnit (aeval (c ∘ embedVariables r (L1 + r)) (determinant r 0 k)))
    (x : Coordinate r (L1 + r)) : coords (ofCoords c h) x = c x := by
  rcases x with ⟨a, b⟩ | _ | _ | l
  · simp [coords, ofCoords, embedVariables]
  · simp [coords, ofCoords, embedVariables]
  · simp [coords, ofCoords, embedVariables]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · simp [coords, ofCoords]
    · simp [coords, ofCoords]

theorem isUnit_det_coords (γ : GroupPoint r L1 Λ) : IsUnit (aeval (coords γ ∘ embedVariables r (L1 + r)) (determinant r 0 k)) := by
  rw [apply_detPoly]
  have hM : (Matrix.of fun a b : Fin r => aeval (coords γ ∘ embedVariables r (L1 + r)) (X (Coordinate.linear a b) : MvPolynomial (Coordinate r 0) k)) =
      (γ.linearPart : Matrix (Fin r) (Fin r) Λ) := by
    ext a b
    simp [coords, embedVariables]
  rw [hM]
  refine ((Matrix.isUnits_det_units γ.linearPart).mul ?_).mul ?_
  · simpa [coords, embedVariables] using γ.firstUnit.isUnit
  · simpa [coords, embedVariables] using γ.secondUnit.isUnit

end GroupPoint

end

end Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms
