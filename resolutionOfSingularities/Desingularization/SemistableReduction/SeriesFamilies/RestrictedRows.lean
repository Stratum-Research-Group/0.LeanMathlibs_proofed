import Desingularization.SemistableReduction.SeriesFamilies.LogJacobianMinor
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def extendByZero {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (f : K) : K' := by
  classical exact if h : f ∈ ξ then ρ ⟨f, h⟩ else 0

theorem extendByZero_coe {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (f : ξ) : extendByZero ρ (f : K) = ρ f := by
  unfold extendByZero
  rw [dif_pos f.2]

theorem inv_apply_eq_apply_inv {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (f : ξ) (hf : Desingularization.LogRegularModels.IsUnitIn ξ (f : K)) :
    (ρ f)⁻¹ = ρ ⟨(f : K)⁻¹, hf.2.2⟩ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul]
  have h : f * ⟨(f : K)⁻¹, hf.2.2⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hf.2.1])
  rw [h, map_one]

theorem coeff_inv_mul_induced_apply {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {σ σ' : Type} (τ : K → MvPowerSeries σ K)
    (τ' : K' → MvPowerSeries σ' K') (E : σ' ≃ σ)
    (H : ∀ f : ξ, ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain E d) (τ f) ∈ ξ, coeff d (τ' (ρ f)) = ρ ⟨_, hf⟩)
    (f : ξ) (hf : Desingularization.LogRegularModels.IsUnitIn ξ (f : K)) (d : σ' →₀ ℕ) (hm : coeff (Finsupp.equivMapDomain E d) (C ((f : K)⁻¹) * τ f) ∈ ξ) :
    coeff d (C (ρ f)⁻¹ * τ' (ρ f)) = ρ ⟨_, hm⟩ := by
  obtain ⟨h1, e1⟩ := H f d
  rw [coeff_C_mul, e1, inv_apply_eq_apply_inv ρ f hf, ← map_mul]
  congr 1
  apply Subtype.ext
  simp [coeff_C_mul]

theorem coeff_induced_apply {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {σ σ' : Type} (τ : K → MvPowerSeries σ K)
    (τ' : K' → MvPowerSeries σ' K') (E : σ' ≃ σ)
    (H : ∀ f : ξ, ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain E d) (τ f) ∈ ξ, coeff d (τ' (ρ f)) = ρ ⟨_, hf⟩)
    (f : ξ) (d : σ' →₀ ℕ) (hm : coeff (Finsupp.equivMapDomain E d) (τ f) ∈ ξ) :
    coeff d (τ' (ρ f)) = ρ ⟨_, hm⟩ := by
  obtain ⟨h1, e1⟩ := H f d
  rw [e1]
end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

abbrev RestrictedRowIndex (ξ : Subalgebra k K) {R : Subalgebra k K} {πR : Set K} (C' : Desingularization.LogRegularModels.LogCoordinates R πR) : Type :=
  {i // Desingularization.LogRegularModels.IsUnitIn ξ (C'.e i : K)} ⊕ Fin C'.c ⊕ Fin C'.d

def restrictedRowIndexToRow (ξ : Subalgebra k K) {R : Subalgebra k K} {πR : Set K} (C' : Desingularization.LogRegularModels.LogCoordinates R πR) :
    RestrictedRowIndex ξ C' → Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d := Sum.map Subtype.val id

theorem restrictedRowIndexToRow_injective (ξ : Subalgebra k K) {R : Subalgebra k K} {πR : Set K} (C' : Desingularization.LogRegularModels.LogCoordinates R πR) :
    Function.Injective (restrictedRowIndexToRow ξ C') :=
  Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩

noncomputable def restrictedCoords {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R : Subalgebra k K} {πR : Set K} (C' : Desingularization.LogRegularModels.LogCoordinates R πR) :
    RestrictedRowIndex ξ C' → K' :=
  Sum.elim (fun i => extendByZero ρ (C'.e i.1 : K)) (Sum.elim (fun l => extendByZero ρ (C'.y l)) (fun l => extendByZero ρ (C'.W l)))

def restrictedIsBoundary (ξ : Subalgebra k K) {R : Subalgebra k K} {πR : Set K} (C' : Desingularization.LogRegularModels.LogCoordinates R πR) : RestrictedRowIndex ξ C' → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

theorem isUnitIn_det_restrictedRows_residueImage {ξ R : Subalgebra k K} (hRξ : R ≤ ξ) (ρ : ξ →ₐ[k] K') {πR : Set K} (C' : Desingularization.LogRegularModels.LogCoordinates R πR)
    [Fintype (RestrictedRowIndex ξ C')] [DecidableEq (RestrictedRowIndex ξ C')]
    (hmem : (∀ i, (C'.e i : K) ∈ R) ∧ (∀ l, C'.y l ∈ R) ∧ ∀ l, C'.W l ∈ R)
    {σ σ' : Type} (τ : K → MvPowerSeries σ K) (τ' : K' → MvPowerSeries σ' K') (E : σ' ≃ σ)
    (H : ∀ f : ξ, ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain E d) (τ f) ∈ ξ, coeff d (τ' (ρ f)) = ρ ⟨_, hf⟩)
    (hrow : ∀ n, HasCoeffsIn R (logJacobianRows C' τ n)) (a : RestrictedRowIndex ξ C' → σ)
    (hdet : Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRows C' τ (restrictedRowIndexToRow ξ C' i))))) :
    Desingularization.LogRegularModels.IsUnitIn (residueImage ρ R) (Matrix.det (Matrix.of fun (i : RestrictedRowIndex ξ C') l => coeff (Finsupp.single (E.symm (a l)) 1)
      (if restrictedIsBoundary ξ C' i then C (restrictedCoords ρ C' i)⁻¹ * τ' (restrictedCoords ρ C' i) else τ' (restrictedCoords ρ C' i)))) := by
  set U : Matrix (RestrictedRowIndex ξ C') (RestrictedRowIndex ξ C') K :=
    Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRows C' τ (restrictedRowIndexToRow ξ C' i)) with hUdef
  have hUξ : ∀ i l, U i l ∈ ξ := fun i l => hRξ (hrow _ _)
  let Mξ : Matrix (RestrictedRowIndex ξ C') (RestrictedRowIndex ξ C') ξ := Matrix.of fun i l => ⟨U i l, hUξ i l⟩
  have hd : ∀ l, Finsupp.equivMapDomain E (Finsupp.single (E.symm (a l)) 1) = Finsupp.single (a l) 1 := by
    intro l
    rw [Finsupp.equivMapDomain_single, Equiv.apply_symm_apply]
  have hent : (Matrix.of fun (i : RestrictedRowIndex ξ C') l => coeff (Finsupp.single (E.symm (a l)) 1)
      (if restrictedIsBoundary ξ C' i then C (restrictedCoords ρ C' i)⁻¹ * τ' (restrictedCoords ρ C' i) else τ' (restrictedCoords ρ C' i))) = ρ.toRingHom.mapMatrix Mξ := by
    ext i l
    rcases i with ⟨j, hj⟩ | j | j
    · have hx : restrictedCoords ρ C' (Sum.inl ⟨j, hj⟩) = ρ ⟨C'.e j, hRξ (hmem.1 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      have hε : restrictedIsBoundary ξ C' (Sum.inl ⟨j, hj⟩) = true := rfl
      simp only [Matrix.of_apply, hε, if_true, hx, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.coe_toRingHom]
      rw [coeff_inv_mul_induced_apply ρ τ τ' E H ⟨_, hRξ (hmem.1 j)⟩ hj _ (by rw [hd]; exact hUξ (Sum.inl ⟨j, hj⟩) l)]
      refine congrArg ρ (Subtype.ext ?_)
      simp only [Mξ, Matrix.of_apply, hd, U]
      rfl
    · have hx : restrictedCoords ρ C' (Sum.inr (Sum.inl j)) = ρ ⟨C'.y j, hRξ (hmem.2.1 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      have hε : restrictedIsBoundary ξ C' (Sum.inr (Sum.inl j)) = false := rfl
      simp only [Matrix.of_apply, hε, Bool.false_eq_true, if_false, hx, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.coe_toRingHom]
      rw [coeff_induced_apply ρ τ τ' E H ⟨_, hRξ (hmem.2.1 j)⟩ _ (by rw [hd]; exact hUξ (Sum.inr (Sum.inl j)) l)]
      refine congrArg ρ (Subtype.ext ?_)
      simp only [Mξ, Matrix.of_apply, hd, U]
      rfl
    · have hx : restrictedCoords ρ C' (Sum.inr (Sum.inr j)) = ρ ⟨C'.W j, hRξ (hmem.2.2 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      have hε : restrictedIsBoundary ξ C' (Sum.inr (Sum.inr j)) = false := rfl
      simp only [Matrix.of_apply, hε, Bool.false_eq_true, if_false, hx, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.coe_toRingHom]
      rw [coeff_induced_apply ρ τ τ' E H ⟨_, hRξ (hmem.2.2 j)⟩ _ (by rw [hd]; exact hUξ (Sum.inr (Sum.inr j)) l)]
      refine congrArg ρ (Subtype.ext ?_)
      simp only [Mξ, Matrix.of_apply, hd, U]
      rfl
  rw [hent, ← RingHom.map_det]
  have hdetξ : ((Matrix.det Mξ : ξ) : K) = Matrix.det U := by
    have h := RingHom.map_det ξ.val.toRingHom Mξ
    rw [show ((Matrix.det Mξ : ξ) : K) = ξ.val.toRingHom (Matrix.det Mξ) from rfl, h]
    rfl
  have hu : Desingularization.LogRegularModels.IsUnitIn R ((Matrix.det Mξ : ξ) : K) := by
    rw [hdetξ]
    exact hdet
  exact isUnitIn_residueImage hRξ _ hu
end

end Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
