import Mathlib
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
open Module

def monomialExponentMatrix {r r' s : ℕ} {T : Type} [DecidableEq T] (P : Matrix (Fin r' ⊕ Fin s) (Fin r) ℤ) :
    Matrix (Fin r' ⊕ (Fin s ⊕ T)) (Fin r ⊕ T) ℤ := fun ρ m =>
  match ρ, m with
  | Sum.inl j, Sum.inl i => P (Sum.inl j) i
  | Sum.inr (Sum.inl l), Sum.inl i => P (Sum.inr l) i
  | Sum.inr (Sum.inr t), Sum.inr t' => if t = t' then 1 else 0
  | _, _ => 0

def monomialExponentMatrixInv {r r' s : ℕ} {T : Type} [DecidableEq T] (Pinv : Matrix (Fin r) (Fin r' ⊕ Fin s) ℤ) :
    Matrix (Fin r ⊕ T) (Fin r' ⊕ (Fin s ⊕ T)) ℤ := fun m ρ =>
  match m, ρ with
  | Sum.inl i, Sum.inl j => Pinv i (Sum.inl j)
  | Sum.inl i, Sum.inr (Sum.inl l) => Pinv i (Sum.inr l)
  | Sum.inr t', Sum.inr (Sum.inr t) => if t' = t then 1 else 0
  | _, _ => 0

theorem monomialExponentMatrix_mul_monomialExponentMatrixInv {r r' s : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (P : Matrix (Fin r' ⊕ Fin s) (Fin r) ℤ) (Pinv : Matrix (Fin r) (Fin r' ⊕ Fin s) ℤ) (hP : P * Pinv = 1) :
    monomialExponentMatrix (T := T) P * monomialExponentMatrixInv (T := T) Pinv = 1 := by
  have hP' : ∀ a b, ∑ i, P a i * Pinv i b = if a = b then 1 else 0 := fun a b => by
    have := congrFun (congrFun hP a) b
    rw [Matrix.mul_apply] at this; rw [this, Matrix.one_apply]
  ext ρ ρ'
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rcases ρ with j | l | t <;> rcases ρ' with j' | l' | t' <;>
    simp [monomialExponentMatrix, monomialExponentMatrixInv, hP', Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem isUnit_det_monomialExponentMatrix_submatrix {r r' s : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (P : Matrix (Fin r' ⊕ Fin s) (Fin r) ℤ) (Pinv : Matrix (Fin r) (Fin r' ⊕ Fin s) ℤ) (hP : P * Pinv = 1)
    (ε : (Fin r' ⊕ (Fin s ⊕ T)) ≃ (Fin r ⊕ T)) :
    IsUnit ((monomialExponentMatrix (T := T) P).submatrix id ε).det := by
  have h1 : (monomialExponentMatrix (T := T) P).submatrix id ε * (monomialExponentMatrixInv (T := T) Pinv).submatrix ε id = 1 := by
    rw [Matrix.submatrix_mul_equiv, monomialExponentMatrix_mul_monomialExponentMatrixInv P Pinv hP, Matrix.submatrix_id_id]
  exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h1, Matrix.det_one])

theorem exists_ker_generators_of_map_eq_single {r r' : ℕ} (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r' → Fin r → ℤ)
    (hb : ∀ j, φ (b j) = Pi.single j 1) :
    ∃ (s : ℕ) (g : Fin s → Fin r → ℤ) (Pinv : Matrix (Fin r) (Fin r' ⊕ Fin s) ℤ) (eb : Fin r ≃ Fin r' ⊕ Fin s),
      (∀ l, φ (g l) = 0) ∧ (∀ a, φ a = 0 → ∃ m : Fin s → ℤ, a = ∑ l, m l • g l) ∧
      (Matrix.of fun ρ i => Sum.elim b g ρ i) * Pinv = 1 := by
  classical
  let N := LinearMap.ker φ.toIntLinearMap
  let gB := Module.finBasis ℤ N
  let s := Module.finrank ℤ N
  let g : Fin s → Fin r → ℤ := fun l => (gB l : Fin r → ℤ)
  have hg0 : ∀ l, φ (g l) = 0 := fun l => (gB l).2
  have memN : ∀ a, φ a = 0 → a ∈ N := fun a ha => LinearMap.mem_ker.2 ha
  have hgN : ∀ a (ha : φ a = 0), a = ∑ l, gB.repr ⟨a, memN a ha⟩ l • g l := by
    intro a ha
    have := gB.sum_repr ⟨a, memN a ha⟩
    have h2 := congrArg Subtype.val this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  let vv : Fin r' ⊕ Fin s → Fin r → ℤ := Sum.elim b g
  have hphi_sum : ∀ a, φ (a - ∑ j, φ a j • b j) = 0 := by
    intro a
    rw [map_sub, map_sum]
    simp only [map_zsmul, hb]
    rw [sub_eq_zero]; ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hli : LinearIndependent ℤ vv := by
    rw [Fintype.linearIndependent_iff]
    intro cf hcf
    rw [Fintype.sum_sum_type] at hcf
    have h1 : ∀ j, cf (Sum.inl j) = 0 := by
      intro j
      have := congrArg (fun x => φ x j) hcf
      simp only [map_add, map_sum, map_zsmul, vv, Sum.elim_inl, Sum.elim_inr, hb, hg0, smul_zero,
        Finset.sum_const_zero, add_zero, map_zero, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      simpa [Finset.sum_ite_eq] using this
    have h2 : ∑ l, cf (Sum.inr l) • gB l = 0 := by
      apply Subtype.ext
      simp only [h1, zero_smul, Finset.sum_const_zero, zero_add, vv, Sum.elim_inr] at hcf
      simpa [g] using hcf
    have h3 := (Fintype.linearIndependent_iff.1 gB.linearIndependent) _ h2
    rintro (j | l)
    · exact h1 j
    · exact h3 l
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range vv) := by
    intro a _
    have ha := hgN _ (hphi_sum a)
    have : a = ∑ j, φ a j • vv (Sum.inl j) + ∑ l, gB.repr ⟨_, memN _ (hphi_sum a)⟩ l • vv (Sum.inr l) := by
      simp only [vv, Sum.elim_inl, Sum.elim_inr]; rw [← ha]; abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
      (Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  let BB := Basis.mk hli hsp
  have hcard : Fintype.card (Fin r' ⊕ Fin s) = Fintype.card (Fin r) := by
    rw [← Module.finrank_eq_card_basis BB, Module.finrank_fin_fun]; simp
  refine ⟨s, g, Matrix.of fun i ρ => BB.repr (Pi.single i 1) ρ, (Fintype.equivOfCardEq hcard).symm, hg0,
    fun a ha => ⟨_, hgN a ha⟩, ?_⟩
  ext ρ ρ'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hv : vv ρ = ∑ i, vv ρ i • (Pi.single i 1 : Fin r → ℤ) := by
    ext i'; simp [Finset.sum_apply, Pi.single_apply]
  have := congrArg (fun x => BB.repr x ρ') hv
  simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at this
  have hr : BB.repr (vv ρ) = Finsupp.single ρ 1 := by
    rw [show vv ρ = BB ρ from (Basis.mk_apply hli hsp ρ).symm, Basis.repr_self]
  rw [hr, Finsupp.single_apply] at this
  simp only [Matrix.of_apply]
  rw [← this]
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
