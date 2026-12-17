import Foliation.AllRanks.Local.TerminalCase.SettingCompatibility
import Foliation.AllRanks.Local.TerminalCase.TerminalDataRewritingMatrices

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition DenseTowers SplittingOperator Splitting Matrix
open TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem sum_mem_boundaryNormalization {ι : Type*} (s : Finset ι) {f : ι → E} (h : ∀ i ∈ s, f i ∈ D.boundaryNormalization) : ∑ i ∈ s, f i ∈ D.boundaryNormalization :=
  Subalgebra.sum_mem _ h

theorem sharpResidue_add_of_mem_boundaryNormalization (hV : D.IsValidWithoutGoodOrDensity n ρ) {a b : E} (ha : a ∈ D.boundaryNormalization) (hb : b ∈ D.boundaryNormalization) :
    sharpResidue D (a + b) = sharpResidue D a + sharpResidue D b := by
  obtain ⟨hloc, -⟩ := hV.isNormalized
  exact (sharpResidue_isResidueMap hV).2.2.1 a ha b hb

theorem sharpResidue_mul_of_mem_boundaryNormalization (hV : D.IsValidWithoutGoodOrDensity n ρ) {a b : E} (ha : a ∈ D.boundaryNormalization) (hb : b ∈ D.boundaryNormalization) :
    sharpResidue D (a * b) = sharpResidue D a * sharpResidue D b := by
  obtain ⟨hloc, -⟩ := hV.isNormalized
  exact (sharpResidue_isResidueMap hV).2.2.2.1 a ha b hb

theorem sharpResidue_sum_of_mem_boundaryNormalization (hV : D.IsValidWithoutGoodOrDensity n ρ) {ι : Type*} (s : Finset ι) {f : ι → E} (hf : ∀ i ∈ s, f i ∈ D.boundaryNormalization) :
    sharpResidue D (∑ i ∈ s, f i) = ∑ i ∈ s, sharpResidue D (f i) := by
  classical
  obtain ⟨hloc, -⟩ := hV.isNormalized
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := (sharpResidue_isResidueMap hV).2.2.2.2.1 0
    simpa using this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      sharpResidue_add_of_mem_boundaryNormalization hV (hf a (Finset.mem_insert_self a s)) (sum_mem_boundaryNormalization s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem sharpResidue_one_of_isValidWithoutGoodOrDensity (hV : D.IsValidWithoutGoodOrDensity n ρ) : sharpResidue D 1 = 1 := by
  obtain ⟨hloc, -⟩ := hV.isNormalized
  have := (sharpResidue_isResidueMap hV).2.2.2.2.1 1
  simpa using this

theorem sharpResidue_zero_of_isValidWithoutGoodOrDensity (hV : D.IsValidWithoutGoodOrDensity n ρ) : sharpResidue D 0 = 0 := by
  obtain ⟨hloc, -⟩ := hV.isNormalized
  have := (sharpResidue_isResidueMap hV).2.2.2.2.1 0
  simpa using this

theorem exists_inv_over_boundaryNormalization_of_sharpResidue (hV : D.IsValidWithoutGoodOrDensity n ρ) {q : ℕ} (β : Fin q → Fin q → E) (hβ : ∀ i l, β i l ∈ D.boundaryNormalization)
    (Q : Matrix (Fin q) (Fin q) Ω) (hQ : IsUnit Q.det) (hres : ∀ i l, sharpResidue D (β i l) = Q i l) :
    ∃ γ : Fin q → Fin q → E, (∀ i l, γ i l ∈ D.boundaryNormalization) ∧ (∀ i m, ∑ l, γ i l * β l m = if i = m then 1 else 0) ∧
      ∀ i l, sharpResidue D (γ i l) = Q⁻¹ i l := by
  obtain ⟨hloc, -⟩ := hV.isNormalized
  obtain ⟨βM, hβM⟩ : ∃ M : Matrix (Fin q) (Fin q) D.boundaryNormalization, ∀ i l, ((M i l : D.boundaryNormalization) : E) = β i l :=
    ⟨fun i l => ⟨β i l, hβ i l⟩, fun _ _ => rfl⟩
  have hmap : (residueRingHom hV).mapMatrix βM = Q := by
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, residueRingHom_apply]
    rw [hβM]; exact hres i l
  have hdet : IsUnit βM.det := by
    refine isUnit_of_residueRingHom_ne_zero hV ?_
    rw [RingHom.map_det, hmap]; exact hQ.ne_zero
  have h2 : βM⁻¹ * βM = 1 := nonsing_inv_mul _ hdet
  refine ⟨fun i l => ((βM⁻¹ i l : D.boundaryNormalization) : E), fun i l => (βM⁻¹ i l).2, fun i m => ?_, fun i l => ?_⟩
  · have e := congrFun (congrFun h2 i) m
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    have e' := congrArg (fun x : D.boundaryNormalization => (x : E)) e
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, hβM] at e'
    show ∑ l, ((βM⁻¹ i l : D.boundaryNormalization) : E) * β l m = if i = m then 1 else 0
    rw [e']
    split_ifs <;> simp
  · have hinv : (residueRingHom hV).mapMatrix βM⁻¹ * Q = 1 := by
      rw [← hmap, ← _root_.map_mul, h2, _root_.map_one]
    rw [Matrix.inv_eq_left_inv hinv]
    rfl

theorem connection₂_matrix_in_refinedBasis (hV : D.IsValidWithoutGoodOrDensity n ρ) {X : Derivation k E E} (hX : IsLogDerivation D.boundaryNormalization D.n X) (hT : PreservesMaxIdeal D X)
    {δ : Derivation k Ω Ω} (hδ : ∀ z ∈ D.boundaryNormalization, ∀ w w' : Ω, IsResidue D z w → IsResidue D (X z) w' → δ w = w')
    {e' : ℕ} (nl nnew : Fin e' → E) (B2 Q : Matrix (Fin e') (Fin e') Ω) (hQ : IsUnit Q.det)
    (hnab : ∀ l, ∃ b : Fin e' → E, (∀ l', b l' ∈ D.boundaryNormalization) ∧ MemMaxSqAddBoundary D (X (nl l) - ∑ l', b l' * nl l') ∧
      ∀ l', IsResidue D (b l') (B2 l l'))
    (hcls : ∀ i, ∃ b : Fin e' → E, (∀ l, b l ∈ D.boundaryNormalization) ∧ MemMaxSqAddBoundary D (nnew i - ∑ l, b l * nl l) ∧
      ∀ l, IsResidue D (b l) (Q i l)) :
    ∀ i, ∃ b : Fin e' → E, (∀ m, b m ∈ D.boundaryNormalization) ∧ MemMaxSqAddBoundary D (X (nnew i) - ∑ m, b m * nnew m) ∧
      ∀ m, IsResidue D (b m) (Statement.gaugeTransform δ B2 Q i m) := by
  obtain ⟨hloc, -⟩ := hV.isNormalized
  choose bb hbbO hbbJ hbbR using hnab
  choose β hβO hβJ hβR using hcls
  obtain ⟨γ, hγO, hγβ, hγR⟩ := exists_inv_over_boundaryNormalization_of_sharpResidue hV β hβO Q hQ fun i l => sharpResidue_eq hV (hβO i l) (hβR i l)
  intro i
  set Jn : Fin e' → E := fun m => nnew m - ∑ l, β m l * nl l with hJn
  set Jl : Fin e' → E := fun l => X (nl l) - ∑ l', bb l l' * nl l' with hJl
  set C : Fin e' → E := fun l' => X (β i l') + ∑ l, β i l * bb l l' with hC
  have hCO : ∀ l', C l' ∈ D.boundaryNormalization := fun l' =>
    D.boundaryNormalization.add_mem (hX.1 _ (hβO i l')) (sum_mem_boundaryNormalization _ fun l _ => D.boundaryNormalization.mul_mem (hβO i l) (hbbO l l'))
  refine ⟨fun m => ∑ l', C l' * γ l' m, fun m => sum_mem_boundaryNormalization _ fun l' _ => D.boundaryNormalization.mul_mem (hCO l') (hγO l' m), ?_, ?_⟩
  ·
    have F2 : X (nnew i) = X (Jn i) + (∑ l, β i l * X (nl l) + ∑ l, nl l * X (β i l)) := by
      have : nnew i = Jn i + ∑ l, β i l * nl l := by simp [hJn]
      conv_lhs => rw [this]
      rw [_root_.map_add, map_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hnl : ∀ l', ∑ m, γ l' m * nnew m = ∑ m, γ l' m * Jn m + nl l' := by
      intro l'
      have e1 : ∀ m, nnew m = Jn m + ∑ l, β m l * nl l := fun m => by simp [hJn]
      simp only [e1, _root_.mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp only [← _root_.mul_assoc, ← Finset.sum_mul, hγβ, ite_mul, _root_.one_mul, MulZeroClass.zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    have F3 : ∑ m, (∑ l', C l' * γ l' m) * nnew m = ∑ l', C l' * ∑ m, γ l' m * Jn m + ∑ l', C l' * nl l' := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l' _ => ?_
      simp only [← Finset.mul_sum, _root_.mul_assoc]
      rw [hnl l', _root_.mul_add]
    have F4 : ∑ l, β i l * X (nl l) = ∑ l, β i l * Jl l + ∑ l', (∑ l, β i l * bb l l') * nl l' := by
      have e1 : ∀ l, X (nl l) = Jl l + ∑ l', bb l l' * nl l' := fun l => by simp [hJl]
      simp only [e1, _root_.mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => by ring
    have F5 : ∑ l', C l' * nl l' = ∑ l', nl l' * X (β i l') + ∑ l', (∑ l, β i l * bb l l') * nl l' := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l' _ => ?_
      simp only [hC]; ring
    have key : X (nnew i) - ∑ m, (∑ l', C l' * γ l' m) * nnew m =
        X (Jn i) + ∑ l, β i l * Jl l - ∑ l', C l' * ∑ m, γ l' m * Jn m := by
      rw [F2, F3, F4, F5]; ring
    rw [key]
    refine memMaxSqAddBoundary_sub (memMaxSqAddBoundary_add (memMaxSqAddBoundary_apply_of_tang hV hX hT (hβJ i)) (memMaxSqAddBoundary_sum _ fun l _ => memMaxSqAddBoundary_mul_left (hβO i l) (hbbJ l)))
      (memMaxSqAddBoundary_sum _ fun l' _ => memMaxSqAddBoundary_mul_left (hCO l') (memMaxSqAddBoundary_sum _ fun m _ => memMaxSqAddBoundary_mul_left (hγO l' m) (hβJ m)))
  · intro m
    have hbm : (∑ l', C l' * γ l' m) ∈ D.boundaryNormalization := sum_mem_boundaryNormalization _ fun l' _ => D.boundaryNormalization.mul_mem (hCO l') (hγO l' m)
    convert sharpResidue_spec hV hbm using 1
    rw [sharpResidue_sum_of_mem_boundaryNormalization hV _ fun l' _ => D.boundaryNormalization.mul_mem (hCO l') (hγO l' m)]
    rw [Statement.gaugeTransform, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [sharpResidue_mul_of_mem_boundaryNormalization hV (hCO l') (hγO l' m), hγR]
    congr 1
    simp only [hC]
    rw [sharpResidue_add_of_mem_boundaryNormalization hV (hX.1 _ (hβO i l')) (sum_mem_boundaryNormalization _ fun l _ => D.boundaryNormalization.mul_mem (hβO i l) (hbbO l l')),
      sharpResidue_sum_of_mem_boundaryNormalization hV _ fun l _ => D.boundaryNormalization.mul_mem (hβO i l) (hbbO l l')]
    rw [Matrix.add_apply, Matrix.mul_apply]
    congr 1
    · show δ (Q i l') = _
      exact hδ _ (hβO i l') _ _ (hβR i l') (sharpResidue_spec hV (hX.1 _ (hβO i l')))
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [sharpResidue_mul_of_mem_boundaryNormalization hV (hβO i l) (hbbO l l'), sharpResidue_eq hV (hβO i l) (hβR i l), sharpResidue_eq hV (hbbO l l') (hbbR l l')]

end Foliation.AllRanks.Local.TerminalCase
