import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.HorizontalEtaleLevelChartDefs
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.EtaleFaithfullyFlatDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LinearIndependenceOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.IntegersSplit
open scoped NNReal TensorProduct
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.AdjoinRestriction

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_linearIndep_family_one_mem_span (L : FunctionFieldForm g K) (n : ℕ) (c : Fin n → g.Eb) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (a : Fin n → Fin (m + 1) → g.Eb), e 0 = 1 ∧ LinearIndepOverLevelFieldOverSubfield L.toDiscreteSubfieldOver e ∧
      (∀ i j, a i j ∈ L.E) ∧ ∀ i, c i = ∑ j, a i j * e j := by
  have hϖ1 : g.vE L.ϖ < 1 := L.lt
  have hN : ∀ i, ∃ N : ℕ, g.vE L.ϖ ^ N * g.vE (c i) ≤ 1 := fun i => by
    have hpos : (0 : ℝ≥0) < (g.vE (c i) + 1)⁻¹ := inv_pos.2 (add_pos_of_nonneg_of_pos (zero_le) one_pos)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hϖ1
    refine ⟨N, ?_⟩
    calc g.vE L.ϖ ^ N * g.vE (c i) ≤ (g.vE (c i) + 1)⁻¹ * (g.vE (c i) + 1) :=
          mul_le_mul' hN.le (le_add_of_nonneg_right zero_le_one)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt (add_pos_of_nonneg_of_pos (zero_le) one_pos))
  choose N hN using hN
  let M : ℕ := ∑ i, N i
  have hM : ∀ i, g.vE (L.ϖ ^ M * c i) ≤ 1 := fun i => by
    rw [map_mul, map_pow]
    refine le_trans (mul_le_mul' (pow_le_pow_of_le_one (zero_le) hϖ1.le
      (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i))) le_rfl) (hN i)
  obtain ⟨m, e, a, he0, -, hind, ha, hc⟩ := FormsOverSubfield.integersSplitOverLevelIntegersOverSubfield kk g g.E₀ L.toDiscreteSubfieldOver n (fun i => L.ϖ ^ M * c i) hM
  have hϖ0 : L.ϖ ^ M ≠ 0 := pow_ne_zero _ L.ne
  refine ⟨m, e, fun i j => (L.ϖ ^ M)⁻¹ * a i j, he0, hind,
    fun i j => mul_mem (inv_mem (pow_mem L.mem M)) (ha i j).1, fun i => ?_⟩
  calc c i = (L.ϖ ^ M)⁻¹ * (L.ϖ ^ M * c i) := by rw [← mul_assoc, inv_mul_cancel₀ hϖ0, one_mul]
    _ = _ := by
      rw [hc i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

theorem exists_sum_of_mem_adjoin_image_inclusion (L : FunctionFieldForm g K) (C : Subalgebra L.E L.FormField) {x : K}
    (hx : x ∈ Algebra.adjoin g.Eb (L.incl '' (C : Set L.FormField))) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (b : Fin n → C), x = ∑ i, algebraMap g.Eb K (c i) * L.incl (b i) := by
  let Mn : Submonoid K := C.toSubsemiring.toSubmonoid.map (L.incl : L.FormField →* K)
  have hM : (Mn : Set K) = L.incl '' (C : Set L.FormField) := rfl
  have h1 : x ∈ Submodule.span g.Eb (Mn : Set K) := by
    have h0 := Algebra.adjoin_eq_span g.Eb (L.incl '' (C : Set L.FormField))
    rw [← hM, Submonoid.closure_eq] at h0
    rw [← h0]
    exact hx
  obtain ⟨n, c, t, rfl⟩ := Submodule.mem_span_set'.1 h1
  have h2 : ∀ i, ∃ b : C, L.incl b = (t i : K) := fun i => by
    obtain ⟨b, hb, hbe⟩ := (t i).2
    exact ⟨⟨b, hb⟩, hbe⟩
  choose b hb using h2
  exact ⟨n, c, b, Finset.sum_congr rfl fun i _ => by rw [hb, Algebra.smul_def]⟩

theorem inclusion_mem_adjoin_of_mem_adjoin (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) {y : L.FormField}
    (hy : y ∈ Algebra.adjoin L.E (L.restrictSubalgebra A : Set L.FormField)) : L.incl y ∈ Algebra.adjoin g.Eb (A : Set K) := by
  let D : Subalgebra L.E L.FormField :=
    { carrier := {y | L.incl y ∈ Algebra.adjoin g.Eb (A : Set K)}
      mul_mem' := fun {a b} ha hb => by
        show L.incl (a * b) ∈ Algebra.adjoin g.Eb (A : Set K)
        rw [map_mul]; exact mul_mem ha hb
      add_mem' := fun {a b} ha hb => by
        show L.incl (a + b) ∈ Algebra.adjoin g.Eb (A : Set K)
        rw [map_add]; exact add_mem ha hb
      algebraMap_mem' := fun c => by
        show L.incl (algebraMap L.E L.FormField c) ∈ Algebra.adjoin g.Eb (A : Set K)
        rw [L.compat c]; exact Subalgebra.algebraMap_mem _ _ }
  exact (Algebra.adjoin_le (S := D) fun z hz => show L.incl z ∈ Algebra.adjoin g.Eb (A : Set K) from Algebra.subset_adjoin hz) hy

theorem mem_of_forall_inclusion_mem (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hL : IsChartDefinedOverForm L A) (T : Subalgebra g.Eb K)
    (hT : ∀ y ∈ L.restrictSubalgebra A, L.incl y ∈ T) : ∀ x ∈ A, x ∈ T := by
  intro x hx
  rw [hL] at hx
  exact (Algebra.adjoin_le (S := T.restrictScalars g.vE.integer) fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hz
    exact hT y hy) hx

theorem adjoin_restrictSubalgebra_fg (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hL : IsChartDefinedOverForm L A) :
    (Algebra.adjoin L.E (L.restrictSubalgebra A : Set L.FormField)).FG := by
  let Bs := Algebra.adjoin L.E (L.restrictSubalgebra A : Set L.FormField)
  obtain ⟨t, ht⟩ := hA.1
  have h1 : ∀ z : (t : Set K), ∃ (n : ℕ) (c : Fin n → g.Eb) (b : Fin n → Bs),
      (z : K) = ∑ i, algebraMap g.Eb K (c i) * L.incl (b i) := fun z =>
    exists_sum_of_mem_adjoin_image_inclusion L Bs (mem_of_forall_inclusion_mem L A hL (Algebra.adjoin g.Eb (L.incl '' (Bs : Set L.FormField)))
      (fun y hy => Algebra.subset_adjoin ⟨y, Algebra.subset_adjoin hy, rfl⟩) _
      (by rw [← ht]; exact Algebra.subset_adjoin z.2))
  choose n c b hb using h1
  let S : Set L.FormField := ⋃ z : (t : Set K), Set.range (fun i => (b z i : L.FormField))
  have hSf : S.Finite := Set.finite_iUnion fun z => Set.finite_range _
  have hSSubsetBs : S ⊆ Bs := fun y hy => by
    obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hy
    obtain ⟨i, rfl⟩ := hz
    exact (b z i).2
  let C := Algebra.adjoin L.E S
  let T := Algebra.adjoin g.Eb (L.incl '' (C : Set L.FormField))
  have hz : ∀ z ∈ (t : Set K), z ∈ T := fun z hz => by
    rw [show z = _ from hb ⟨z, hz⟩]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨⟨z, hz⟩, i, rfl⟩), rfl⟩)
  have hAT : ∀ x ∈ A, x ∈ T := by
    intro x hx
    rw [← ht] at hx
    exact (Algebra.adjoin_le (S := T.restrictScalars g.vE.integer) hz) hx
  have hBC : ∀ y ∈ Bs, y ∈ C := by
    intro y hy
    obtain ⟨k, c', w, hw⟩ := exists_sum_of_mem_adjoin_image_inclusion L C ((Algebra.adjoin_le (S := T) hAT) (inclusion_mem_adjoin_of_mem_adjoin L A hy))
    obtain ⟨m, e, a, he0, hind, ha, hc⟩ := exists_linearIndep_family_one_mem_span L k c'
    let z : Fin (m + 1) → L.FormField := fun j =>
      (∑ i, algebraMap L.E L.FormField ⟨a i j, ha i j⟩ * (w i : L.FormField)) - if j = 0 then y else 0
    have hi : ∀ j : Fin (m + 1), L.incl (if j = 0 then y else 0) = if j = 0 then L.incl y else 0 := fun j => by
      split_ifs <;> simp
    have hz1 : ∀ j, L.incl (z j) = (∑ i, algebraMap g.Eb K (a i j) * L.incl (w i)) - if j = 0 then L.incl y else 0 :=
      fun j => by
        simp only [z, map_sub, map_sum, map_mul, hi]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [L.compat]
    have hsum : ∑ j, algebraMap g.Eb K (e j) * L.incl (z j) = 0 := by
      simp only [hz1, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        he0, map_one, one_mul, Finset.mul_sum]
      rw [Finset.sum_comm, hw, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc i, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    have h0 := FormsOverSubfield.linearIndepOverFieldFormOverSubfield kk g g.E₀ K L (m + 1) e z hind hsum 0
    simp only [z, if_true, sub_eq_zero] at h0
    rw [← h0]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (w i).2
  refine ⟨hSf.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact le_antisymm (Algebra.adjoin_le hSSubsetBs) hBC

end Desingularization.SemistableReduction.LevelIdeals.AdjoinRestriction

namespace Desingularization.SemistableReduction.LevelIdeals

open Desingularization.SemistableReduction.LevelIdeals.AdjoinRestriction in
theorem smoothGenericFiberDescendsToLevel_of_smoothDescends (hD : SmoothDescendsAlongFieldExtension.{u}) : SmoothGenericFiberDescendsToLevel.{u} := by
  intro kk _ g K _ _ L A _ hA hL hS
  let Bs := Algebra.adjoin L.E (L.restrictSubalgebra A : Set L.FormField)
  let Bt := Algebra.adjoin g.Eb (A : Set K)
  have : Algebra.FiniteType L.E Bs := ⟨(Subalgebra.fg_top Bs).2 (adjoin_restrictSubalgebra_fg L A hA hL)⟩
  have : Algebra.Smooth g.Eb Bt := hS
  let ψ : Bs →+* Bt :=
    { toFun := fun y => ⟨L.incl y, inclusion_mem_adjoin_of_mem_adjoin L A y.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  let _ : Algebra Bs Bt := ψ.toAlgebra
  let iEB : Algebra L.E Bt := ((algebraMap g.Eb Bt).comp (algebraMap L.E g.Eb)).toAlgebra
  have t1 : @IsScalarTower L.E g.Eb Bt Algebra.toSMul Algebra.toSMul iEB.toSMul := IsScalarTower.of_algebraMap_eq' rfl
  have t2 : @IsScalarTower L.E Bs Bt Algebra.toSMul Algebra.toSMul iEB.toSMul :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun c => Subtype.ext (L.compat c).symm)
  have hpush : Algebra.IsPushout L.E Bs g.Eb Bt := by
    refine FaithfullyFlatEtaleDescent.isPushout_of_linearIndependent_decomposition (fun m d => LinearIndepOverLevelFieldOverSubfield L.toDiscreteSubfieldOver d) ?_ ?_ ?_
    · intro n c
      obtain ⟨m, e, a, -, hind, ha, hc⟩ := exists_linearIndep_family_one_mem_span L n c
      exact ⟨m + 1, e, fun i j => ⟨a i j, ha i j⟩, hind, fun i => by rw [hc i]; rfl⟩
    · intro x
      obtain ⟨n, c, b, hb⟩ := exists_sum_of_mem_adjoin_image_inclusion L Bs (Algebra.adjoin_le (S := Algebra.adjoin g.Eb (L.incl '' (Bs : Set L.FormField)))
        (mem_of_forall_inclusion_mem L A hL _ fun y hy => Algebra.subset_adjoin ⟨y, Algebra.subset_adjoin hy, rfl⟩) x.2)
      exact ⟨n, c, b, Subtype.ext (hb.trans (by rw [AddSubmonoidClass.coe_finsetSum]; rfl))⟩
    · intro m d b hd h j
      have h' := congrArg Subtype.val h
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at h'
      exact Subtype.ext (FormsOverSubfield.linearIndepOverFieldFormOverSubfield kk g g.E₀ K L m d (fun j => (b j : L.FormField)) hd h' j)
  have : Algebra.IsPushout L.E g.Eb Bs Bt := hpush.symm
  let e : g.Eb ⊗[L.E] Bs ≃ₐ[g.Eb] Bt := Algebra.IsPushout.equiv L.E g.Eb Bs Bt
  have : Algebra.Smooth g.Eb (g.Eb ⊗[L.E] Bs) := Algebra.Smooth.of_equiv e.symm
  exact hD L.E g.Eb Bs this

end Desingularization.SemistableReduction.LevelIdeals
