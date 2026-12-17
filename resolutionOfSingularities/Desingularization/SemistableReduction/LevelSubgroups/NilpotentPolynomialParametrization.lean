import Desingularization.SemistableReduction.LevelSubgroups.EntrywiseBaseChange
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {M : ℕ}

open scoped IsMulCommutative in
theorem exists_injective_polynomial_param_of_pow_eq_zero [NeZero M] (S : Set (Matrix (Fin M) (Fin M) κ))
    (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (hS : ∀ x ∈ S, IsOfLevel 1 x ∧ x ^ p = 0) :
    ∃ (N : ℕ) (Pent : Matrix (Fin M) (Fin M) (MvPolynomial (Fin N) κ)),
      ∀ (B : Type u) [CommRing B] [Algebra κ B],
        (∀ t t' : Fin N → B, Pent.map (aeval (t + t')) = Pent.map (aeval t) * Pent.map (aeval t')) ∧
        (∀ t t' : Fin N → B, Pent.map (aeval t) = Pent.map (aeval t') → t = t') ∧
        ∀ (n : ℕ) (β : Fin n → B) (w : Fin n → Matrix (Fin M) (Fin M) κ),
          (∀ j, w j ∈ Algebra.adjoin κ S ∧ IsOfLevel 1 (w j)) →
          ∃ t : Fin N → B, Pent.map (aeval t) = 1 + ∑ j, β j • (w j).map (algebraMap κ B) := by
  classical
  have hS' : ∀ x ∈ S, IsOfLevel 0 x ∧ ∃ c : κ, (∀ a, x a a = c) ∧ x ^ p = c ^ p • 1 := fun x hx =>
    ⟨(hS x hx).1.of_le (by omega), 0, fun a => (hS x hx).1 a a (by omega),
      by rw [(hS x hx).2, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]⟩
  have hpz : ∀ x ∈ Algebra.adjoin κ S, IsOfLevel 1 x → x ^ p = 0 := by
    intro x hx h1
    obtain ⟨-, c, hc, hcp⟩ := isOfLevel_zero_pow_char_of_mem_adjoin S hSc hS' hx
    have a0 : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
    have : c = 0 := by rw [← hc a0]; exact h1 a0 a0 (by omega)
    rw [hcp, this, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul]
  choose d bA hbA hex hind using fun k => exists_adapted_basis_of_level (Subalgebra.toSubmodule (Algebra.adjoin κ S)) k
  let Ix := Σ k : Fin M, Fin (d k)
  let σ := Fintype.equivFin Ix
  let expPoly : Ix → Matrix (Fin M) (Fin M) (MvPolynomial (Fin (Fintype.card Ix)) κ) := fun i =>
    ∑ n ∈ Finset.range p, (((n.factorial : κ))⁻¹ • (X (σ i) : MvPolynomial (Fin (Fintype.card Ix)) κ) ^ n) •
      ((bA i.1 i.2) ^ n).map (C : κ →+* MvPolynomial (Fin (Fintype.card Ix)) κ)
  let PentM := (Finset.univ.toList.map expPoly).prod
  refine ⟨Fintype.card Ix, PentM, ?_⟩
  intro B _ _
  let ιB : Matrix (Fin M) (Fin M) κ →ₐ[κ] Matrix (Fin M) (Fin M) B := (Algebra.ofId κ B).mapMatrix
  have hιB : ∀ y, ιB y = y.map (algebraMap κ B) := fun y => rfl
  have hcommB : ∀ x ∈ ιB '' S, ∀ y ∈ ιB '' S, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [← map_mul, ← map_mul, hSc x hx y hy]
  have : IsMulCommutative (Algebra.adjoin B (ιB '' S)) := Algebra.isMulCommutative_adjoin B (by intro x hx y hy _; exact hcommB x hx y hy)
  set RB := Algebra.adjoin B (ιB '' S) with hRB
  have hιA : ∀ a ∈ Algebra.adjoin κ S, ιB a ∈ RB := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply κ B]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  let gen : ℕ → Set RB := fun k => {y | ∃ a ∈ Algebra.adjoin κ S, IsOfLevel k a ∧ (y : Matrix (Fin M) (Fin M) B) = ιB a}
  let LB : ℕ → Submodule B RB := fun k => Submodule.span B (gen k)
  let bB : ∀ k : Fin M, Fin (d k) → RB := fun k j => ⟨ιB (bA k j), hιA _ (hbA k j).1⟩
  have hmulgen : ∀ i j (y y' : RB), y ∈ gen i → y' ∈ gen j → y * y' ∈ LB (i + j) := by
    rintro i j y y' ⟨a, ha, hai, hy⟩ ⟨a', ha', hai', hy'⟩
    refine Submodule.subset_span ⟨a * a', Subalgebra.mul_mem _ ha ha', hai.mul hai', ?_⟩
    rw [map_mul, ← hy, ← hy']; rfl
  have hmul : ∀ i j (x y : RB), x ∈ LB i → y ∈ LB j → x * y ∈ LB (i + j) := by
    intro i j x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy => exact hmulgen i j x y hx hy
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
      | smul r y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
    | smul r x _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1
  have hgen1 : (1 : RB) ∈ gen 0 := ⟨1, Subalgebra.one_mem _, one_isOfLevel_zero, by rw [map_one]; rfl⟩
  have htop' : ∀ y : RB, y ∈ LB 0 := by
    intro y
    obtain ⟨y, hy⟩ := y
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      exact Submodule.subset_span ⟨s, Algebra.subset_adjoin hs, (hS s hs).1.of_le (by omega), rfl⟩
    | algebraMap r =>
      have : (⟨algebraMap B _ r, Subalgebra.algebraMap_mem _ r⟩ : RB) = r • (1 : RB) := by
        apply Subtype.ext; simp [Algebra.algebraMap_eq_smul_one]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hgen1)
    | add x y hx hy h1 h2 =>
      exact Submodule.add_mem _ h1 h2
    | mul x y hx hy h1 h2 =>
      exact hmul 0 0 ⟨x, hx⟩ ⟨y, hy⟩ h1 h2
  have htop : LB 0 = ⊤ := eq_top_iff.mpr fun y _ => htop' y
  have hdec : IsAdaptedNilpotentFiltration (B := B) (R := RB) p LB M (fun k => Fin (d k)) bB := by
    refine ⟨htop, fun k => Submodule.span_mono ?_, hmul, ?_, ?_, ?_, ?_, ?_⟩
    · rintro y ⟨a, ha, hak, hy⟩; exact ⟨a, ha, hak.of_le (by omega), hy⟩
    · refine Submodule.span_eq_bot.mpr ?_
      rintro y ⟨a, ha, haM, hy⟩
      apply Subtype.ext
      rw [hy, haM.eq_zero_of_le le_rfl, map_zero]; rfl
    · intro k j; exact Submodule.subset_span ⟨bA k j, (hbA k j).1, (hbA k j).2, rfl⟩
    · intro k j
      apply Subtype.ext
      show (ιB (bA k j)) ^ p = 0
      rw [← map_pow, hpz _ (hbA k j).1 ((hbA k j).2.of_le (by omega)), map_zero]
    · intro k x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, hak, hya⟩ := hy
        obtain ⟨c₀, hc₀A, hc₀⟩ := hex k a ha hak
        refine ⟨fun j => algebraMap κ B (c₀ j), Submodule.subset_span ⟨a - ∑ j, c₀ j • bA k j, hc₀A, hc₀, ?_⟩⟩
        rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, hya, map_sub, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [SetLike.val_smul, map_smul, algebraMap_smul]
      | zero =>
        refine ⟨0, ?_⟩
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
        exact Submodule.zero_mem _
      | add y z _ _ hy hz =>
        obtain ⟨c, hc⟩ := hy
        obtain ⟨c', hc'⟩ := hz
        refine ⟨c + c', ?_⟩
        have := Submodule.add_mem _ hc hc'
        convert this using 1
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      | smul r y _ hy =>
        obtain ⟨c, hc⟩ := hy
        refine ⟨r • c, ?_⟩
        have := Submodule.smul_mem _ r hc
        convert this using 1
        simp only [Pi.smul_apply, smul_sub, Finset.smul_sum, smul_smul, smul_eq_mul]
    · intro k c hc
      obtain ⟨Pr, hPr1, hPr0⟩ := exists_linearMap_single_of_independent_mod (levelSubmodule ((k : ℕ) + 2)) (bA k) (fun c hc => hind k c hc)
      let bcH : Matrix (Fin M) (Fin M) B →+ (Fin (d k) → B) :=
        { toFun := baseChangeEntrywise Pr, map_zero' := by funext j; simp [baseChangeEntrywise], map_add' := baseChangeEntrywise_add Pr }
      have hkill : ∀ y ∈ LB ((k : ℕ) + 2), bcH (y : Matrix (Fin M) (Fin M) B) = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨a, _, hak, hya⟩ := hy
          show baseChangeEntrywise Pr _ = 0
          rw [hya, hιB, baseChangeEntrywise_map_algebraMap, hPr0 a hak]; funext j; simp
        | zero => exact bcH.map_zero
        | add y z _ _ hy hz => rw [AddMemClass.coe_add, map_add, hy, hz, add_zero]
        | smul r y _ hy => show baseChangeEntrywise Pr _ = 0; rw [SetLike.val_smul, baseChangeEntrywise_smul]; exact (congrArg _ hy).trans (smul_zero r)
      have h1 := hkill _ hc
      rw [AddSubmonoidClass.coe_finsetSum, map_sum] at h1
      funext j
      have h2 := congrFun h1 j
      rw [Finset.sum_apply] at h2
      rw [← h2, Finset.sum_eq_single j]
      · show c j = baseChangeEntrywise Pr _ j
        rw [SetLike.val_smul, baseChangeEntrywise_smul]
        show c j = c j • baseChangeEntrywise Pr (ιB (bA k j)) j
        rw [hιB, baseChangeEntrywise_map_algebraMap, hPr1]; simp
      · intro j' _ hj'
        show baseChangeEntrywise Pr _ j = 0
        rw [SetLike.val_smul, baseChangeEntrywise_smul]
        show c j' • baseChangeEntrywise Pr (ιB (bA k j')) j = 0
        rw [hιB, baseChangeEntrywise_map_algebraMap, hPr1]; simp [Pi.single_apply, Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ j) h
  have hPm : ∀ t : Fin (Fintype.card Ix) → B,
      PentM.map (aeval t) = ((prodTruncatedExp p κ bB (t ∘ σ) : RB) : Matrix (Fin M) (Fin M) B) := by
    intro t
    have e1 : ∀ i : Ix, (expPoly i).map (aeval t) =
        ∑ n ∈ Finset.range p, ((((n.factorial : κ))⁻¹ • t (σ i) ^ n) : B) • ιB ((bA i.1 i.2) ^ n) := by
      intro i; ext a l
      simp only [expPoly, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul,
        map_mul, map_smul, map_pow, aeval_X, aeval_C, hιB]
    have e2 : ∀ i : Ix, ((truncatedExp p (κ := κ) (algebraMap B RB (t (σ i)) * bB i.1 i.2) : RB) :
        Matrix (Fin M) (Fin M) B) =
        ∑ n ∈ Finset.range p, ((((n.factorial : κ))⁻¹ • t (σ i) ^ n) : B) • ιB ((bA i.1 i.2) ^ n) := by
      intro i
      unfold truncatedExp
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← algebraMap_smul B, SetLike.val_smul, SubmonoidClass.coe_pow, MulMemClass.coe_mul,
        Subalgebra.coe_algebraMap, (Algebra.commute_algebraMap_left _ _).mul_pow, ← map_pow,
        ← Algebra.smul_def, smul_smul, Algebra.smul_def (((n.factorial : κ))⁻¹) (t (σ i) ^ n), map_pow]
    have hl : PentM.map (aeval t) = (Finset.univ.toList.map ((fun A => A.map (aeval t)) ∘ expPoly)).prod := by
      rw [show PentM.map (aeval t) = (aeval t).mapMatrix PentM from rfl, map_list_prod, List.map_map]; rfl
    rw [hl, prodTruncatedExp, ← Finset.prod_map_toList (s := Finset.univ)
      (f := fun i : Ix => truncatedExp p (κ := κ) (algebraMap B RB ((t ∘ σ) i) * bB i.1 i.2)), ← Subalgebra.val_apply, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Subalgebra.val_apply]
    rw [e1, e2]
  refine ⟨fun t t' => ?_, fun t t' h => ?_, fun n β w hw => ?_⟩
  · rw [hPm, hPm, hPm, show (t + t') ∘ σ = t ∘ σ + t' ∘ σ from rfl, prodTruncatedExp_add hdec]; rfl
  · rw [hPm, hPm] at h
    have h1 := prodTruncatedExp_injective (κ := κ) hdec (Subtype.ext h)
    funext i
    have := congrFun h1 (σ.symm i)
    simpa using this
  · let x : RB := 1 + ∑ j, β j • (⟨ιB (w j), hιA _ (hw j).1⟩ : RB)
    have hx : x - 1 ∈ LB 1 := by
      simp only [x, add_sub_cancel_left]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨w j, (hw j).1, (hw j).2, rfl⟩)
    obtain ⟨t', ht'⟩ := exists_prodTruncatedExp_eq_one_add (κ := κ) hdec _ hx
    refine ⟨t' ∘ σ.symm, ?_⟩
    rw [hPm]
    have : (t' ∘ σ.symm) ∘ σ = t' := by funext i; simp
    rw [this, ht', add_sub_cancel]
    simp only [x, AddMemClass.coe_add, OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hιB]

end Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
