import Desingularization.SemistableReduction.SncBlowups.SncOffLocus
import Desingularization.SemistableReduction.SncBlowups.ClosureIdealProducts
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyPrincipalIdeals
import Desingularization.SemistableReduction.SncBlowups.BoundaryIdealCut
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControl
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private lemma spanIn_eq_coe_span' (R : Subalgebra k K) (S : Set K) :
    LogRegularModels.spanIn R S = ((Submodule.span R S : Submodule R K) : Set K) := by
  rw [LogRegularModels.spanIn]

private lemma subset_spanIn' {R : Subalgebra k K} {S : Set K} : S ⊆ LogRegularModels.spanIn R S := by
  rw [spanIn_eq_coe_span']
  exact Submodule.subset_span

private lemma spanIn_subset_of_subset' {R : Subalgebra k K} {S T : Set K} (h : S ⊆ LogRegularModels.spanIn R T) :
    LogRegularModels.spanIn R S ⊆ LogRegularModels.spanIn R T := by
  rw [spanIn_eq_coe_span'] at h ⊢
  rw [spanIn_eq_coe_span']
  exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h)

private lemma mul_mem_spanIn' {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R)
    (hx : x ∈ LogRegularModels.spanIn R S) : a * x ∈ LogRegularModels.spanIn R S := by
  rw [spanIn_eq_coe_span'] at hx ⊢
  have h := (Submodule.span R S).smul_mem (⟨a, ha⟩ : R) hx
  simpa [Subalgebra.smul_def] using h

private lemma mem_spanIn_singleton' {R : Subalgebra k K} {g x : K} :
    x ∈ LogRegularModels.spanIn R {g} ↔ ∃ a ∈ R, x = a * g := by
  rw [spanIn_eq_coe_span', SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by simp [Subalgebra.smul_def]⟩

private lemma spanIn_singleton_one' (R : Subalgebra k K) : LogRegularModels.spanIn R {1} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton']
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hx
    exact ⟨x, hx, by ring⟩

private lemma mul_mem_spanIn_singleton' {R : Subalgebra k K} {p q a b : K} (ha : a ∈ LogRegularModels.spanIn R {p})
    (hb : b ∈ LogRegularModels.spanIn R {q}) : a * b ∈ LogRegularModels.spanIn R {p * q} := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton'.mp ha
  obtain ⟨s, hs, rfl⟩ := mem_spanIn_singleton'.mp hb
  exact mem_spanIn_singleton'.mpr ⟨r * s, R.mul_mem hr hs, by ring⟩

private lemma mulIdeal_spanIn_singleton' {R : Subalgebra k K} {p q : K} :
    LogRegularModels.spanIn R {f | ∃ a ∈ LogRegularModels.spanIn R {p}, ∃ b ∈ LogRegularModels.spanIn R {q}, f = a * b} =
      LogRegularModels.spanIn R {p * q} := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset'
    rintro f ⟨a, ha, b, hb, rfl⟩
    exact mul_mem_spanIn_singleton' ha hb
  · apply spanIn_subset_of_subset'
    rintro f rfl
    exact subset_spanIn' ⟨p, subset_spanIn' rfl, q, subset_spanIn' rfl, rfl⟩

private lemma span_pow_le_span_singleton' {R : Subalgebra k K} {T : Set K} {m : K}
    (h : T ⊆ LogRegularModels.spanIn R {m}) (n : ℕ) :
    (Submodule.span R T : Submodule R K) ^ n ≤ Submodule.span R {m ^ n} := by
  induction n with
  | zero => simp [Submodule.one_eq_span]
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hx' : x ∈ LogRegularModels.spanIn R {m ^ n} := by
      rw [spanIn_eq_coe_span']
      exact ih hx
    have hy' : y ∈ LogRegularModels.spanIn R {m} := by
      have hT : Submodule.span R T ≤ Submodule.span R {m} := by
        apply Submodule.span_le.mpr
        rw [← spanIn_eq_coe_span']
        exact h
      rw [spanIn_eq_coe_span']
      exact hT hy
    have hxy := mul_mem_spanIn_singleton' hx' hy'
    rw [← pow_succ, spanIn_eq_coe_span'] at hxy
    exact hxy

private lemma coherent_at' (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k)
    {W : LogRegularModels.Model k K} (hW : LogRegularModels.IsNormalVariety W)
    {J : LogRegularModels.IdealSheaf k K} (hJ : LogRegularModels.IsCoherentIdeal W J)
    {R ξ : Subalgebra k K} (hR : R ∈ W) (hξ : ξ ∈ W) (hle : R ≤ ξ) :
    J R ⊆ R ∧ J ξ = LogRegularModels.spanIn ξ (J R) := by
  obtain ⟨B, hBc, hRB, hBW⟩ := hV.pt hW hR
  have hBR : B ≤ R := ((hB.spec_iff).mp hRB).2.1
  have hξB : ξ ∈ LogRegularModels.spec B := hV.chart_mem hW hBW hξ (le_trans hBR hle)
  obtain ⟨S, -, hSB, -, hS⟩ := hJ B hBc hBW
  refine ⟨?_, ?_⟩
  · rw [hS R hRB, ← spanIn_singleton_one' R]
    apply spanIn_subset_of_subset'
    intro x hx
    rw [spanIn_singleton_one']
    exact hBR (hSB hx)
  · rw [hS ξ hξB, hS R hRB, BoundaryStrataProperties.spanIn_spanIn_of_le hle]

theorem isPrincipalAt_strictStep_prod {R : Subalgebra k K} : ∀ l : List (Subalgebra k K), (∀ ξ ∈ l, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) R) →
    Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨1, ?_⟩
    show oneIdeal R = _
    rw [spanIn_singleton_one', oneIdeal]
  | cons ξ l ih =>
    intro h
    obtain ⟨g₁, hg₁⟩ := h ξ List.mem_cons_self
    obtain ⟨g₂, hg₂⟩ := ih (fun ξ' hξ' => h ξ' (List.mem_cons_of_mem _ hξ'))
    refine ⟨g₁ * g₂, ?_⟩
    show mulIdeal (closureIdeal ξ) (ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R = _
    rw [mulIdeal, hg₁, hg₂, mulIdeal_spanIn_singleton']

theorem isPrincipalAt_closureIdeal_of_not_le {R ξ : Subalgebra k K} (h : ¬ R ≤ ξ) : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) R := by
  refine ⟨1, ?_⟩
  rw [spanIn_singleton_one', closureIdeal]
  ext f
  simp [h]

theorem list_exists_uniform_bound {α : Type*} (P : α → ℕ → Prop) (l : List α) (h : ∀ a ∈ l, ∃ m, ∀ m' ≥ m, P a m') :
    ∃ N, ∀ a ∈ l, ∀ m' ≥ N, P a m' := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨m, hm⟩ := h a List.mem_cons_self
    obtain ⟨N, hN⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨max m N, fun b hb m' hm' => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hm m' (le_of_max_le_left hm')
    · exact hN b hb m' (le_of_max_le_right hm')

theorem exists_finset_strictStep_eq_prod {R : Subalgebra k K} {r : ℕ} (e : Fin r → K) (Z : Fin r → Subalgebra k K)
    (hZinj : Function.Injective Z) (hcl : ∀ i, Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (Z i) R = _root_.Desingularization.LogRegularModels.spanIn R {e i}) :
    ∀ l : List (Subalgebra k K), l.Nodup → ∃ s : Finset (Fin r), (∀ i, i ∈ s ↔ Z i ∈ l) ∧
      Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l R ⊆ _root_.Desingularization.LogRegularModels.spanIn R {∏ i ∈ s, e i} := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨∅, by simp, ?_⟩
    show oneIdeal R ⊆ _
    rw [Finset.prod_empty, spanIn_singleton_one', oneIdeal]
  | cons ξ l ih =>
    intro hnd
    obtain ⟨hξl, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨s, hs, hsub⟩ := ih hnd'
    show ∃ s : Finset (Fin r), (∀ i, i ∈ s ↔ Z i ∈ ξ :: l) ∧
      mulIdeal (closureIdeal ξ) (ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) R ⊆ _
    by_cases hj : ∃ j, Z j = ξ
    · obtain ⟨j, rfl⟩ := hj
      have hjs : j ∉ s := fun hj => hξl ((hs j).mp hj)
      refine ⟨insert j s, fun i => ?_, ?_⟩
      · rw [Finset.mem_insert, hs i, List.mem_cons]
        constructor
        · rintro (rfl | hi)
          · exact Or.inl rfl
          · exact Or.inr hi
        · rintro (hi | hi)
          · exact Or.inl (hZinj hi)
          · exact Or.inr hi
      · rw [Finset.prod_insert hjs, mulIdeal, hcl j]
        apply spanIn_subset_of_subset'
        rintro f ⟨a, ha, b, hb, rfl⟩
        exact mul_mem_spanIn_singleton' ha (hsub hb)
    · simp only [not_exists] at hj
      refine ⟨s, fun i => ?_, ?_⟩
      · rw [hs i, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (hi | hi)
          · exact absurd hi (hj i)
          · exact hi
      · rw [mulIdeal]
        apply spanIn_subset_of_subset'
        rintro f ⟨a, ha, b, hb, rfl⟩
        exact mul_mem_spanIn' (ExistsBlowupSncAtNextStratum.closureIdeal_subset ξ R ha) (hsub hb)
end

section
variable {k : Type u} [Field k]

theorem exists_pow_mem_of_stratum_rank_one (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) (A : Desingularization.SemistableReduction.Cubes.LocalizedFrame k) {φ : _root_.Desingularization.LogRegularModels.IdealSheaf k A.K}
    {ξ : Subalgebra k A.K} (hξ : Desingularization.SemistableReduction.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ 1) :
    ∃ m : ℕ, ∀ m' ≥ m, ∀ f ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ, f ^ m' ∈ _root_.Desingularization.LogRegularModels.spanIn ξ (A.F.π ξ) := by
  obtain ⟨hξA, -, C, hsnc, hc, hr⟩ := hξ
  have hE := BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hξA
  obtain ⟨he, -, -, hnu, hrad⟩ := hS.mem C hE hsnc
  have hr1 : ∀ i j : Fin C.r, i = j := fun i j => Fin.ext (by omega)
  have i₀ : Fin C.r := ⟨0, by omega⟩
  haveI : Subsingleton (Fin C.r) := ⟨hr1⟩
  have hg : (∏ i, (C.e i : A.K)) = C.e i₀ := Fintype.prod_subsingleton _ i₀
  have hgξ : (∏ i, (C.e i : A.K)) ∈ ξ := by
    rw [hg]
    exact (he i₀).1
  have hmem : (∏ i, (C.e i : A.K)) ∈ LogRegularModels.radical ξ (A.F.π ξ) := by
    rw [hrad]
    simp only [LogRegularModels.radical, Set.mem_ofPred_eq]
    exact ⟨hgξ, 1, by rw [pow_one]; exact subset_spanIn' rfl⟩
  simp only [LogRegularModels.radical, Set.mem_ofPred_eq] at hmem
  obtain ⟨-, n, hn⟩ := hmem
  refine ⟨n, fun m' hm' f hf => ?_⟩
  rw [hnu] at hf
  have hfg : f ∈ LogRegularModels.spanIn ξ {∏ i, (C.e i : A.K)} := by
    refine spanIn_subset_of_subset' ?_ hf
    rintro x (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · apply subset_spanIn'
      rw [Set.mem_singleton_iff, hg, hr1 i i₀]
    · exact absurd l.2 (by omega)
  obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton'.mp hfg
  have hsplit : (a * ∏ i, (C.e i : A.K)) ^ m' =
      (a ^ m' * (∏ i, (C.e i : A.K)) ^ (m' - n)) * (∏ i, (C.e i : A.K)) ^ n := by
    rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hm']
  rw [hsplit]
  exact mul_mem_spanIn' (ξ.mul_mem (ξ.pow_mem ha _) (ξ.pow_mem hgξ _)) hn

theorem exists_pow_mem_of_principal (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) (A : Desingularization.SemistableReduction.Cubes.LocalizedFrame k) {φ : _root_.Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hφ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (hpr : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt A.F.π R) (l : List (Subalgebra k A.K)) (hnd : l.Nodup)
    (hl : ∀ ξ, Desingularization.SemistableReduction.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ 1 → ξ ∈ l) (N : ℕ)
    (hN : ∀ ξ ∈ l, ∀ f ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ, f ^ N ∈ _root_.Desingularization.LogRegularModels.spanIn ξ (A.F.π ξ)) :
    Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) N R ⊆ A.F.π R := by
  classical
  obtain ⟨C, hC⟩ := hsncφ R hR h1
  have hsnc : IsSncLogCoord C := hC
  obtain ⟨Z, hZspec, hZcl, hZunit, hZgen⟩ :=
    BoundaryStrataProperties.exists_isGenericPointOfStratum_one_faces hB hV hI hS A hφ hsncφ hR h1 C hsnc
  have hW : LogRegularModels.IsNormalVariety A.space := A.F.var
  have hRle : ∀ i, R ≤ Z i := fun i => ((hV.gen hW hR).mp (hZspec i)).2
  have heR : ∀ i, (C.e i : A.K) ∈ R := fun i =>
    ExistsBlowupSncAtNextStratum.closureIdeal_subset (Z i) R (by rw [hZcl i]; exact subset_spanIn' rfl)
  have heNU : ∀ i, (C.e i : A.K) ∈ LogRegularModels.nonUnits (Z i) := by
    intro i
    have hi : (C.e i : A.K) ∈ closureIdeal (Z i) R := by
      rw [hZcl i]
      exact subset_spanIn' rfl
    simp only [closureIdeal, Set.mem_ofPred_eq] at hi
    exact hi.2 (hRle i)
  have hZinj : Function.Injective Z := by
    intro i j hij
    by_contra hne
    have hu := hZunit i j (Ne.symm hne)
    have hj := heNU j
    rw [← hij] at hj
    simp only [LogRegularModels.nonUnits, Set.mem_ofPred_eq] at hj
    exact hj.2 hu
  obtain ⟨s, hs, hsub⟩ :=
    exists_finset_strictStep_eq_prod (R := R) (fun i => (C.e i : A.K)) Z hZinj hZcl l hnd
  have hsU : s = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true]
    exact (hs i).mpr (hl _ (hZgen i))
  subst hsU
  obtain ⟨g, hg⟩ := hpr
  have hπR : A.F.π R ⊆ R := (coherent_at' hB hV hW A.F.idl hR hR le_rfl).1
  have hgR : g ∈ R := hπR (by rw [hg]; exact subset_spanIn' rfl)
  have hg0 : g ≠ 0 :=
    NormalizedBlowupProperties.generator_ne_zero_of_eq_spanIn_singleton hV hI hW A.F.idl hR hg
  have hE := BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hR
  have hrad : A.F.π R ⊆ LogRegularModels.radical R {g} := by
    intro x hx
    simp only [LogRegularModels.radical, Set.mem_ofPred_eq]
    refine ⟨hπR hx, 1, ?_⟩
    rw [pow_one, ← hg]
    exact hx
  obtain ⟨a, ha⟩ := hS.mono C hE hsnc g hgR hg0 hrad
  simp only [LogRegularModels.IsUnitIn] at ha
  obtain ⟨huR, -, huinv⟩ := ha
  set P : A.K := ∏ i, (C.e i : A.K) ^ a i with hP
  have he0 : ∀ i, (C.e i : A.K) ≠ 0 := fun i => (C.e i).ne_zero
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (he0 i))
  have hgP : g = g / P * P := by field_simp
  have hπZ : ∀ i, A.F.π (Z i) = LogRegularModels.spanIn (Z i) {g} := fun i => by
    rw [(coherent_at' hB hV hW A.F.idl hR (hZgen i).1 (hRle i)).2, hg,
      BoundaryStrataProperties.spanIn_spanIn_of_le (hRle i)]
  have hale : ∀ i, a i ≤ N := by
    intro i
    by_contra hlt
    rw [not_le] at hlt
    have hcg : (C.e i : A.K) ^ N ∈ LogRegularModels.spanIn (Z i) {g} := by
      have h := hN (Z i) (hl _ (hZgen i)) _ (heNU i)
      rwa [hπZ i, BoundaryStrataProperties.spanIn_spanIn_of_le le_rfl] at h
    obtain ⟨c, hc, hceq⟩ := mem_spanIn_singleton'.mp hcg
    set Q : A.K := ∏ j ∈ Finset.univ.erase i, (C.e j : A.K) ^ a j with hQ
    have hPQ : P = (C.e i : A.K) ^ a i * Q := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    obtain ⟨d, hd⟩ : ∃ d, a i = N + d + 1 := ⟨a i - N - 1, by omega⟩
    have hone : (C.e i : A.K) * (c * (g / P) * (C.e i : A.K) ^ d * Q) = 1 := by
      have h2 : (C.e i : A.K) ^ N * 1 =
          (C.e i : A.K) ^ N * ((C.e i : A.K) * (c * (g / P) * (C.e i : A.K) ^ d * Q)) := by
        calc (C.e i : A.K) ^ N * 1 = c * g := by rw [mul_one, hceq]
          _ = c * (g / P * P) := by rw [← hgP]
          _ = _ := by rw [hPQ, hd]; ring
      exact (mul_left_cancel₀ (pow_ne_zero _ (he0 i)) h2).symm
    have hQR : Q ∈ R := Subalgebra.prod_mem R (fun j _ => R.pow_mem (heR j) _)
    have hinv : (C.e i : A.K)⁻¹ ∈ Z i := by
      rw [inv_eq_of_mul_eq_one_right hone]
      have hgPR : g / P ∈ R := huR
      exact (Z i).mul_mem ((Z i).mul_mem ((Z i).mul_mem hc (hRle i hgPR))
        ((Z i).pow_mem (hRle i (heR i)) _)) (hRle i hQR)
    have hnu := heNU i
    simp only [LogRegularModels.nonUnits, LogRegularModels.IsUnitIn, Set.mem_ofPred_eq] at hnu
    exact hnu.2 ⟨hnu.1, he0 i, hinv⟩
  have hkey : (∏ i, (C.e i : A.K)) ^ N ∈ LogRegularModels.spanIn R {g} := by
    refine mem_spanIn_singleton'.mpr ⟨(g / P)⁻¹ * ∏ i, (C.e i : A.K) ^ (N - a i),
      R.mul_mem huinv (Subalgebra.prod_mem R (fun j _ => R.pow_mem (heR j) _)), ?_⟩
    have hsplit : (∏ i, (C.e i : A.K)) ^ N = P * ∏ i, (C.e i : A.K) ^ (N - a i) := by
      rw [← Finset.prod_pow, hP, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← pow_add, Nat.add_sub_cancel' (hale i)]
    rw [hsplit, inv_div]
    field_simp
  rw [powIdeal]
  intro x hx
  have hx' := span_pow_le_span_singleton' hsub N hx
  have hx'' : x ∈ LogRegularModels.spanIn R {(∏ i, (C.e i : A.K)) ^ N} := by
    rw [spanIn_eq_coe_span']
    exact hx'
  rw [hg]
  exact spanIn_subset_of_subset' (by rintro y rfl; exact hkey) hx''
end
end Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControl
