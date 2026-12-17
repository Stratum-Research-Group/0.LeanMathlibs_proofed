import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.LocusConditions
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.MonomialHullPresentation
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem fw_one {R : Subalgebra k K} {U : Set K} {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R U) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ ∀ R'' : Subalgebra k K, T ⊆ R'' →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn R'' U := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx
  obtain ⟨f, t, htU, -, rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.1 hx
  refine ⟨(fun a => ((f a : R) : K)) '' (t : Set K), t.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    exact (f a).2
  · intro R'' hT
    rw [SetLike.mem_coe]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hmem : ((f a : R) : K) ∈ R'' := hT ⟨a, ha, rfl⟩
    have hfa : f a • a = (⟨_, hmem⟩ : R'') • a := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [hfa]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (htU ha))

private theorem fw_subset {R : Subalgebra k K} {S U : Set K} (hS : S.Finite)
    (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R U) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ ∀ R'' : Subalgebra k K, T ⊆ R'' →
      S ⊆ _root_.Desingularization.LogRegularModels.spanIn R'' U := by
  classical
  obtain ⟨s, rfl⟩ := hS.exists_finset_coe
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Set.finite_empty, Set.empty_subset _, fun _ _ => by simp⟩
  | insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at h
    obtain ⟨T₁, hT₁f, hT₁R, hT₁⟩ := fw_one h.1
    obtain ⟨T₂, hT₂f, hT₂R, hT₂⟩ := ih (Finset.finite_toSet s) h.2
    refine ⟨T₁ ∪ T₂, hT₁f.union hT₂f, Set.union_subset hT₁R hT₂R, fun R'' hT => ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨hT₁ R'' (Set.subset_union_left.trans hT), hT₂ R'' (Set.subset_union_right.trans hT)⟩

private theorem fw_span_le {R : Subalgebra k K} {S U : Set K}
    (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R U) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R U := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at h ⊢
  exact Submodule.span_le.2 h

private theorem fw_span_eq {R : Subalgebra k K} {S U : Set K} (hS : S.Finite) (hU : U.Finite)
    (h : _root_.Desingularization.LogRegularModels.spanIn R S = _root_.Desingularization.LogRegularModels.spanIn R U) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ ∀ R'' : Subalgebra k K, T ⊆ R'' →
      _root_.Desingularization.LogRegularModels.spanIn R'' S = _root_.Desingularization.LogRegularModels.spanIn R'' U := by
  have hSU : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R U := by
    rw [← h]
    exact Submodule.subset_span
  have hUS : U ⊆ _root_.Desingularization.LogRegularModels.spanIn R S := by
    rw [h]
    exact Submodule.subset_span
  obtain ⟨T₁, hT₁f, hT₁R, hT₁⟩ := fw_subset hS hSU
  obtain ⟨T₂, hT₂f, hT₂R, hT₂⟩ := fw_subset hU hUS
  refine ⟨T₁ ∪ T₂, hT₁f.union hT₂f, Set.union_subset hT₁R hT₂R, fun R'' hT => ?_⟩
  exact (fw_span_le (hT₁ R'' (Set.subset_union_left.trans hT))).antisymm
    (fw_span_le (hT₂ R'' (Set.subset_union_right.trans hT)))

theorem mem_spanIn_singleton {R : Subalgebra k K} {g x : K} : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ c ∈ R, x = c * g := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, Subalgebra.smul_def a g⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, Subalgebra.smul_def _ g⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  unfold _root_.Desingularization.LogRegularModels.spec at h
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inl hx)

theorem spanIn_eq_singleton_finite_witness {R : Subalgebra k K} {S : Set K} {g : K} (hS : S.Finite)
    (h : _root_.Desingularization.LogRegularModels.spanIn R S = _root_.Desingularization.LogRegularModels.spanIn R {g}) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ ∀ R'' : Subalgebra k K, T ⊆ R'' → _root_.Desingularization.LogRegularModels.spanIn R'' S = _root_.Desingularization.LogRegularModels.spanIn R'' {g} := by
  exact fw_span_eq hS (Set.finite_singleton g) h

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

private theorem fw_finite_sub {R : Subalgebra k K} {S M : Set K} (hS : S.Finite)
    (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R M) :
    ∃ M₀ ⊆ M, M₀.Finite ∧ S ⊆ _root_.Desingularization.LogRegularModels.spanIn R M₀ := by
  classical
  obtain ⟨s, rfl⟩ := hS.exists_finset_coe
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Set.empty_subset _, Set.finite_empty, by simp⟩
  | insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at h
    obtain ⟨M₁, hM₁, hM₁f, hM₁S⟩ := ih (Finset.finite_toSet s) h.2
    have ha := h.1
    unfold _root_.Desingularization.LogRegularModels.spanIn at ha
    obtain ⟨t, htM, hat⟩ := Submodule.mem_span_finite_of_mem_span ha
    refine ⟨M₁ ∪ t, Set.union_subset hM₁ htM, hM₁f.union t.finite_toSet, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    refine ⟨?_, hM₁S.trans (fw_span_le ?_)⟩
    · exact Submodule.span_mono Set.subset_union_right hat
    · exact Set.subset_union_left.trans Submodule.subset_span

private theorem fw_exists_div {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a b : A, b ∉ p ∧ x = (a : K) / (b : K) := by
  have hne : ∀ b : A, b ∉ p → (b : K) ≠ 0 := fun b hb h0 =>
    hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r =>
    exact ⟨algebraMap k A r, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    rw [div_add_div _ _ (hne b hb) (hne b' hb')]
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    rw [div_mul_div_comm]

private theorem fw_unit {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {T : Set K} (hT : T.Finite)
    (hTR : T ⊆ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A p) f ∧
      ∀ R'' ∈ _root_.Desingularization.LogRegularModels.spec A,
        _root_.Desingularization.LogRegularModels.IsUnitIn R'' f → T ⊆ R'' := by
  classical
  have hne : ∀ b : A, b ∉ p → (b : K) ≠ 0 := fun b hb h0 =>
    hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
  have hAL : A ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := fun x hx => by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hx)
  have hinv : ∀ b : A, b ∉ p → (b : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := fun b hb => by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  obtain ⟨s, rfl⟩ := hT.exists_finset_coe
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, A.one_mem, ⟨Subalgebra.one_mem _, one_ne_zero, by rw [inv_one]; exact Subalgebra.one_mem _⟩, fun _ _ _ => by simp⟩
  | insert x s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hTR
    obtain ⟨f, hfA, ⟨-, hf0, hfinv⟩, hf⟩ := ih (Finset.finite_toSet s) hTR.2
    obtain ⟨a, b, hb, hx⟩ := fw_exists_div hp hTR.1
    have hb0 := hne b hb
    refine ⟨f * b, A.mul_mem hfA b.2, ⟨hAL (A.mul_mem hfA b.2), mul_ne_zero hf0 hb0, ?_⟩, ?_⟩
    · rw [mul_inv]
      exact Subalgebra.mul_mem _ hfinv (hinv b hb)
    · rintro R'' hR'' ⟨-, -, hu⟩
      have hAR := le_of_mem_spec hR''
      have hfi : f⁻¹ ∈ R'' := by
        have : f⁻¹ = (f * b)⁻¹ * b := by field_simp
        rw [this]; exact R''.mul_mem hu (hAR b.2)
      have hbi : (b : K)⁻¹ ∈ R'' := by
        have : (b : K)⁻¹ = (f * b)⁻¹ * f := by field_simp
        rw [this]; exact R''.mul_mem hu (hAR hfA)
      rw [Finset.coe_insert, Set.insert_subset_iff]
      refine ⟨?_, hf R'' hR'' ⟨hAR hfA, hf0, hfi⟩⟩
      rw [hx, div_eq_mul_inv]
      exact R''.mul_mem (hAR a.2) hbi

private theorem fw_span_subset_radical {R'' : Subalgebra k K} {S : Set K} {m : K} (hSR : S ⊆ R'')
    (hS : ∀ s ∈ S, ∃ n : ℕ, s ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R'' {m}) :
    _root_.Desingularization.LogRegularModels.spanIn R'' S ⊆ _root_.Desingularization.LogRegularModels.radical R'' {m} := by
  let J : Ideal R'' := Submodule.comap (Algebra.linearMap R'' K)
    (Submodule.span R'' ({m} : Set K))
  have key : (Submodule.span R'' S : Set K) ⊆ (Submodule.map (Algebra.linearMap R'' K) J.radical : Set K) := by
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro s hs
    obtain ⟨n, hn⟩ := hS s hs
    refine ⟨⟨s, hSR hs⟩, ⟨n, ?_⟩, rfl⟩
    show Algebra.linearMap R'' K (⟨s, hSR hs⟩ ^ n) ∈ Submodule.span R'' ({m} : Set K)
    have he : Algebra.linearMap R'' K (⟨s, hSR hs⟩ ^ n) = s ^ n := by simp
    rw [he]
    exact hn
  intro y hy
  obtain ⟨x, ⟨n, hn⟩, rfl⟩ := key hy
  refine ⟨x.2, n, ?_⟩
  have h1 : Algebra.linearMap R'' K (x ^ n) ∈ Submodule.span R'' ({m} : Set K) := hn
  have he : Algebra.linearMap R'' K (x ^ n) = (x : K) ^ n := by simp
  rw [he] at h1
  exact h1

theorem exists_unit_eq_monomialHull_nhd {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) (hL : IsLogMonomial π II X)
    (hM : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A)
    (hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X) {R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) (he : II R = monomialHull π II R) :
    ∃ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ ∀ R'' ∈ _root_.Desingularization.LogRegularModels.spec A, _root_.Desingularization.LogRegularModels.IsUnitIn R'' f → II R'' = monomialHull π II R'' := by
  classical
  have hR0 := hR
  unfold _root_.Desingularization.LogRegularModels.spec at hR0
  obtain ⟨p, hp, hRp⟩ := hR0
  have hRX : R ∈ X := hAX hR
  have hAR : A ≤ R := le_of_mem_spec hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hI A hA hAX
  obtain ⟨Sπ, hSπf, hSπA, -, hSπ⟩ := hX.is_ideal A hA hAX
  obtain ⟨P⟩ := hL R hRX
  have hE := Desingularization.WeakFactorization.MonomialTowers.TowerComposition.monomialHull_eq_span_presentation K X π II R P hX hRX
  set M : Set K := monomial P.coordinates '' (P.initialSize ∪ ⋃ j, P.size j) with hMdef
  have hMmono : M ⊆ _root_.Desingularization.LogRegularModels.monomials π R := by
    rintro _ ⟨a, -, rfl⟩
    exact Desingularization.WeakFactorization.MonomialTowers.TowerComposition.logMonomial_mem_monomials hX hRX P.coordinates P.snc a
  have hIR : II R = _root_.Desingularization.LogRegularModels.spanIn R S := hS R hR
  have hSM : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R M := by
    rw [← hE, ← he, hIR]; exact Submodule.subset_span
  
  have hfin := fw_finite_sub hSf hSM
  obtain ⟨M₀, hM₀M, hM₀f, hSM₀⟩ := hfin
  have hM₀R : M₀ ⊆ R := fun m hm => (hMmono (hM₀M hm)).1
  have hspan : _root_.Desingularization.LogRegularModels.spanIn R S = _root_.Desingularization.LogRegularModels.spanIn R M₀ := by
    refine (fw_span_le hSM₀).antisymm (fw_span_le ?_)
    intro m hm
    have : m ∈ _root_.Desingularization.LogRegularModels.spanIn R M := Submodule.subset_span (hM₀M hm)
    rwa [← hE, ← he, hIR] at this
  obtain ⟨T₁, hT₁f, hT₁R, hT₁⟩ := fw_span_eq hSf hM₀f hspan
  
  have hrad : ∀ m ∈ M₀, ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ ∀ R'' : Subalgebra k K, T ⊆ R'' →
      ∀ s ∈ Sπ, ∃ n : ℕ, s ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R'' {m} := by
    intro m hm
    have hmR := (hMmono (hM₀M hm)).2.2
    have hs : ∀ s ∈ Sπ, ∃ n : ℕ, s ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {m} := by
      intro s hs
      have : s ∈ π R := by rw [hSπ R hR]; exact Submodule.subset_span hs
      exact (hmR this).2
    choose n hn using hs
    obtain ⟨T, hTf, hTR, hT⟩ := fw_subset (S := {x | ∃ s, ∃ hs : s ∈ Sπ, x = s ^ n s hs})
      (U := {m}) (R := R)
      (by
        have : {x | ∃ s, ∃ hs : s ∈ Sπ, x = s ^ n s hs} = ⋃ s ∈ Sπ, ⋃ hs : s ∈ Sπ, {s ^ n s hs} := by
          ext x; simp [eq_comm]
        rw [this]
        exact hSπf.biUnion fun s _ => Set.finite_iUnion fun _ => Set.finite_singleton _)
      (by rintro _ ⟨s, hs, rfl⟩; exact hn s hs)
    exact ⟨T, hTf, hTR, fun R'' h s hs => ⟨n s hs, hT R'' h ⟨s, hs, rfl⟩⟩⟩
  choose T₂ hT₂f hT₂R hT₂ using hrad
  set T : Set K := T₁ ∪ M₀ ∪ ⋃ m, ⋃ hm : m ∈ M₀, T₂ m hm with hTdef
  have hTf : T.Finite := by
    refine (hT₁f.union hM₀f).union ?_
    exact hM₀f.biUnion' fun m hm => hT₂f m hm
  have hTR : T ⊆ R := by
    refine Set.union_subset (Set.union_subset hT₁R hM₀R) ?_
    simp only [Set.iUnion_subset_iff]
    exact fun m hm => hT₂R m hm
  rw [hRp] at hTR
  obtain ⟨f, hfA, hfu, hf⟩ := fw_unit hp hTf hTR
  refine ⟨f, hfA, hRp ▸ hfu, fun R'' hR'' hu => ?_⟩
  have hT'' := hf R'' hR'' hu
  have hAR'' := le_of_mem_spec hR''
  have hI'' : II R'' = _root_.Desingularization.LogRegularModels.spanIn R'' M₀ := by
    rw [hS R'' hR'']
    exact hT₁ R'' (Set.subset_union_left.trans (Set.subset_union_left.trans hT''))
  have hmono : M₀ ⊆ _root_.Desingularization.LogRegularModels.monomials π R'' := by
    intro m hm
    refine ⟨hT'' (Or.inl (Or.inr hm)), (hMmono (hM₀M hm)).2.1, ?_⟩
    rw [hSπ R'' hR'']
    exact fw_span_subset_radical (fun s hs => hAR'' (hSπA hs))
      (hT₂ m hm R'' (fun x hx => hT'' (Or.inr (Set.mem_iUnion₂.2 ⟨m, hm, hx⟩))))
  apply Set.Subset.antisymm
  · unfold monomialHull
    exact Set.subset_iInter₂ fun S hS => hS.2
  · unfold monomialHull
    rw [hI'']
    exact Set.biInter_subset_of_mem ⟨hmono, hI''.symm ▸ subset_rfl⟩

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
