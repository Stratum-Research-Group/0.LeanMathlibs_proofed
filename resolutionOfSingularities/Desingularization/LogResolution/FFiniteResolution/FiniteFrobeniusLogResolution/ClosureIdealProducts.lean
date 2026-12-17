import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.BoundaryComponentIdeals
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ProductOfClosureIdeals
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.PrincipalIdealAt
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TransverseCut
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.ClosureIdealProducts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPrincipalAt_prodClosureIdeals {R : Subalgebra k K} : ∀ l : List (Subalgebra k K), (∀ ξ ∈ l, IsPrincipalAt (closureIdeal ξ) R) →
    IsPrincipalAt (ResolveDeepStrataInduction.prodClosureIdeals l) R
  | [], _ => ⟨1, (ResolveDeepStrataInduction.spanIn_one R).symm⟩
  | ξ :: l, h => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties.isPrincipalAt_mulIdeal (h ξ (List.mem_cons_self ..))
      (isPrincipalAt_prodClosureIdeals l fun ξ' h' => h ξ' (List.mem_cons_of_mem _ h'))

theorem isPrincipalAt_closureIdeal_of_not_le {R ξ : Subalgebra k K} (h : ¬ R ≤ ξ) : IsPrincipalAt (closureIdeal ξ) R := by
  refine ⟨1, ?_⟩
  rw [ResolveDeepStrataInduction.spanIn_one]
  ext f
  exact ⟨fun hf => hf.1, fun hf => ⟨hf, fun h' => absurd h' h⟩⟩

theorem exists_forall_mem_forall_ge_of_forall_mem_exists_forall_ge {α : Type*} (P : α → ℕ → Prop) (l : List α) (h : ∀ a ∈ l, ∃ m, ∀ m' ≥ m, P a m') :
    ∃ N, ∀ a ∈ l, ∀ m' ≥ N, P a m' := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨m, hm⟩ := h a (List.mem_cons_self ..)
    obtain ⟨M, hM⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max m M, fun b hb m' hm' => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hm m' (le_trans (le_max_left _ _) hm')
    · exact hM b hb m' (le_trans (le_max_right _ _) hm')

theorem exists_prodClosureIdeals_subset_spanIn_prod {R : Subalgebra k K} {r : ℕ} (e : Fin r → K) (Z : Fin r → Subalgebra k K)
    (hZinj : Function.Injective Z) (hcl : ∀ i, closureIdeal (Z i) R = spanIn R {e i}) :
    ∀ l : List (Subalgebra k K), l.Nodup → ∃ s : Finset (Fin r), (∀ i, i ∈ s ↔ Z i ∈ l) ∧
      ResolveDeepStrataInduction.prodClosureIdeals l R ⊆ spanIn R {∏ i ∈ s, e i} := by
  classical
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨∅, by simp, ?_⟩
    rw [Finset.prod_empty, ResolveDeepStrataInduction.spanIn_one]
    exact subset_rfl
  | cons ξ l ih =>
    intro hnd
    obtain ⟨hξl, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨s, hs, hsub⟩ := ih hnd'
    by_cases hξ : ∃ i, Z i = ξ
    · obtain ⟨i, rfl⟩ := hξ
      have his : i ∉ s := fun h => hξl ((hs i).1 h)
      refine ⟨insert i s, fun j => ?_, ?_⟩
      · rw [Finset.mem_insert, List.mem_cons, hs j, hZinj.eq_iff]
      · rw [Finset.prod_insert his]
        refine ResolveDeepStrataInduction.spanIn_subset_of_spanIn_eq ?_ (ResolveDeepStrataInduction.spanIn_spanIn _)
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [hcl i] at ha
        obtain ⟨x, hx, rfl⟩ := StrataFiniteness.mem_spanIn_singleton.1 ha
        obtain ⟨y, hy, rfl⟩ := StrataFiniteness.mem_spanIn_singleton.1 (hsub hb)
        exact StrataFiniteness.mem_spanIn_singleton.2 ⟨x * y, R.mul_mem hx hy, by ring⟩
    · refine ⟨s, fun j => ?_, ?_⟩
      · rw [List.mem_cons, hs j]
        exact ⟨Or.inr, fun h => h.resolve_left fun h' => hξ ⟨j, h'⟩⟩
      · refine ResolveDeepStrataInduction.spanIn_subset_of_spanIn_eq ?_ (ResolveDeepStrataInduction.spanIn_spanIn _)
        rintro _ ⟨a, ha, b, hb, rfl⟩
        obtain ⟨y, hy, rfl⟩ := StrataFiniteness.mem_spanIn_singleton.1 (hsub hb)
        exact StrataFiniteness.mem_spanIn_singleton.2 ⟨a * y, R.mul_mem (ResolveDeepStrataInduction.closureIdeal_subset ξ R ha) hy, by ring⟩
end

section
variable {k : Type u} [Field k]

theorem exists_pow_mem_spanIn_boundaryIdeal_of_isStratumGenericPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    {ξ : Subalgebra k A.K} (hξ : IsStratumGenericPoint A φ ξ 1) :
    ∃ m : ℕ, ∀ m' ≥ m, ∀ f ∈ nonUnitsIn ξ, f ^ m' ∈ spanIn ξ (A.F.π ξ) := by
  have hrad := StrataFiniteness.radicalIn_boundaryIdeal_of_isStratumGenericPoint_one hB hV hI hS A hξ
  obtain ⟨hξX, -, C, hsnc, hc, hr⟩ := hξ
  have hE := StrataFiniteness.isEssentiallyFiniteType_of_mem_space hV A hξX
  obtain ⟨i0⟩ : Nonempty (Fin C.r) := ⟨⟨0, by omega⟩⟩
  have hrange : Set.range (fun i => (C.e i : A.K)) = {(C.e i0 : A.K)} := by
    ext x; constructor
    · rintro ⟨i, rfl⟩
      have : i = i0 := Fin.ext (by have := i.isLt; have := i0.isLt; omega)
      subst this; rfl
    · rintro rfl; exact ⟨i0, rfl⟩
  have hnon := StrataFiniteness.nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C hE hsnc hc
  rw [hrange] at hnon
  have ht0 : (C.e i0 : A.K) ∈ ξ := ((hS.mem C hE hsnc).1 i0).1
  have ht : (C.e i0 : A.K) ∈ nonUnitsIn ξ := by rw [hnon]; exact StrataFiniteness.mem_spanIn_of_mem rfl
  rw [← hrad] at ht
  obtain ⟨-, m, hm⟩ := ht
  refine ⟨m, fun m' hm' f hf => ?_⟩
  rw [hnon] at hf
  obtain ⟨a, ha, rfl⟩ := StrataFiniteness.mem_spanIn_singleton.1 hf
  have : (a * (C.e i0 : A.K)) ^ m' = (a ^ m' * (C.e i0 : A.K) ^ (m' - m)) * (C.e i0 : A.K) ^ m := by
    rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hm']
  rw [this]
  exact StrataFiniteness.mul_mem_spanIn (ξ.mul_mem (ξ.pow_mem ha _) (ξ.pow_mem ht0 _)) hm

theorem powIdeal_prodClosureIdeals_subset_boundaryIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    (hφ : IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (hpr : IsPrincipalAt A.F.π R) (l : List (Subalgebra k A.K)) (hnd : l.Nodup)
    (hl : ∀ ξ, IsStratumGenericPoint A φ ξ 1 → ξ ∈ l) (N : ℕ)
    (hN : ∀ ξ ∈ l, ∀ f ∈ nonUnitsIn ξ, f ^ N ∈ spanIn ξ (A.F.π ξ)) :
    powIdeal (ResolveDeepStrataInduction.prodClosureIdeals l) N R ⊆ A.F.π R := by
  classical
  obtain ⟨C, hsnc⟩ := hsncφ R hR h1
  obtain ⟨Z, hZ, hcl, hu, hZ1⟩ := StrataFiniteness.exists_rank_one_strata_of_isSimpleNormalCrossings hB hV hI hS A hφ hsncφ hR h1 C hsnc
  have hRE := StrataFiniteness.isEssentiallyFiniteType_of_mem_space hV A hR
  have heZ : ∀ i, (C.e i : A.K) ∈ nonUnitsIn (Z i) := fun i => by
    have : (C.e i : A.K) ∈ closureIdeal (Z i) R := by rw [hcl i]; exact StrataFiniteness.mem_spanIn_of_mem rfl
    exact ((StrataFiniteness.mem_closureIdeal_iff (hB.spec_iff.1 (hZ i)).2.1).1 this).2
  have hinj : Function.Injective Z := by
    intro i j hij
    by_contra hne
    have := heZ i
    rw [hij] at this
    exact this.2 (hu j i hne)
  obtain ⟨s, hs, hsub⟩ := exists_prodClosureIdeals_subset_spanIn_prod (fun i => (C.e i : A.K)) Z hinj hcl l hnd
  have hsu : s = Finset.univ := Finset.eq_univ_of_forall fun i => (hs i).2 (hl _ (hZ1 i))
  rw [hsu] at hsub
  obtain ⟨g, hg⟩ := hpr
  have hπR : A.F.π R ⊆ R := StrataFiniteness.subset_of_isCoherentIdeal hV hI A A.F.idl hR
  have hgR : g ∈ R := hπR (by rw [hg]; exact StrataFiniteness.mem_spanIn_of_mem rfl)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨O, hO, hRO, hOX⟩ := hV.pt A.F.var hR
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hgen⟩ := A.F.idl O hO hOX
    have hf : f ∈ A.F.π R := by rw [hgen R hRO]; exact StrataFiniteness.mem_spanIn_of_mem hfS
    rw [hg] at hf
    obtain ⟨a, -, rfl⟩ := StrataFiniteness.mem_spanIn_singleton.1 hf
    exact hf0 (mul_zero a)
  have hrad : A.F.π R ⊆ radicalIn R {g} := fun x hx => ⟨hπR hx, 1, by rw [pow_one, ← hg]; exact hx⟩
  obtain ⟨a, ha⟩ := hS.mono C hRE hsnc g hgR hg0 hrad
  set Q : A.K := ∏ i, (C.e i : A.K) ^ a i with hQ
  have he0 : ∀ i, (C.e i : A.K) ≠ 0 := fun i => Units.ne_zero _
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  set u : A.K := g / Q with hu_def
  have hgu : g = u * Q := by rw [hu_def, div_mul_cancel₀ _ hQ0]
  have hle : ∀ i, a i ≤ N := by
    intro i
    by_contra hlt
    push Not at hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hRZ : R ≤ Z i := (hB.spec_iff.1 (hZ i)).2.1
    have hmem := hN (Z i) (hl _ (hZ1 i)) _ (heZ i)
    rw [StrataFiniteness.eq_spanIn_of_mem_spec hB hV hI A A.F.idl hR (hZ i), ResolveDeepStrataInduction.spanIn_spanIn] at hmem
    have hspg : spanIn (Z i) (A.F.π R) = spanIn (Z i) {g} := by
      rw [hg]; exact StrataFiniteness.spanIn_spanIn_of_le hRZ _
    rw [hspg] at hmem
    obtain ⟨z, hz, hzeq⟩ := StrataFiniteness.mem_spanIn_singleton.1 hmem
    set e : A.K := (C.e i : A.K) with he
    set Q' : A.K := ∏ j ∈ Finset.univ.erase i, (C.e j : A.K) ^ a j with hQ'
    have hQQ : Q = e ^ (N + d + 1) * Q' := by
      rw [hQ, hQ', ← Finset.mul_prod_erase Finset.univ (fun j => (C.e j : A.K) ^ a j) (Finset.mem_univ i), hd]
    have key : e ^ N * (e * (z * u * e ^ d * Q')) = e ^ N * 1 := by
      linear_combination (-1 : A.K) * hzeq - z * hgu - z * u * hQQ
    have h1' := mul_left_cancel₀ (pow_ne_zero N (he0 i)) key
    have hinv : e⁻¹ = z * u * e ^ d * Q' := inv_eq_of_mul_eq_one_right h1'
    have huR : u ∈ R := ha.1
    have hQ'R : Q' ∈ R := Subalgebra.prod_mem _ fun j _ => R.pow_mem (StrataFiniteness.baseUnits_mem hS C hRE hsnc j) _
    have heR : e ∈ R := StrataFiniteness.baseUnits_mem hS C hRE hsnc i
    refine (heZ i).2 ⟨hRZ heR, he0 i, ?_⟩
    rw [← he, hinv]
    exact (Z i).mul_mem ((Z i).mul_mem ((Z i).mul_mem hz (hRZ huR)) ((Z i).pow_mem (hRZ heR) _)) (hRZ hQ'R)
  set W : A.K := ∏ i, (C.e i : A.K) ^ (N - a i) with hW
  have hWR : W ∈ R := Subalgebra.prod_mem _ fun j _ => R.pow_mem (StrataFiniteness.baseUnits_mem hS C hRE hsnc j) _
  have hPN : (∏ i, (C.e i : A.K)) ^ N ∈ spanIn R {g} := by
    refine StrataFiniteness.mem_spanIn_singleton.2 ⟨u⁻¹ * W, R.mul_mem ha.2.2 hWR, ?_⟩
    have hu0 : u ≠ 0 := ha.2.1
    have hsplit : (∏ i, (C.e i : A.K)) ^ N = Q * W := by
      rw [hQ, hW, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, Nat.add_sub_cancel' (hle i)]
    rw [hsplit, hgu]
    field_simp
  intro x hx
  have hle1 : Submodule.span R (ResolveDeepStrataInduction.prodClosureIdeals l R) ≤ Submodule.span R {∏ i, (C.e i : A.K)} :=
    Submodule.span_le.2 hsub
  have hle2 : Submodule.span R (ResolveDeepStrataInduction.prodClosureIdeals l R) ^ N ≤ Submodule.span R {(∏ i, (C.e i : A.K)) ^ N} := by
    rw [← Set.singleton_pow, ← Submodule.span_pow]
    have pw : ∀ m : ℕ, Submodule.span R (ResolveDeepStrataInduction.prodClosureIdeals l R) ^ m ≤ Submodule.span R {∏ i, (C.e i : A.K)} ^ m := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih hle1
    exact pw N
  have hle3 : Submodule.span R {(∏ i, (C.e i : A.K)) ^ N} ≤ Submodule.span R {g} :=
    Submodule.span_le.2 (Set.singleton_subset_iff.2 hPN)
  rw [hg]
  exact hle3 (hle2 hx)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.ClosureIdealProducts
