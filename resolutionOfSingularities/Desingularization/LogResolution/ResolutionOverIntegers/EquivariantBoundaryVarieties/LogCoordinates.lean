import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AdjoinElement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_ideal_span_iff_mem_spanIn {R : Subalgebra k K} (s : Set R) (x : R) :
    x ∈ Ideal.span s ↔ (x : K) ∈ spanIn R (Subtype.val '' s) := by
  have h : Submodule.span R (Subtype.val '' s) = Submodule.map (Algebra.linearMap R K) (Ideal.span s) := by
    rw [Ideal.span, Submodule.map_span]; rfl
  show _ ↔ (x : K) ∈ Submodule.span R _
  rw [h, Submodule.mem_map]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]

variable [FaithfulSMul k K]

theorem mem_maximalIdeal_iff_mem_nonUnitsIn (hB : ChartAxioms k) {R : Subalgebra k K} [IsLocalRing R] (x : R) :
    x ∈ maximalIdeal R ↔ (x : K) ∈ nonUnitsIn R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_image_eq {R : Subalgebra k K} (s : Set R) :
    spanIn R (Subtype.val '' s) = Subtype.val '' (Ideal.span s : Set R) := by
  have h : Submodule.span R (Subtype.val '' s) = Submodule.map (Algebra.linearMap R K) (Ideal.span s) := by
    rw [Ideal.span, Submodule.map_span]; rfl
  show ((Submodule.span R _ : Submodule R K) : Set K) = _
  rw [h, Submodule.map_coe]; rfl

theorem isRegularLocalRing_of_nonUnitsIn_eq_spanIn (hB : ChartAxioms k) {R : Subalgebra k K} [IsLocalRing R] [IsNoetherianRing R] {c : ℕ}
    (y : Fin c → K) (hy : ∀ i, y i ∈ R) (hmax : nonUnitsIn R = spanIn R (Set.range y))
    (hdim : ringKrullDim R = c) : IsRegularLocalRing R := by
  classical
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  let y' : Fin c → R := fun i => ⟨y i, hy i⟩
  let s : Finset R := Finset.univ.image y'
  have hs : maximalIdeal R = Ideal.span (s : Set R) := by
    ext x
    rw [mem_maximalIdeal_iff_mem_nonUnitsIn hB, mem_ideal_span_iff_mem_spanIn, hmax]
    have : Subtype.val '' (s : Set R) = Set.range y := by
      ext z; simp [s, y']
    rw [this]
  have hle : (maximalIdeal R).spanFinrank ≤ c := by
    rw [hs]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin])
  rw [hdim]; exact_mod_cast hle

theorem exists_nonUnitsIn_eq_spanIn_of_isRegularLocalRing (hB : ChartAxioms k) {R : Subalgebra k K} [IsRegularLocalRing R] :
    ∃ c : ℕ, ∃ y : Fin c → K, (∀ i, y i ∈ R) ∧ nonUnitsIn R = spanIn R (Set.range y) ∧ ringKrullDim R = c := by
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (Ideal.fg_of_isNoetherianRing (maximalIdeal R))
  let y : Fin s.card → K := fun i => ((s.equivFin.symm i : R) : K)
  have hrange : Set.range y = Subtype.val '' (s : Set R) := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, (s.equivFin.symm i).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨s.equivFin ⟨x, hx⟩, by simp [y]⟩
  refine ⟨s.card, y, fun i => (s.equivFin.symm i : R).2, ?_, ?_⟩
  · rw [hrange, spanIn_image_eq]
    have hs : (Ideal.span (s : Set R)) = maximalIdeal R := hspan
    rw [hs]
    ext z; constructor
    · intro hz; exact ⟨⟨z, hz.1⟩, (mem_maximalIdeal_iff_mem_nonUnitsIn hB _).2 hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact (mem_maximalIdeal_iff_mem_nonUnitsIn hB x).1 hx
  · rw [hcard, IsRegularLocalRing.spanFinrank_maximalIdeal]
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem nonempty_logCoordinates_of_isRegularLocalRing (hB : ChartAxioms k) {R : Subalgebra k K} [IsRegularLocalRing R] (πR : Set K) (h1 : (1 : K) ∈ πR) :
    Nonempty (LogCoordinates R πR) := by
  obtain ⟨c, y, hyR, hmax, hdim⟩ := exists_nonUnitsIn_eq_spanIn_of_isRegularLocalRing hB (R := R)
  have hempty : ∀ (e : Fin 0 → Kˣ), {f : K | ∃ a ∈ (⊤ : AddSubmonoid (Fin 0 → ℤ)), a ≠ 0 ∧
      f = ((∏ i, e i ^ a i : Kˣ) : K)} = ∅ :=
    fun e => Set.eq_empty_iff_forall_notMem.2 (by rintro _ ⟨a, -, ha, -⟩; exact ha (Subsingleton.elim _ _))
  have hmono : ∀ (e : Fin 0 → Kˣ), nonUnitMonomialIdeal R e ⊤ = ⊥ := by
    intro e
    rw [nonUnitMonomialIdeal, Ideal.span_eq_bot]
    rintro _ ⟨a, -, ha, -⟩; exact absurd (Subsingleton.elim _ _) ha
  refine ⟨⟨0, c, (fun i => i.elim0), ⊤, y, ?_, (fun _ _ _ _ => trivial), ?_, ?_, hyR, ?_, ?_, ?_, ?_,
    (fun a _ b _ _ _ _ => Subsingleton.elim a b), ⟨0, trivial, (fun _ _ => ⟨0, trivial⟩), ?_⟩⟩⟩
  · refine (AddSubmonoid.fg_iff _).2 ⟨∅, eq_top_iff.2 ?_, Set.finite_empty⟩
    intro a _
    rw [Subsingleton.elim a 0]
    exact zero_mem _
  · simp
  · intro a _; simp <;> exact zero_mem _
  · rw [hempty, Set.empty_union]; exact hmax
  · rw [hmono, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)]; exact hdim
  · rw [zero_add]; exact hdim
  · intro m hm hm0 hsub
    obtain ⟨-, n, hn⟩ := hsub h1
    rw [one_pow] at hn
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span R {m} from hn)
    have ht' : (t : K) * m = 1 := by rw [← ht, Subalgebra.smul_def, smul_eq_mul]
    refine ⟨0, trivial, m, ⟨hm, hm0, ?_⟩, by simp⟩
    rw [inv_eq_of_mul_eq_one_left ht']; exact t.2
  · ext f
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Units.val_one]
    constructor
    · rintro ⟨hf, -⟩; exact ⟨hf, 0, by rw [pow_zero]; exact Submodule.subset_span rfl⟩
    · rintro ⟨hf, -⟩; exact ⟨hf, 0, by rw [pow_zero]; exact Submodule.subset_span h1⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isRegularLocalRing_of_logCoordinates (hB : ChartAxioms k) {R : Subalgebra k K} [IsLocalRing R] [IsNoetherianRing R] {πR : Set K}
    (C : LogCoordinates R πR) (h1 : (1 : K) ∈ πR) : IsRegularLocalRing R := by
  let E : (Fin C.r → ℤ) → K := fun a => ((∏ i, C.e i ^ a i : Kˣ) : K)
  have hEneg : ∀ a, E (-a) * E a = 1 := by
    intro a
    simp only [E, ← Units.val_mul, ← Finset.prod_mul_distrib, Pi.neg_apply, ← zpow_add, neg_add_cancel,
      zpow_zero, Finset.prod_const_one, Units.val_one]
  obtain ⟨a₀, ha₀, hgen, hrad⟩ := C.bdry
  have h1rad : (1 : K) ∈ radicalIn R πR := ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  rw [hrad] at h1rad
  obtain ⟨-, n, hn⟩ := h1rad
  rw [one_pow] at hn
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span R {E a₀} from hn)
  have ht' : (t : K) * E a₀ = 1 := by rw [← ht, Subalgebra.smul_def, smul_eq_mul]
  have hU₀ : IsUnitIn R (E a₀) := ⟨C.mem a₀ ha₀, Units.ne_zero _, by rw [inv_eq_of_mul_eq_one_left ht']; exact t.2⟩
  have ha₀0 : a₀ = 0 := C.inj a₀ ha₀ 0 (zero_mem _) (E a₀) hU₀ (by simp [E])
  have hQ : ∀ a ∈ C.Q, a = 0 := by
    intro a ha
    obtain ⟨m, hm⟩ := hgen a ha
    rw [ha₀0, smul_zero, zero_sub] at hm
    have hU : IsUnitIn R (E a) := ⟨C.mem a ha, Units.ne_zero _, by
      rw [inv_eq_of_mul_eq_one_left (hEneg a)]; exact C.mem _ hm⟩
    exact C.inj a ha 0 (zero_mem _) (E a) hU (by simp [E])
  have hr : C.r = 0 := by
    by_contra hr0
    have hmem : Pi.single (⟨0, Nat.pos_of_ne_zero hr0⟩ : Fin C.r) (1 : ℤ) ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by
      rw [C.gen]; trivial
    have hle : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ :=
      (AddSubgroup.closure_le _).2 (fun a ha => (AddSubgroup.mem_bot).2 (hQ a ha))
    have := congrFun ((AddSubgroup.mem_bot).1 (hle hmem)) ⟨0, Nat.pos_of_ne_zero hr0⟩
    simp at this
  have hempty : {f : K | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 (by rintro _ ⟨a, ha, ha0, -⟩; exact ha0 (hQ a ha))
  have hmax := C.maxl
  rw [hempty, Set.empty_union] at hmax
  have hdim := C.dim
  rw [hr, zero_add] at hdim
  exact isRegularLocalRing_of_nonUnitsIn_eq_spanIn hB C.y C.yR hmax hdim

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionRegularity
