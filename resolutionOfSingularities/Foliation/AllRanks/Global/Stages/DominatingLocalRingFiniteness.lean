import Foliation.AllRanks.Global.Stages.SecondDecompositionRing

noncomputable section

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Stages FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem toE_le_toSubalgebra (K : IntermediateField k E) (A0 : Subalgebra k K) : Statement.mapToExtension K A0 ≤ K.toSubalgebra := by
  rintro _ ⟨b, -, rfl⟩; exact b.2

theorem coe_div_intermediateField (K : IntermediateField k E) (a b : K) : (((a / b : K)) : E) = (a : E) / (b : E) :=
  map_div₀ K.val a b

theorem exists_prime_integralClosureInField_dominating (K : IntermediateField k E) (Ω : IntermediateField K E) (A0 : Subalgebra k K) (p : Ideal A0)
    (hp : p.IsPrime) (x : Subalgebra k K) (hx : x = localizationAt A0 p) (B : Subalgebra k E) (Q : Ideal B)
    (hKB : ∀ a : K, (a : E) ∈ fracE B) (hBΩ : ∀ b ∈ B, b ∈ Ω) (hlo : LiesOverPoint K B Q x)
    (RB : Subalgebra k E)
    (memRB : ∀ y, y ∈ RB ↔ IsIntegral (Statement.mapToExtension K x) y ∧ y ∈ IntermediateField.adjoin k (B : Set E))
    (M : Ideal RB) (hM : M.IsMaximal) (hloc : locE B Q = locE RB M) :
    ∃ P : Ideal (integralClosureInField (Statement.mapToExtension K A0) Ω), P.IsPrime ∧
      Dominates (localizationAt (integralClosureInField (Statement.mapToExtension K A0) Ω) P) (locE B Q) ∧
      Dominates (localizationAt (integralClosureInField (Statement.mapToExtension K A0) Ω) P) (Statement.mapToExtension K x) := by
  set A : Subalgebra k E := Statement.mapToExtension K A0 with hAdef
  have hAK : A ≤ K.toSubalgebra := toE_le_toSubalgebra K A0
  set T : Subalgebra k E := (integralClosure (Statement.mapToExtension K x) E).restrictScalars k ⊓
    (Ω.restrictScalars k).toSubalgebra with hT
  have memT : ∀ y, y ∈ T ↔ IsIntegral (Statement.mapToExtension K x) y ∧ y ∈ Ω := fun y => Iff.rfl
  have hLΩ : ∀ y ∈ IntermediateField.adjoin k (B : Set E), y ∈ Ω := by
    have : IntermediateField.adjoin k (B : Set E) ≤ Ω.restrictScalars k := IntermediateField.adjoin_le_iff.2 (fun b hb => hBΩ b hb)
    exact fun y hy => this hy
  have hKL : K ≤ IntermediateField.adjoin k (B : Set E) := le_fracE_of_forall_mem_fracE K hKB
  have hxRB : Statement.mapToExtension K x ≤ RB := by
    rintro _ ⟨y, hy, rfl⟩
    exact (memRB _).2 ⟨isIntegral_algebraMap (R := Statement.mapToExtension K x) (A := E) (x := ⟨_, ⟨y, hy, rfl⟩⟩),
      hKL y.2⟩
  have hRBT : RB ≤ T := fun y hy => (memT y).2 ⟨((memRB y).1 hy).1, hLΩ y ((memRB y).1 hy).2⟩
  obtain ⟨MM, hMM, hMMtr⟩ := exists_prime_over_of_integral hRBT (fun y hy => FieldCriterion.isIntegral_of_subalgebra_le hxRB ((memT y).1 hy).1) M hM.isPrime
  have hA0x : A0 ≤ x := by rw [hx]; exact InvariantIdeals.self_le_localizationAt A0 p
  have hAx : A ≤ Statement.mapToExtension K x := Subalgebra.map_mono hA0x
  have hRT : integralClosureInField A Ω ≤ T := fun y hy =>
    (memT y).2 ⟨FieldCriterion.isIntegral_of_subalgebra_le hAx (mem_integralClosureInField.1 hy).1, (mem_integralClosureInField.1 hy).2⟩
  set P : Ideal (integralClosureInField A Ω) := MM.comap (Subalgebra.inclusion hRT) with hPdef
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have memP : ∀ y, y ∈ idealSet P ↔ y ∈ idealSet MM ∧ y ∈ integralClosureInField A Ω := fun y => by
    rw [idealSet_comap_inclusion_eq_inter]; exact Iff.rfl
  have memM : ∀ y ∈ RB, (y ∈ idealSet M ↔ y ∈ idealSet MM) := by
    intro y hy
    constructor
    · intro h; have : y ∈ idealSet M := h; rw [← hMMtr] at this; exact this.1
    · intro h; have : y ∈ idealSet MM ∩ (RB : Set E) := ⟨h, hy⟩; rw [hMMtr] at this; exact this
  have hAR : A ≤ integralClosureInField A Ω := le_integralClosureInField K Ω A hAK

  have F1 : ∀ s : A0, s ∉ p → ((s : K) : E) ∉ idealSet MM := by
    intro s hs h1
    have hsx : ((s : K) : E) ∈ Statement.mapToExtension K x := ⟨s, hA0x s.2, rfl⟩
    have hinv : (((s : K) : E))⁻¹ ∈ Statement.mapToExtension K x := by
      refine ⟨(s : K)⁻¹, ?_, map_inv₀ K.val _⟩
      rw [hx]; exact InvariantIdeals.inv_mem_localizationAt_of_not_mem s hs
    have hinvQ : (((s : K) : E))⁻¹ ∈ locE RB M := by rw [← hloc]; exact hlo.1 hinv
    have hs0 : ((s : K) : E) ≠ 0 := by
      intro h0; apply InvariantIdeals.coe_ne_zero_of_not_mem hs; exact_mod_cast h0
    have hnN := not_mem_nonUnits_of_inv_mem hs0 hinvQ
    apply hnN
    exact (mem_nonUnits_locAt_iff_mem_idealSet hM.isPrime (hxRB hsx)).2 ((memM _ (hxRB hsx)).2 h1)

  have F2 : Statement.mapToExtension K x ≤ localizationAt (integralClosureInField A Ω) P := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ localizationAt A0 p := hx ▸ hy
    obtain ⟨a, s, hs, e⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp).1 hy'
    have ha : ((a : K) : E) ∈ integralClosureInField A Ω := hAR ⟨a, a.2, rfl⟩
    have hsR : ((s : K) : E) ∈ integralClosureInField A Ω := hAR ⟨s, s.2, rfl⟩
    have hsP : (⟨_, hsR⟩ : integralClosureInField A Ω) ∉ P := fun h1 => F1 s hs ((memP _).1 ⟨_, h1, rfl⟩).1
    refine (InvariantIdeals.mem_localizationAt_iff_div hP).2 ⟨⟨_, ha⟩, ⟨_, hsR⟩, hsP, ?_⟩
    show K.val y = ((a : K) : E) / ((s : K) : E)
    rw [e, map_div₀]; rfl
  have F3 : T ≤ localizationAt (integralClosureInField A Ω) P := fun y hy =>
    mem_locAt_integralClosureInField_of_isIntegral K Ω A hAK hP ((memT y).1 hy).2 (FieldCriterion.isIntegral_of_subalgebra_le F2 ((memT y).1 hy).1)
  have F4 : ∀ b ∈ T, b ∉ idealSet MM → b ∉ nonUnits (localizationAt (integralClosureInField A Ω) P) := by
    intro b hb hbM
    obtain ⟨r, s, hs, e⟩ := (InvariantIdeals.mem_localizationAt_iff_div hP).1 (F3 hb)
    have hs0 : (s : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hs
    have hsMM : (s : E) ∉ idealSet MM := fun h1 => hs (mem_idealSet_iff_exists_mem_ideal.1 ((memP _).2 ⟨h1, s.2⟩)).2
    have hre : (r : E) = b * s := by rw [e]; field_simp
    have hrP : (r : E) ∉ idealSet P := by
      intro h1
      have h2 := ((memP _).1 h1).1
      rw [hre] at h2
      exact mul_not_mem_idealSet_of_isPrime hMM hb (hRT s.2) hbM hsMM h2
    have hr0 : (r : E) ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hrP
    have hrinv : (r : E)⁻¹ ∈ localizationAt (integralClosureInField A Ω) P :=
      InvariantIdeals.inv_mem_localizationAt_of_not_mem r (fun h1 => hrP ⟨_, h1, rfl⟩)
    have hb0 : b ≠ 0 := by rintro rfl; apply hr0; rw [hre, zero_mul]
    apply not_mem_nonUnits_of_inv_mem hb0
    have e2 : b⁻¹ = (s : E) * (r : E)⁻¹ := by rw [hre]; field_simp
    rw [e2]
    exact (localizationAt (integralClosureInField A Ω) P).mul_mem (InvariantIdeals.self_le_localizationAt _ P s.2) hrinv
  have F5 : ∀ b ∈ T, b ∈ idealSet MM → b ∈ nonUnits (localizationAt (integralClosureInField A Ω) P) := by
    intro b hb hbM
    obtain ⟨r, s, hs, e⟩ := (InvariantIdeals.mem_localizationAt_iff_div hP).1 (F3 hb)
    have hs0 : (s : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hs
    have hre : (r : E) = s * b := by rw [e]; field_simp
    have hrMM : (r : E) ∈ idealSet MM := by rw [hre]; exact mul_mem_idealSet_of_mem (hRT s.2) hbM
    have hrN : (r : E) ∈ nonUnits (localizationAt (integralClosureInField A Ω) P) :=
      (mem_nonUnits_locAt_iff_mem_idealSet hP r.2).2 ((memP _).2 ⟨hrMM, r.2⟩)
    have e2 : b = (s : E)⁻¹ * r := by rw [hre]; field_simp
    rw [e2]
    exact mul_mem_nonUnits hP (InvariantIdeals.inv_mem_localizationAt_of_not_mem s hs) hrN
  have hdomRB : Dominates (localizationAt (integralClosureInField A Ω) P) (locE RB M) := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hM.isPrime).1 hz
      have hbM : (b : E) ∉ idealSet MM := fun h1 => hb (mem_idealSet_iff_exists_mem_ideal.1 ((memM _ b.2).2 h1)).2
      have hbi := (inv_mem_of_not_mem_nonUnits (F3 (hRBT b.2)) (F4 _ (hRBT b.2) hbM)).2
      rw [div_eq_mul_inv]
      exact (localizationAt (integralClosureInField A Ω) P).mul_mem (F3 (hRBT a.2)) hbi
    · obtain ⟨a, b, ha, hb, rfl⟩ := exists_div_of_mem_nonUnits_localizationAt hM.isPrime hz
      have hbM : (b : E) ∉ idealSet MM := fun h1 => hb (mem_idealSet_iff_exists_mem_ideal.1 ((memM _ b.2).2 h1)).2
      have hbi := (inv_mem_of_not_mem_nonUnits (F3 (hRBT b.2)) (F4 _ (hRBT b.2) hbM)).2
      have haN := F5 _ (hRBT a.2) ((memM _ a.2).1 ⟨a, ha, rfl⟩)
      rw [div_eq_mul_inv, mul_comm]
      exact mul_mem_nonUnits hP hbi haN
  have hdomB : Dominates (localizationAt (integralClosureInField A Ω) P) (locE B Q) := by rw [hloc]; exact hdomRB
  refine ⟨P, hP, hdomB, F2, fun z hz => hdomB.2 (hlo.2 hz)⟩

theorem fg_of_finite_spanning {A C : Subalgebra k E} (hA : A.FG) (hAC : A ≤ C) (s : Finset E) (hsC : ∀ y ∈ s, y ∈ C)
    (hspan : ∀ y ∈ C, y ∈ Submodule.span A (s : Set E)) : C.FG := by
  obtain ⟨t, ht⟩ := hA
  refine ⟨t ∪ s, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact hAC (ht ▸ Algebra.subset_adjoin h)
    · exact hsC y h
  · intro y hy
    have hyS := hspan y hy
    clear hy
    have hAle : A ≤ Algebra.adjoin k ((t ∪ s : Finset E) : Set E) := by
      rw [← ht]; exact Algebra.adjoin_mono (by intro z hz; exact Finset.mem_union_left _ hz)
    induction hyS using Submodule.span_induction with
    | mem z hz => exact Algebra.subset_adjoin (Finset.mem_union_right _ hz)
    | zero => exact Subalgebra.zero_mem _
    | add z w _ _ hz hw => exact Subalgebra.add_mem _ hz hw
    | smul c z _ hz =>
      show (c : E) * z ∈ _
      exact Subalgebra.mul_mem _ (hAle c.2) hz

theorem integralClosureInField_fg [CharZero k] (K : IntermediateField k E) (A : Subalgebra k E) (hAK : ∀ a ∈ A, a ∈ K)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hAn : IsNormalDomE A)
    (L : IntermediateField K E) [FiniteDimensional K L] : (integralClosureInField A L).FG := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable K L := inferInstance
  letI := KummerCharts.algebraToFunctionField K A hAK
  haveI := KummerCharts.algebraToFunctionField_isScalarTower K A hAK
  haveI := KummerCharts.algebraToFunctionField_isFractionRing K A hAK hfrac
  haveI : IsIntegrallyClosed A := (isIntegrallyClosed_of_isNormalDomE A hAn)
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hAn.1
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  set C := integralClosureInField A L with hC
  letI iAL : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hCL : ∀ c ∈ C, c ∈ L := fun c hc => hc.2
  letI iCL : Algebra C L := RingHom.toAlgebra
    { toFun := fun c => ⟨c, hCL c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hAC : A ≤ C := fun a ha => ⟨isIntegral_algebraMap (R := A) (A := E) (x := ⟨a, ha⟩),
    L.algebraMap_mem (⟨a, hAK a ha⟩ : K)⟩
  letI iAC : Algebra A C := KummerCharts.algebraOfLE hAC
  haveI : IsScalarTower A C L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let vL : L →ₐ[A] E :=
    { toRingHom := L.val.toRingHom
      commutes' := fun _ => rfl }
  have hvL : Function.Injective vL := Subtype.val_injective
  haveI : IsIntegralClosure C A L :=
    { algebraMap_injective := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
      isIntegral_iff := by
        intro x
        rw [← isIntegral_algHom_iff vL hvL]
        constructor
        · intro hx
          exact ⟨⟨(x : E), hx, x.2⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          exact y.2.1 }
  haveI : Module.Finite A C := IsIntegralClosure.finite A K L C
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := C)
  refine fg_of_finite_spanning hAn.1 hAC (s.image Subtype.val) ?_ ?_
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  · intro x hx
    let f : C →ₗ[A] E := (IsScalarTower.toAlgHom A C E).toLinearMap
    have h1 : (⟨x, hx⟩ : C) ∈ Submodule.span A (s : Set C) := by rw [hs]; trivial
    have h2 := Submodule.mem_map_of_mem (f := f) h1
    rw [Submodule.map_span] at h2
    have h3 : f ⟨x, hx⟩ = x := rfl
    have h4 : (f '' (s : Set C)) = ((s.image Subtype.val : Finset E) : Set E) := by
      ext z; simp [f]
    rw [h4, h3] at h2
    exact h2

end Foliation.AllRanks.Global.Stages.QuotientChart
