import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable {F : IntermediateField k Ω}

theorem memClosure_of_mem {a : Ω} (h : a ∈ F) : MemClosure w F a :=
  fun ε hε => ⟨a, h, by rw [sub_self, map_zero]; exact hε⟩

theorem memClosure_add {a b : Ω} (ha : MemClosure w F a) (hb : MemClosure w F b) : MemClosure w F (a + b) := by
  intro ε hε
  obtain ⟨c, hc, hac⟩ := ha ε hε
  obtain ⟨d, hd, hbd⟩ := hb ε hε
  refine ⟨c + d, F.add_mem hc hd, ?_⟩
  have : a + b - (c + d) = (a - c) + (b - d) := by ring
  rw [this]; exact w.map_add_lt hac hbd

theorem exists_pos_le_one_mul_add_mul_lt (A B ε : ℝ≥0) (hε : 0 < ε) : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
    ∀ x y : ℝ≥0, x < δ → y < δ → A * y + x * B + x * y < ε := by
  have hS : (0 : ℝ≥0) < A + B + 1 := by positivity
  set δ := min 1 (ε / (A + B + 1)) with hδ
  refine ⟨δ, lt_min one_pos (div_pos hε hS), min_le_left _ _, ?_⟩
  intro x y hx hy
  have hd : δ * (A + B + 1) ≤ ε := by
    calc δ * (A + B + 1) ≤ ε / (A + B + 1) * (A + B + 1) := by gcongr; exact min_le_right _ _
      _ = ε := div_mul_cancel₀ _ hS.ne'
  have hy1 : y ≤ 1 := hy.le.trans (min_le_left _ _)
  have h1 : A * y ≤ A * δ := by gcongr
  have h2 : x * B ≤ δ * B := by gcongr
  have h3 : x * y < δ := by
    calc x * y ≤ x * 1 := by gcongr
      _ < δ := by rw [mul_one]; exact hx
  calc A * y + x * B + x * y < A * δ + δ * B + δ := add_lt_add_of_le_of_lt (add_le_add h1 h2) h3
    _ = δ * (A + B + 1) := by ring
    _ ≤ ε := hd

theorem memClosure_mul {a b : Ω} (ha : MemClosure w F a) (hb : MemClosure w F b) : MemClosure w F (a * b) := by
  intro ε hε
  obtain ⟨δ, hδ, -, hδε⟩ := exists_pos_le_one_mul_add_mul_lt (w a) (w b) ε hε
  obtain ⟨c, hc, hac⟩ := ha δ hδ
  obtain ⟨d, hd, hbd⟩ := hb δ hδ
  refine ⟨c * d, F.mul_mem hc hd, ?_⟩
  have e : a * b - c * d = a * (b - d) + (a - c) * b - (a - c) * (b - d) := by ring
  have key : w (a * b - c * d) ≤ w a * w (b - d) + w (a - c) * w b + w (a - c) * w (b - d) := by
    rw [e]
    have h1 := w.map_sub (a * (b - d) + (a - c) * b) ((a - c) * (b - d))
    have h2 := w.map_add (a * (b - d)) ((a - c) * b)
    simp only [map_mul] at h1 h2
    refine h1.trans (max_le (h2.trans (max_le ?_ ?_)) ?_)
    · exact le_add_right (le_add_right le_rfl)
    · exact le_add_right (le_add_left le_rfl)
    · exact le_add_left le_rfl
  exact key.trans_lt (hδε _ _ hac hbd)

theorem memClosure_inv {a : Ω} (ha : MemClosure w F a) : MemClosure w F a⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; rw [inv_zero]; exact memClosure_of_mem F.zero_mem
  intro ε hε
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h0)
  obtain ⟨c, hc, hac⟩ := ha (min (w a) (ε * (w a * w a))) (lt_min hwa (by positivity))
  have hwc : w c = w a := by
    have : c = a - (a - c) := by ring
    rw [this]; exact w.map_sub_eq_of_lt_left (hac.trans_le (min_le_left _ _))
  have hc0 : c ≠ 0 := by
    intro h; rw [h, map_zero] at hwc; exact hwa.ne' hwc.symm
  refine ⟨c⁻¹, F.inv_mem hc, ?_⟩
  rw [inv_sub_inv h0 hc0, map_div₀, map_mul, hwc, Valuation.map_sub_swap,
    div_lt_iff₀ (mul_pos hwa hwa)]
  exact hac.trans_le (min_le_right _ _)

theorem memClosure_trans {L : IntermediateField k Ω} {a : Ω} (hL : ∀ b ∈ L, MemClosure w F b)
    (ha : MemClosure w L a) : MemClosure w F a := by
  intro ε hε
  obtain ⟨c, hc, hac⟩ := ha ε hε
  obtain ⟨d, hd, hcd⟩ := hL c hc ε hε
  refine ⟨d, hd, ?_⟩
  have : a - d = (a - c) + (c - d) := by ring
  rw [this]; exact w.map_add_lt hac hcd

end

section
variable (w) (F : IntermediateField k Ω)

theorem mem_henselization_iff {a : Ω} : a ∈ Desingularization.henselization w F ↔ IsSeparable F a ∧ MemClosure w F a := Iff.rfl

theorem isSeparable_of_mem {a : Ω} (h : a ∈ F) : IsSeparable F a :=
  isSeparable_algebraMap (⟨a, h⟩ : F)

theorem self_subset_henselization : (F : Set Ω) ⊆ Desingularization.henselization w F :=
  fun _ ha => (mem_henselization_iff w F).2 ⟨isSeparable_of_mem F ha, memClosure_of_mem ha⟩

def henselization : IntermediateField k Ω where
  carrier := Desingularization.henselization w F
  mul_mem' {a b} ha hb := by
    rw [mem_henselization_iff] at ha hb ⊢; exact ⟨Field.isSeparable_mul ha.1 hb.1, memClosure_mul ha.2 hb.2⟩
  one_mem' := self_subset_henselization w F F.one_mem
  add_mem' {a b} ha hb := by
    rw [mem_henselization_iff] at ha hb ⊢; exact ⟨Field.isSeparable_add ha.1 hb.1, memClosure_add ha.2 hb.2⟩
  zero_mem' := self_subset_henselization w F F.zero_mem
  algebraMap_mem' c := self_subset_henselization w F (F.algebraMap_mem c)
  inv_mem' a ha := by
    rw [mem_henselization_iff] at ha ⊢; exact ⟨Field.isSeparable_inv ha.1, memClosure_inv ha.2⟩

@[simp] theorem coe_henselization : ((henselization w F : IntermediateField k Ω) : Set Ω) = Desingularization.henselization w F := rfl

theorem isSeparable_of_subset_henselization {L : IntermediateField k Ω} (hL : (L : Set Ω) ⊆ Desingularization.henselization w F) {a : Ω}
    (ha : IsSeparable L a) : IsSeparable F a := by
  let S := separableClosure F Ω
  let φ : L →+* S :=
    { toFun := fun x => ⟨x, (mem_separableClosure_iff).2 ((mem_henselization_iff w F).1 (hL x.2)).1⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hS : IsSeparable S a := by
    refine Polynomial.Separable.of_dvd (Polynomial.Separable.map ha (f := φ)) (minpoly.dvd S a ?_)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap S Ω).comp φ = algebraMap L Ω := by ext x; rfl
    rw [this, ← Polynomial.aeval_def, minpoly.aeval]
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable (F := F) (E := S) hS

theorem henselization_subset_henselization {L : IntermediateField k Ω} (hL : (L : Set Ω) ⊆ Desingularization.henselization w F) :
    Desingularization.henselization w L ⊆ Desingularization.henselization w F := by
  intro a ha
  rw [mem_henselization_iff] at ha ⊢
  exact ⟨isSeparable_of_subset_henselization w F hL ha.1, memClosure_trans (fun b hb => ((mem_henselization_iff w F).1 (hL hb)).2) ha.2⟩

end

section
variable (w)

theorem infDist_le_valuation_sub (T : Ω) (E : IntermediateField k Ω) {c : Ω} (hc : c ∈ E) :
    LocalMonomialization.infDist w T E ≤ w (T - c) := by
  unfold LocalMonomialization.infDist; exact ciInf_le' (fun c : E => w (T - c)) ⟨c, hc⟩

theorem exists_valuation_sub_lt_of_infDist_lt (T : Ω) (E : IntermediateField k Ω) {s : ℝ≥0}
    (hs : LocalMonomialization.infDist w T E < s) : ∃ c ∈ E, w (T - c) < s := by
  have : Nonempty E := ⟨0⟩
  unfold LocalMonomialization.infDist at hs
  obtain ⟨⟨c, hc⟩, h⟩ := exists_lt_of_ciInf_lt hs
  exact ⟨c, hc, h⟩

theorem le_infDist (T : Ω) (E : IntermediateField k Ω) {s : ℝ≥0} (h : ∀ c ∈ E, s ≤ w (T - c)) :
    s ≤ LocalMonomialization.infDist w T E := by
  have : Nonempty E := ⟨0⟩
  unfold LocalMonomialization.infDist; exact le_ciInf fun c => h c c.2

theorem infDist_le_infDist_of_le (T : Ω) {E E' : IntermediateField k Ω} (h : E ≤ E') :
    LocalMonomialization.infDist w T E' ≤ LocalMonomialization.infDist w T E :=
  le_infDist w T E fun _ hc => infDist_le_valuation_sub w T E' (h hc)

theorem infDist_eq_of_forall_memClosure (T : Ω) {F E : IntermediateField k Ω} (hFE : F ≤ E)
    (hE : ∀ c ∈ E, MemClosure w F c) : LocalMonomialization.infDist w T E = LocalMonomialization.infDist w T F := by
  refine le_antisymm (infDist_le_infDist_of_le w T hFE) (le_infDist w T E fun c hc => ?_)
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hpos : 0 < LocalMonomialization.infDist w T F := lt_of_le_of_lt zero_le hlt
  obtain ⟨d, hd, hcd⟩ := hE c hc _ hpos
  have : T - d = (T - c) + (c - d) := by ring
  have h2 := infDist_le_valuation_sub w T F hd
  rw [this] at h2
  exact absurd (h2.trans_lt (w.map_add_lt hlt hcd)) (lt_irrefl _)

end

section
variable (w)

theorem henselizationIsImmediateIdempotent : HenselizationIsImmediateIdempotent k Ω w := by
  intro F
  refine ⟨⟨henselization w F, rfl⟩, self_subset_henselization w F, fun L hL => henselization_subset_henselization w F hL, fun E hE => ?_⟩
  have hEF : ∀ c ∈ E, c ∈ Desingularization.henselization w F := fun c hc => hE.subset hc
  refine ⟨?_, ?_, fun T => ?_⟩
  · intro a ha ha0
    have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)
    exact ((mem_henselization_iff w F).1 (hEF a ha)).2 _ hwa
  · exact Set.Subset.antisymm ((henselization_subset_henselization w F hE.subset).trans hE.symm.subset)
      (self_subset_henselization w E)
  · exact infDist_eq_of_forall_memClosure w T (fun c hc => hE.symm.subset (self_subset_henselization w F hc))
      (fun c hc => ((mem_henselization_iff w F).1 (hEF c hc)).2)

end

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance
