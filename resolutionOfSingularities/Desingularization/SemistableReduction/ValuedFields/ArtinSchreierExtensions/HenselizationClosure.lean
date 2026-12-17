import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable {F : IntermediateField k Ω}

theorem mem_closure_of_mem {a : Ω} (h : a ∈ F) : MemAlgebraicClosure w F a :=
  fun ε hε => ⟨a, h, by rw [sub_self, map_zero]; exact hε⟩

theorem mem_closure_add {a b : Ω} (ha : MemAlgebraicClosure w F a) (hb : MemAlgebraicClosure w F b) : MemAlgebraicClosure w F (a + b) := by
  intro ε hε
  obtain ⟨c, hc, hac⟩ := ha ε hε
  obtain ⟨d, hd, hbd⟩ := hb ε hε
  refine ⟨c + d, F.add_mem hc hd, ?_⟩
  have e : a + b - (c + d) = (a - c) + (b - d) := by ring
  rw [e]
  exact w.map_add_lt hac hbd

theorem exists_radius_pos (A B ε : ℝ≥0) (hε : 0 < ε) : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
    ∀ x y : ℝ≥0, x < δ → y < δ → A * y + x * B + x * y < ε := by
  have hS : (0 : ℝ≥0) < A + B + 1 := by positivity
  set δ := min 1 (ε / (A + B + 1)) with hδ
  refine ⟨δ, lt_min one_pos (div_pos hε hS), min_le_left _ _, ?_⟩
  intro x y hx hy
  have hd : δ * (A + B + 1) ≤ ε := by
    calc δ * (A + B + 1) ≤ ε / (A + B + 1) * (A + B + 1) := by
          gcongr; exact min_le_right _ _
      _ = ε := div_mul_cancel₀ _ hS.ne'
  have hy1 : y ≤ 1 := hy.le.trans (min_le_left _ _)
  have h1 : A * y ≤ A * δ := by gcongr
  have h2 : x * B ≤ δ * B := by gcongr
  have h3 : x * y < δ := by
    calc x * y ≤ x * 1 := by gcongr
      _ < δ := by rw [mul_one]; exact hx
  calc A * y + x * B + x * y < A * δ + δ * B + δ :=
        add_lt_add_of_le_of_lt (add_le_add h1 h2) h3
    _ = δ * (A + B + 1) := by ring
    _ ≤ ε := hd

theorem mem_closure_mul {a b : Ω} (ha : MemAlgebraicClosure w F a) (hb : MemAlgebraicClosure w F b) : MemAlgebraicClosure w F (a * b) := by
  intro ε hε
  obtain ⟨δ, hδ, -, hδε⟩ := exists_radius_pos (w a) (w b) ε hε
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

theorem mem_closure_inv {a : Ω} (ha : MemAlgebraicClosure w F a) : MemAlgebraicClosure w F a⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; rw [inv_zero]; exact mem_closure_of_mem F.zero_mem
  intro ε hε
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h0)
  obtain ⟨c, hc, hac⟩ := ha (min (w a) (ε * (w a * w a))) (lt_min hwa (by positivity))
  have hwc : w c = w a := by
    have e : c = a - (a - c) := by ring
    rw [e]
    exact w.map_sub_eq_of_lt_left (hac.trans_le (min_le_left _ _))
  have hc0 : c ≠ 0 := by
    intro h; rw [h, map_zero] at hwc; exact hwa.ne' hwc.symm
  refine ⟨c⁻¹, F.inv_mem hc, ?_⟩
  rw [inv_sub_inv h0 hc0, map_div₀, map_mul, hwc, Valuation.map_sub_swap,
    div_lt_iff₀ (mul_pos hwa hwa)]
  exact hac.trans_le (min_le_right _ _)

theorem mem_closure_trans {L : IntermediateField k Ω} {a : Ω} (hL : ∀ b ∈ L, MemAlgebraicClosure w F b)
    (ha : MemAlgebraicClosure w L a) : MemAlgebraicClosure w F a := by
  intro ε hε
  obtain ⟨c, hc, hac⟩ := ha ε hε
  obtain ⟨d, hd, hcd⟩ := hL c hc ε hε
  refine ⟨d, hd, ?_⟩
  have e : a - d = (a - c) + (c - d) := by ring
  rw [e]
  exact w.map_add_lt hac hcd

end

section
variable (w) (F : IntermediateField k Ω)

theorem mem_henselization {a : Ω} : a ∈ henselization w F ↔ IsSeparable F a ∧ MemAlgebraicClosure w F a := Iff.rfl

theorem isSeparable_of_mem {a : Ω} (h : a ∈ F) : IsSeparable F a :=
  isSeparable_algebraMap (⟨a, h⟩ : F)

theorem self_subset_henselization : (F : Set Ω) ⊆ henselization w F :=
  fun _ ha => (mem_henselization w F).2 ⟨isSeparable_of_mem F ha, mem_closure_of_mem ha⟩

def henselizationField : IntermediateField k Ω where
  carrier := henselization w F
  mul_mem' {a b} ha hb := by
    rw [mem_henselization] at ha hb ⊢; exact ⟨Field.isSeparable_mul ha.1 hb.1, mem_closure_mul ha.2 hb.2⟩
  one_mem' := self_subset_henselization w F F.one_mem
  add_mem' {a b} ha hb := by
    rw [mem_henselization] at ha hb ⊢; exact ⟨Field.isSeparable_add ha.1 hb.1, mem_closure_add ha.2 hb.2⟩
  zero_mem' := self_subset_henselization w F F.zero_mem
  algebraMap_mem' c := self_subset_henselization w F (F.algebraMap_mem c)
  inv_mem' a ha := by
    rw [mem_henselization] at ha ⊢; exact ⟨Field.isSeparable_inv ha.1, mem_closure_inv ha.2⟩

@[simp] theorem coe_henselizationField : ((henselizationField w F : IntermediateField k Ω) : Set Ω) = henselization w F := rfl

theorem isSeparable_of_sub {L : IntermediateField k Ω} (hL : (L : Set Ω) ⊆ henselization w F) {a : Ω}
    (ha : IsSeparable L a) : IsSeparable F a := by
  let S := separableClosure F Ω
  let φ : L →+* S :=
    { toFun := fun x => ⟨x, (mem_separableClosure_iff).2 ((mem_henselization w F).1 (hL x.2)).1⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hS : IsSeparable S a := by
    refine Polynomial.Separable.of_dvd (Polynomial.Separable.map ha (f := φ)) (minpoly.dvd S a ?_)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap S Ω).comp φ = algebraMap L Ω := by ext x; rfl
    rw [hc, ← Polynomial.aeval_def, minpoly.aeval]
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable (F := F) (E := S) hS

theorem henselization_subset {L : IntermediateField k Ω} (hL : (L : Set Ω) ⊆ henselization w F) :
    henselization w L ⊆ henselization w F := by
  intro a ha
  rw [mem_henselization] at ha ⊢
  exact ⟨isSeparable_of_sub w F hL ha.1,
    mem_closure_trans (fun b hb => ((mem_henselization w F).1 (hL hb)).2) ha.2⟩

end

section
variable (w)

theorem dist_le (T : Ω) (E : IntermediateField k Ω) {c : Ω} (hc : c ∈ E) :
    LocalUniformization.dist w T E ≤ w (T - c) := by
  unfold LocalUniformization.dist
  exact ciInf_le' (fun c : E => w (T - c)) ⟨c, hc⟩

theorem exists_lt_of_dist_lt (T : Ω) (E : IntermediateField k Ω) {s : ℝ≥0}
    (hs : LocalUniformization.dist w T E < s) : ∃ c ∈ E, w (T - c) < s := by
  have : Nonempty E := ⟨0⟩
  unfold LocalUniformization.dist at hs
  obtain ⟨⟨c, hc⟩, h⟩ := exists_lt_of_ciInf_lt hs
  exact ⟨c, hc, h⟩

theorem le_dist (T : Ω) (E : IntermediateField k Ω) {s : ℝ≥0} (h : ∀ c ∈ E, s ≤ w (T - c)) :
    s ≤ LocalUniformization.dist w T E := by
  have : Nonempty E := ⟨0⟩
  unfold LocalUniformization.dist
  exact le_ciInf fun c => h c c.2

theorem dist_antitone (T : Ω) {E E' : IntermediateField k Ω} (h : E ≤ E') :
    LocalUniformization.dist w T E' ≤ LocalUniformization.dist w T E :=
  le_dist w T E fun _ hc => dist_le w T E' (h hc)

theorem dist_eq_of_mem_closure (T : Ω) {F E : IntermediateField k Ω} (hFE : F ≤ E)
    (hE : ∀ c ∈ E, MemAlgebraicClosure w F c) : LocalUniformization.dist w T E = LocalUniformization.dist w T F := by
  refine le_antisymm (dist_antitone w T hFE) (le_dist w T E fun c hc => ?_)
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hpos : 0 < LocalUniformization.dist w T F := lt_of_le_of_lt zero_le hlt
  obtain ⟨d, hd, hcd⟩ := hE c hc _ hpos
  have e : T - d = (T - c) + (c - d) := by ring
  have h2 := dist_le w T F hd
  rw [e] at h2
  exact absurd (h2.trans_lt (w.map_add_lt hlt hcd)) (lt_irrefl _)

end

section
variable (w)

theorem henselization_isHenselian_of_closure : HenselizationUniversalProperty k Ω w := by
  intro F
  refine ⟨⟨henselizationField w F, rfl⟩, self_subset_henselization w F, fun L hL => henselization_subset w F hL, fun E hE => ?_⟩
  have hEF : ∀ c ∈ E, c ∈ henselization w F := fun c hc => hE.subset hc
  refine ⟨?_, ?_, fun T => ?_⟩
  · intro a ha ha0
    have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)
    exact ((mem_henselization w F).1 (hEF a ha)).2 _ hwa
  · exact Set.Subset.antisymm ((henselization_subset w F hE.subset).trans hE.symm.subset)
      (self_subset_henselization w E)
  · exact dist_eq_of_mem_closure w T (fun c hc => hE.symm.subset (self_subset_henselization w F hc))
      (fun c hc => ((mem_henselization w F).1 (hEF c hc)).2)

end

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure
