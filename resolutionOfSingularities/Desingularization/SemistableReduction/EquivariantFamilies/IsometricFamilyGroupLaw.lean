import Desingularization.SemistableReduction.EquivariantFamilies.HenselizationTranscendenceDegree
open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction
universe u

variable {k : Type u} {Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {m : ℕ} {b : Fin m → Ω}

theorem mem_sup_adjoin_range_of_mem (K : IntermediateField k Ω) {n : ℕ} (x : Fin n → Ω) {f : Ω} (hf : f ∈ K) :
    f ∈ K ⊔ adjoin k (range x) := (le_sup_left : K ≤ K ⊔ adjoin k (range x)) hf

theorem isGradedTrivial_of_isGaussTuple_of_apply_eq_self {Φ : IsometricFamily K a} {Φ' : IsometricFamily (adjoinTuple K b) a} {r : Fin m → ℝ≥0}
    (hbK : IsGaussTuple (normValuation Ω) K.val b r) (h1 : ∀ f ∈ K, Φ'.g f = Φ.g f) (h2 : ∀ i, Φ'.g (b i) = b i)
    (hT : Φ.IsGradedTrivial) : Φ'.IsGradedTrivial := by
  have hM1 : K ≤ adjoinTuple K b := le_sup_left
  have hS := sameGraded_of_isGaussTuple_of_eq_on_tuple hM1 (mem_sup_adjoin_range_self K b) le_rfl hbK (χ₁ := (adjoinTuple K b).val)
    (χ₂ := (Φ'.g : Ω →ₐ[k] Ω).comp (adjoinTuple K b).val) (fun _ => rfl)
    (fun f hf => by
      change ‖Φ'.g f - f‖ < ‖(f : Ω)‖
      rw [h1 f f.2]
      exact hT f f.2 (by simpa using hf))
    (fun i => (h2 i).symm)
  intro f hf hf0
  have := hS ⟨f, hf⟩ (fun h => hf0 (congrArg Subtype.val h))
  exact this

theorem isGroupLaw_of_isGaussTuple_of_apply_eq_self {Φ : IsometricFamily K a} {Φ' : IsometricFamily (adjoinTuple K b) a} {r : Fin m → ℝ≥0}
    (hbK : IsGaussTuple (normValuation Ω) K.val b r) (h1 : ∀ f ∈ K, Φ'.g f = Φ.g f) (h2 : ∀ i, Φ'.g (b i) = b i)
    (hP : Φ.IsGroupLaw) : Φ'.IsGroupLaw := by
  obtain ⟨c, hc, hlaw⟩ := hP
  have hM1 : K ≤ adjoinTuple K b := le_sup_left
  let ι : K →ₐ[k] adjoinTuple K b := IntermediateField.inclusion hM1
  refine ⟨fun i => ι (c i), hc, fun a' a'' hG Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ => ?_⟩
  obtain ⟨j₁, hj₁, hj₁K, hj₁a, hQ₁'⟩ := hQ₁
  obtain ⟨j₂, hj₂, hj₂K, hj₂a, hQ₂'⟩ := hQ₂
  obtain ⟨j₃, hj₃, hj₃K, hj₃a, hQ₃'⟩ := hQ₃
  simp only [↓reduceIte] at hQ₁' hQ₂' hQ₃'
  have hN := hlaw a' a'' (isGaussTuple_of_le hM1 hG) (Q₁.comp ι) (Q₂.comp ι) (Q₃.comp ι)
    ⟨j₁, hj₁, fun f => hj₁K (ι f), hj₁a, fun f => by
      simp only [↓reduceIte]; rw [AlgHom.comp_apply, hQ₁' (ι f)]; exact congrArg j₁ (h1 f f.2)⟩
    ⟨j₂, hj₂, fun f => hj₂K (ι f), hj₂a, fun f => by
      simp only [↓reduceIte]; rw [AlgHom.comp_apply, hQ₂' (ι f)]; exact congrArg j₂ (h1 f f.2)⟩
    ⟨j₃, hj₃, fun f => hj₃K (ι f), hj₃a, fun f => by
      simp only [↓reduceIte]; rw [AlgHom.comp_apply, hQ₃' (ι f)]; exact congrArg j₃ (h1 f f.2)⟩
  obtain ⟨θ, hθ, hθN⟩ := hN
  have hQ₂iso : ∀ x, ‖Q₂ x‖ = ‖(x : Ω)‖ := fun x => by rw [hQ₂', hj₂, Φ'.iso]
  have hbQ : ∀ i, Q₂ ⟨b i, mem_sup_adjoin_range_self K b i⟩ = Q₃ ⟨b i, mem_sup_adjoin_range_self K b i⟩ := by
    intro i
    rw [hQ₂', hQ₃']
    change j₂ (Φ'.g (b i)) = j₃ (Φ'.g (b i))
    rw [h2 i]
    have e2 : j₂ (b i) = Q₁ ⟨b i, mem_sup_adjoin_range_self K b i⟩ := hj₂K ⟨b i, mem_sup_adjoin_range_self K b i⟩
    have e3 : j₃ (b i) = b i := hj₃K ⟨b i, mem_sup_adjoin_range_self K b i⟩
    rw [e2, e3, hQ₁']
    change j₁ (Φ'.g (b i)) = b i
    rw [h2 i]
    exact hj₁K ⟨b i, mem_sup_adjoin_range_self K b i⟩
  exact ⟨θ, hθ, norm_sub_le_mul_of_isGaussTuple_of_eq_on_tuple hM1 (mem_sup_adjoin_range_self K b) le_rfl hbK hQ₂iso hθ (fun f => hθN f) hbQ⟩

theorem exists_isometricFamily_extend_adjoinTuple (hB : LargeField k Ω) (hH : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω (normValuation Ω))
    (hK : Algebra.trdeg k K < Cardinal.aleph0) {r : Fin m → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val b r) (Φ : IsometricFamily K a) :
    ∃ Φ' : IsometricFamily (adjoinTuple K b) a, (∀ f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a), Φ'.g f = Φ.g f) ∧
      (∀ i, Φ'.g (b i) = b i) ∧ (Φ.IsGroupLaw → Φ'.IsGroupLaw) ∧ (Φ.IsGradedTrivial → Φ'.IsGradedTrivial) := by
  obtain ⟨E, hE⟩ := (hH (adjoinTuple K a)).1
  have hKaE : adjoinTuple K a ≤ E := fun z hz => by
    rw [← SetLike.mem_coe, hE]; exact (hH (adjoinTuple K a)).2.1 hz
  have hbE : IsGaussTuple (normValuation Ω) E.val b r := isGaussTuple_of_dense hb (fun z hz ε hε => by
    rw [← SetLike.mem_coe, hE] at hz
    obtain ⟨c, hc, hzc⟩ := hz.2 ⟨ε, hε.le⟩ (NNReal.coe_pos.1 hε)
    refine ⟨c, hc, ?_⟩
    rw [normValuation_apply] at hzc
    exact (NNReal.coe_lt_coe.2 hzc : _))
  have hgE : ∀ z ∈ E, Φ.g z ∈ E := fun z hz => by
    have : Φ.g z ∈ Φ.g '' Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := ⟨z, by rw [← hE]; exact hz, rfl⟩
    rw [Φ.hens_eq, ← hE] at this; exact this
  have hgE' : ∀ y ∈ E, ∃ z ∈ E, Φ.g z = y := fun y hy => by
    have : y ∈ Φ.g '' Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := by rw [Φ.hens_eq, ← hE]; exact hy
    obtain ⟨z, hz, rfl⟩ := this
    exact ⟨z, by rw [← SetLike.mem_coe, hE]; exact hz, rfl⟩
  let φ : E →ₐ[k] Ω := (Φ.g : Ω →ₐ[k] Ω).comp E.val
  have hφ : ∀ x, ‖φ x‖ = ‖(x : Ω)‖ := fun x => Φ.iso x
  have hbφ : IsGaussTuple (normValuation Ω) φ b r := isGaussTuple_of_map_mem (fun x => hgE x x.2) hbE
  set Y := E ⊔ adjoin k (range b) with hYdef
  have hY1 : E ≤ Y := le_sup_left
  obtain ⟨ψ, hψE, hψb, hψ⟩ := exists_isometric_extension_of_isGaussTuple hY1 (mem_sup_adjoin_range_self E b) le_rfl hr hbE hφ hbφ
  have htr : Algebra.trdeg k Y < Cardinal.aleph0 := by
    have hl : Algebra.trdeg k (adjoinTuple (adjoinTuple K a) b) < Cardinal.aleph0 :=
      trdeg_sup_adjoin_range_finite _ (trdeg_sup_adjoin_range_finite _ hK a) b
    have hlY : adjoinTuple (adjoinTuple K a) b ≤ Y := sup_le (hKaE.trans hY1) le_sup_right
    refine trdeg_finite_of_isIntegral hlY (isIntegral_of_mem_sup_adjoin _ E b (mem_sup_adjoin_range_self _ b) fun z hz => ?_) hl
    rw [← SetLike.mem_coe, hE] at hz
    exact isIntegral_of_le le_sup_left hz.1.isIntegral
  obtain ⟨j, hj, hjψ⟩ := hB.ext Y htr ψ hψ
  have hjE : ∀ z ∈ E, j z = Φ.g z := fun z hz => by
    have := hjψ ⟨z, hY1 hz⟩
    rw [this]; exact hψE ⟨z, hz⟩
  have hjb : ∀ i, j (b i) = b i := fun i => (hjψ ⟨b i, mem_sup_adjoin_range_self E b i⟩).trans (hψb i)
  have hja : ∀ i, j (a i) = a i := fun i => by
    rw [hjE _ (hKaE (mem_sup_adjoin_range_self K a i)), Φ.apply_param i]
  have hYm : Y.map (j : Ω →ₐ[k] Ω) = Y := by
    apply le_antisymm
    · rw [IntermediateField.map_le_iff_le_comap]
      refine sup_le (fun z hz => ?_) (adjoin_le_iff.2 ?_)
      · show j z ∈ Y
        rw [hjE z hz]; exact hY1 (hgE z hz)
      · rintro _ ⟨i, rfl⟩
        show j (b i) ∈ Y
        rw [hjb i]; exact mem_sup_adjoin_range_self E b i
    · refine sup_le (fun y hy => ?_) (adjoin_le_iff.2 ?_)
      · obtain ⟨z, hz, rfl⟩ := hgE' y hy
        exact (IntermediateField.mem_map _).2 ⟨z, hY1 hz, hjE z hz⟩
      · rintro _ ⟨i, rfl⟩
        exact (IntermediateField.mem_map _).2 ⟨b i, mem_sup_adjoin_range_self E b i, hjb i⟩
  obtain ⟨E', hE'⟩ := (hH (adjoinTuple (adjoinTuple K b) a)).1
  have hXY : Desingularization.henselization (normValuation Ω) (adjoinTuple (adjoinTuple K b) a) = Desingularization.henselization (normValuation Ω) Y := by
    apply le_antisymm ((hH Y).2.2.1 _ ?_) ((hH _).2.2.1 _ ?_)
    · have hle : adjoinTuple (adjoinTuple K b) a ≤ Y :=
        sup_le (sup_le ((le_sup_left : K ≤ adjoinTuple K a).trans (hKaE.trans hY1)) le_sup_right)
          (((le_sup_right : adjoin k (range a) ≤ adjoinTuple K a).trans hKaE).trans hY1)
      exact fun z hz => (hH Y).2.1 (hle hz)
    · have hKa : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K b) a :=
        sup_le ((le_sup_left : K ≤ adjoinTuple K b).trans le_sup_left) le_sup_right
      have hEE' : (E : Set Ω) ⊆ Desingularization.henselization (normValuation Ω) (adjoinTuple (adjoinTuple K b) a) := by
        rw [hE]
        exact (hH _).2.2.1 _ fun z hz => (hH _).2.1 (hKa hz)
      have hYE' : Y ≤ E' := sup_le (fun z hz => by rw [← SetLike.mem_coe, hE']; exact hEE' hz)
        (adjoin_le_iff.2 (by
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, ← SetLike.mem_coe, hE']
          exact (hH _).2.1 ((le_sup_left : adjoinTuple K b ≤ adjoinTuple (adjoinTuple K b) a) (mem_sup_adjoin_range_self K b i))))
      intro z hz; rw [← hE']; exact hYE' hz
  refine ⟨⟨j, hj, hja, by rw [hXY]; exact image_henselization_eq_of_map_eq j hj Y hYm⟩,
    fun f hf => hjE f (by rw [← SetLike.mem_coe, hE]; exact hf), hjb, ?_, ?_⟩
  · exact isGroupLaw_of_isGaussTuple_of_apply_eq_self (isGaussTuple_of_le le_sup_left hb) (fun f hf => hjE f (hKaE (mem_sup_adjoin_range_of_mem K a hf))) hjb
  · exact isGradedTrivial_of_isGaussTuple_of_apply_eq_self (isGaussTuple_of_le le_sup_left hb) (fun f hf => hjE f (hKaE (mem_sup_adjoin_range_of_mem K a hf))) hjb

end Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
