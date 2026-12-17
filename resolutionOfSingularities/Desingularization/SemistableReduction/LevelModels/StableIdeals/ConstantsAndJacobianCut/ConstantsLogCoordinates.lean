import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.FieldSubalgebra
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem hasConstants_and_ranks_eq_zero_of_one_mem {R : Subalgebra vk.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (h1 : (1 : K) ∈ πR) :
    ContainsConstants R ∧ C.m = 0 ∧ C.r = 0 := by
  obtain ⟨ϖ, h0, hlt, hrad⟩ := C.bdry
  have h2 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R πR := ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  rw [hrad] at h2
  obtain ⟨-, n, hn⟩ := h2
  rw [one_pow] at hn
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show (1 : K) ∈ Submodule.span R {algebraMap k K ϖ} from hn)
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap k K ϖ) := by
    refine ⟨R.algebraMap_mem (⟨ϖ, hlt.le⟩ : vk.integer), (map_ne_zero _).2 h0, ?_⟩
    have h3 : (algebraMap k K ϖ)⁻¹ = r := by
      rw [Subalgebra.smul_def, smul_eq_mul] at hr; exact (eq_inv_of_mul_eq_one_left hr).symm
    rw [h3]; exact r.2
  have hm : C.m = 0 := by
    by_contra hm0
    have hpos : 0 < C.m := Nat.pos_of_ne_zero hm0
    have hmem : algebraMap k K ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
      rw [C.maxl]
      refine Submodule.subset_span (Or.inl ⟨(ϖ, 0), ?_, h0, ?_, ?_⟩)
      · intro s
        have e : (ϖ * ((∏ i, C.t s i ^ ((0 : Fin C.r → ℤ) i) : kˣ) : k)) = ϖ := by simp
        show vk (ϖ * ((∏ i, C.t s i ^ ((0 : Fin C.r → ℤ) i) : kˣ) : k)) ≤ 1
        rw [e]; exact hlt.le
      · intro h
        have h3 : vk (ϖ⁻¹ * ((∏ i, C.t ⟨0, hpos⟩ i ^ ((-(0 : Fin C.r → ℤ)) i) : kˣ) : k)) ≤ 1 := h ⟨0, hpos⟩
        have e : (ϖ⁻¹ * ((∏ i, C.t ⟨0, hpos⟩ i ^ ((-(0 : Fin C.r → ℤ)) i) : kˣ) : k)) = ϖ⁻¹ := by simp
        rw [e, map_inv₀] at h3
        have hv0 : 0 < vk ϖ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).mpr h0)
        exact absurd h3 (not_le.2 ((one_lt_inv₀ hv0).2 hlt))
      · simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]
    exact hmem.2 hU
  exact ⟨hasConstants_of_isUnitIn_algebraMap R hlt hU, hm, (C.hor hm).1⟩

theorem radical_eq_of_one_mem_spanIn {R : Subalgebra k K} {S : Set K} (h : (1 : K) ∈ Desingularization.LogRegularModels.spanIn R S) : Desingularization.LogRegularModels.radical R S = (R : Set K) := by
  ext f
  refine ⟨fun hf => hf.1, fun hf => ⟨hf, 1, ?_⟩⟩
  rw [pow_one]
  have h2 := Submodule.smul_mem (Submodule.span R S) (⟨f, hf⟩ : R) h
  rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at h2
  exact h2

theorem radical_eq_of_one_mem_spanIn_over_integer {R : Subalgebra vk.integer K} {S : Set K} (h : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R S = (R : Set K) := by
  ext f
  refine ⟨fun hf => hf.1, fun hf => ⟨hf, 1, ?_⟩⟩
  rw [pow_one]
  have h2 := Submodule.smul_mem (Submodule.span R S) (⟨f, hf⟩ : R) h
  rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at h2
  exact h2

theorem isUnitIn_algebraMap_mul_iff {R : Subalgebra vk.integer K} (hk : ContainsConstants R) {c : k} (hc : c ≠ 0) {x : K} :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap k K c * x) ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x := by
  have hcK : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc
  have hci : (algebraMap k K c)⁻¹ ∈ R := by rw [← map_inv₀]; exact hk _
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, right_ne_zero_of_mul h2, ?_⟩
    · have : x = (algebraMap k K c)⁻¹ * (algebraMap k K c * x) := by field_simp
      rw [this]; exact R.mul_mem hci h1
    · have : x⁻¹ = algebraMap k K c * (algebraMap k K c * x)⁻¹ := by
        have := right_ne_zero_of_mul h2
        field_simp
      rw [this]; exact R.mul_mem (hk c) h3
  · rintro ⟨h1, h2, h3⟩
    exact ⟨R.mul_mem (hk c) h1, mul_ne_zero hcK h2, by rw [mul_inv]; exact R.mul_mem hci h3⟩

theorem algebraMap_mul_mem_nonUnits {R : Subalgebra vk.integer K} (hk : ContainsConstants R) {c : k} (hc : c ≠ 0) {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    algebraMap k K c * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R :=
  ⟨R.mul_mem (hk c) hx.1, fun h => hx.2 ((isUnitIn_algebraMap_mul_iff hk hc).1 h)⟩

noncomputable def toConstantsLogCoord {R : Subalgebra vk.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (hk : ContainsConstants R) (hm : C.m = 0) (hr : C.r = 0)
    (h1 : (1 : K) ∈ πR) : Desingularization.LogRegularModels.LogCoordinates (toSubalgebraOfConstants R hk) πR where
  r := 0
  c := C.c
  d := C.d
  e := fun i => i.elim0
  Q := ⊥
  y := C.y
  W := C.W
  fg := (AddSubmonoid.fg_iff _).2 ⟨∅, AddSubmonoid.closure_empty, Set.finite_empty⟩
  sat := fun a n _ _ => AddSubmonoid.mem_bot.2 (Subsingleton.elim _ _)
  gen := eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _
  maxl := by
    haveI : IsEmpty (Fin C.m) := by rw [hm]; infer_instance
    rw [nonUnits_toFieldSubalgebra, spanIn_toFieldSubalgebra, C.maxl]
    congr 2
    ext f
    constructor
    · rintro ⟨q, -, -, hn, -⟩; exact absurd (fun s => isEmptyElim s) hn
    · rintro ⟨a, -, hne, -⟩; exact absurd (Subsingleton.elim a 0) hne
  res := by
    refine ⟨fun p hp => ?_, fun f hf => ?_⟩
    · obtain ⟨c, hc, hP⟩ := exists_C_mul_isPrimitive (vk := vk) p hp
      have h2 := C.res.1 _ hP
      rw [map_mul, MvPolynomial.aeval_C] at h2
      exact (isUnitIn_algebraMap_mul_iff hk hc).1 h2
    · obtain ⟨q, hq, hmem⟩ := C.res.2 f hf
      exact ⟨q, ne_zero_of_isPrimitive hq, hmem⟩
  sep := fun f hf => by
    obtain ⟨q, -, h2, h3⟩ := C.sep f hf
    exact ⟨q, h2, h3⟩
  dim := by have h2 := C.dim; rw [hr] at h2; exact h2
  bdry := by
    refine ⟨0, zero_mem _, fun a _ => ⟨0, AddSubmonoid.mem_bot.2 (Subsingleton.elim _ _)⟩, ?_⟩
    rw [radical_eq_of_one_mem_spanIn (Submodule.subset_span h1), radical_eq_of_one_mem_spanIn (Submodule.subset_span (by simp))]

noncomputable def ofConstantsLogCoord {R : Subalgebra vk.integer K} {πR : Set K} (hk : ContainsConstants R) (C' : Desingularization.LogRegularModels.LogCoordinates (toSubalgebraOfConstants R hk) πR) (hr : C'.r = 0)
    (h1 : (1 : K) ∈ πR) {ϖ : k} (h0 : ϖ ≠ 0) (hlt : vk ϖ < 1) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR where
  r := 0
  c := C'.c
  d := C'.d
  m := 0
  e := fun i => i.elim0
  t := fun s => s.elim0
  y := C'.y
  W := C'.W
  hor := fun _ => ⟨rfl, hk⟩
  sharp := fun q _ _ _ => Subsingleton.elim _ _
  maxl := by
    haveI : IsEmpty (Fin C'.r) := by rw [hr]; infer_instance
    have h2 := C'.maxl
    rw [nonUnits_toFieldSubalgebra, spanIn_toFieldSubalgebra] at h2
    rw [h2]
    congr 2
    ext f
    constructor
    · rintro ⟨a, -, hne, -⟩; exact absurd (Subsingleton.elim a 0) hne
    · rintro ⟨q, -, -, hn, -⟩; exact absurd (fun s => s.elim0) hn
  res := by
    refine ⟨fun p hp => C'.res.1 p (ne_zero_of_isPrimitive hp), fun f hf => ?_⟩
    obtain ⟨q, hq, hmem⟩ := C'.res.2 f hf
    obtain ⟨c, hc, hP⟩ := exists_C_mul_isPrimitive (vk := vk) q hq
    refine ⟨_, hP, ?_⟩
    rw [map_mul, MvPolynomial.aeval_C]
    exact algebraMap_mul_mem_nonUnits hk hc hmem
  sep := fun f hf => by
    obtain ⟨q, h2, h3⟩ := C'.sep f hf
    have hq : q ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at h3
      exact h3.2.1 rfl
    obtain ⟨c, hc, hP⟩ := exists_C_mul_isPrimitive (vk := vk) q hq
    refine ⟨_, hP.1, ?_, ?_⟩
    · rw [map_mul, MvPolynomial.aeval_C]; exact algebraMap_mul_mem_nonUnits hk hc h2
    · rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C]; exact (isUnitIn_algebraMap_mul_iff hk hc).2 h3
  dim := by have h2 := C'.dim; rw [hr] at h2; exact h2
  bdry := by
    refine ⟨ϖ, h0, hlt, ?_⟩
    rw [radical_eq_of_one_mem_spanIn_over_integer (Submodule.subset_span h1)]
    refine (radical_eq_of_one_mem_spanIn_over_integer ?_).symm
    have h2 := Submodule.smul_mem (Submodule.span R {algebraMap k K ϖ}) (⟨_, (isUnitIn_algebraMap_of_ne_zero hk h0).2.2⟩ : R)
      (Submodule.subset_span (Set.mem_singleton _))
    rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ (isUnitIn_algebraMap_of_ne_zero hk h0).2.1] at h2
    exact h2

end Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra
