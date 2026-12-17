import Foliation.AllRanks.Local.TerminalCase.NewBoundaryCompletion
import Foliation.AllRanks.Local.TerminalCase.AnchorPreservesResidueField

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Curves.LocalToGlobal GradedData TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {S : StrictHenselianSetting k Ω E} {n ρ : ℕ}

theorem isUnit_iff_isUnitIn (T : Subalgebra k E) (a : T) : IsUnit a ↔ IsUnitIn T (a : E) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_left_inv
    have h1 : (b : E) * (a : E) = 1 := congrArg Subtype.val hb
    have ha0 : (a : E) ≠ 0 := by rintro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    refine ⟨a.2, ha0, ?_⟩
    rw [inv_eq_of_mul_eq_one_left h1]; exact b.2
  · rintro ⟨-, h0, hinv⟩
    exact ⟨⟨a, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩

theorem mem_A_iff_of_compat (hC : SameTowerData S D) (x : E) : x ∈ D.A ↔ x ∈ S.affineRing := by rw [hC.A_eq]

theorem mem_pT_iff_of_compat (hC : SameTowerData S D) (a : D.A) (a' : S.affineRing) (h : (a : E) = a') : a ∈ D.supportPrime ↔ a' ∈ S.centrePrime := by
  have := hC.pT_iff (a : E)
  constructor
  · intro ha
    obtain ⟨c, hc, hcp⟩ := this.1 ⟨a, rfl, ha⟩
    have : c = a' := Subtype.ext (hc.trans h)
    rwa [← this]
  · intro ha
    obtain ⟨c, hc, hcp⟩ := this.2 ⟨a', h.symm, ha⟩
    have : c = a := Subtype.ext hc
    rwa [← this]

theorem mem_O_iff_of_compat (hV : D.IsValidWithoutGoodOrDensity n ρ) (hSt : S.IsStandardRings) (hC : SameTowerData S D) (z : E) : z ∈ D.localRing ↔ z ∈ S.localRing := by
  rw [mem_O_iff_frac hV]
  show _ ↔ z ∈ (S.localRing : Set E)
  rw [hSt.localRing_eq]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨⟨a, (mem_A_iff_of_compat hC _).1 a.2⟩, ⟨b, (mem_A_iff_of_compat hC _).1 b.2⟩, ?_, rfl⟩
    rwa [← mem_pT_iff_of_compat hC b _ rfl]
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨⟨a, (mem_A_iff_of_compat hC _).2 a.2⟩, ⟨b, (mem_A_iff_of_compat hC _).2 b.2⟩, ?_, rfl⟩
    rwa [mem_pT_iff_of_compat hC _ b rfl]

theorem intermediateField_mem_adjoin_congr {K1 K2 : IntermediateField k E} (h : K1 = K2) {s t : Set E} (hst : s = t) (z : E) :
    z ∈ IntermediateField.adjoin K1 s ↔ z ∈ IntermediateField.adjoin K2 t := by
  subst h; subst hst; rfl

theorem mem_boundaryNormalization_iff_of_compat (hV : D.IsValidWithoutGoodOrDensity n ρ) (hSt : S.IsStandardRings) (hC : SameTowerData S D) (z : E) :
    z ∈ D.boundaryNormalization ↔ z ∈ S.kummerNormalization := by
  have hO : D.localRing = S.localRing := Subalgebra.ext (mem_O_iff_of_compat hV hSt hC)
  have hint : IsIntegral D.localRing z ↔ IsIntegral S.localRing z := by rw [hO]
  have hset : Set.range D.n = {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      have hi : (i : ℕ) < S.dim := lt_of_lt_of_le (hC.r'_eq ▸ i.2) hSt.numRoots_le
      exact ⟨⟨i, hi⟩, hC.r'_eq ▸ i.2, hC.n_eq i ⟨i, hi⟩ rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨l, hC.r'_eq ▸ hl⟩, hC.n_eq _ l rfl⟩
  have hkn : z ∈ D.adjoinBoundary ↔ z ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} := by
    show z ∈ IntermediateField.adjoin D.K (Set.range D.n) ↔ _
    exact intermediateField_mem_adjoin_congr hC.K_eq hset z
  show (z ∈ (integralClosure D.localRing E).restrictScalars k ∧ z ∈ D.adjoinBoundary.toSubalgebra) ↔ z ∈ (S.kummerNormalization : Set E)
  rw [hSt.kummerNormalization_eq, Subalgebra.mem_restrictScalars, mem_integralClosure_iff,
    IntermediateField.mem_toSubalgebra, hint, hkn]
  exact And.comm

theorem isUnitIn_boundaryNormalization_iff_of_compat (hV : D.IsValidWithoutGoodOrDensity n ρ) (hSt : S.IsStandardRings) (hC : SameTowerData S D) (z : E) :
    IsUnitIn D.boundaryNormalization z ↔ IsUnitIn S.kummerNormalization z := by
  unfold IsUnitIn; rw [mem_boundaryNormalization_iff_of_compat hV hSt hC, mem_boundaryNormalization_iff_of_compat hV hSt hC]

theorem isInMaximalIdeal_boundaryNormalization_iff_of_compat (hV : D.IsValidWithoutGoodOrDensity n ρ) (hSt : S.IsStandardRings) (hC : SameTowerData S D) (z : E) :
    IsInMaximalIdeal D.boundaryNormalization z ↔ IsInMaximalIdeal S.kummerNormalization z := by
  unfold IsInMaximalIdeal; rw [mem_boundaryNormalization_iff_of_compat hV hSt hC, isUnitIn_boundaryNormalization_iff_of_compat hV hSt hC]

theorem ev_eq_zero_of_isInMaximalIdeal (hSt : S.IsStandardRings) {z : E} (hz : IsInMaximalIdeal S.kummerNormalization z) : S.residueEval z = 0 := by
  obtain ⟨hz, hu⟩ := hz
  obtain ⟨hH, hmax⟩ := hSt.strictHenselization_henselian
  obtain ⟨hle, hLI⟩ := hSt.strictHenselization_indEtale
  by_contra hne
  let y : S.strictHenselization := ⟨z, hle hz⟩
  have hy : y ∉ maximalIdeal S.strictHenselization := fun h => hne ((hmax y).1 h)
  have hyu : IsUnit y := by
    by_contra h; exact hy ((mem_maximalIdeal y).2 h)
  letI : Algebra S.kummerNormalization S.strictHenselization := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hloc : IsLocalHom (algebraMap S.kummerNormalization S.strictHenselization) := hLI.1
  have hmap : algebraMap S.kummerNormalization S.strictHenselization ⟨z, hz⟩ = y := rfl
  have hu' : IsUnit (⟨z, hz⟩ : S.kummerNormalization) := hloc.map_nonunit _ (by rw [hmap]; exact hyu)
  exact hu ((isUnit_iff_isUnitIn S.kummerNormalization _).1 hu')

theorem ev_add_of_mem_boundaryNormalization (hSt : S.IsStandardRings) {a b : E} (ha : a ∈ S.kummerNormalization) (hb : b ∈ S.kummerNormalization) :
    S.residueEval (a + b) = S.residueEval a + S.residueEval b := hSt.residueEval_add a (hSt.kummerNormalization_le ha) b (hSt.kummerNormalization_le hb)

theorem ev_mul_of_mem_boundaryNormalization (hSt : S.IsStandardRings) {a b : E} (ha : a ∈ S.kummerNormalization) (hb : b ∈ S.kummerNormalization) :
    S.residueEval (a * b) = S.residueEval a * S.residueEval b := hSt.residueEval_mul a (hSt.kummerNormalization_le ha) b (hSt.kummerNormalization_le hb)

theorem ev_eq_of_isResidue (hV : D.IsValidWithoutGoodOrDensity n ρ) (hSt : S.IsStandardRings) (hC : SameTowerData S D) {z : E} {w : Ω}
    (h : IsResidue D z w) : S.residueEval z = w := by
  obtain ⟨hloc, -⟩ := hV.isNormalized
  obtain ⟨a, b, hb, hm, rfl⟩ := h
  have hab : (a : E) / (b : E) ∈ D.boundaryNormalization := frac_mem_boundaryNormalization hV a b hb
  have hbO : (b : E) ∈ D.boundaryNormalization := coe_A_mem_boundaryNormalization hV b
  have haO : (a : E) ∈ D.boundaryNormalization := coe_A_mem_boundaryNormalization hV a
  have hy0 : S.residueEval (z - (a : E) / (b : E)) = 0 := ev_eq_zero_of_isInMaximalIdeal hSt ((isInMaximalIdeal_boundaryNormalization_iff_of_compat hV hSt hC _).1 hm)
  have hyS : z - (a : E) / (b : E) ∈ S.kummerNormalization := (mem_boundaryNormalization_iff_of_compat hV hSt hC _).1 hm.1
  have habS := (mem_boundaryNormalization_iff_of_compat hV hSt hC _).1 hab
  have hz : z = (z - (a : E) / (b : E)) + (a : E) / (b : E) := by ring
  rw [hz, ev_add_of_mem_boundaryNormalization hSt hyS habS, hy0, zero_add]
  have hb0 : (b : E) ≠ 0 := coe_ne_zero_of_not_mem_pT hV hb
  have hmul : S.residueEval ((a : E) / (b : E)) * S.residueEval (b : E) = S.residueEval (a : E) := by
    rw [← ev_mul_of_mem_boundaryNormalization hSt habS ((mem_boundaryNormalization_iff_of_compat hV hSt hC _).1 hbO), div_mul_cancel₀ _ hb0]
  rw [← hC.ρ_eq a, ← hC.ρ_eq b] at hmul
  rw [eq_div_iff (rho_ne_zero_of_not_mem_pT hV hb)]
  exact hmul

theorem ev_eq_sharpResidue_of_compat (hV : D.IsValidWithoutGoodOrDensity n ρ) (hSt : S.IsStandardRings) (hC : SameTowerData S D) {z : E} (hz : z ∈ D.boundaryNormalization) :
    S.residueEval z = sharpResidue D z := by
  obtain ⟨hloc, -⟩ := hV.isNormalized
  exact ev_eq_of_isResidue hV hSt hC (sharpResidue_spec hV hz)

theorem inSqAddBoundaryIdeal_zero : InSqAddBoundaryIdeal S S.regularParams 0 :=
  ⟨0, 0, fun _ _ => S.kummerNormalization.zero_mem, fun _ => S.kummerNormalization.zero_mem, by simp⟩

theorem inSqAddBoundaryIdeal_add {a b : E} (ha : InSqAddBoundaryIdeal S S.regularParams a) (hb : InSqAddBoundaryIdeal S S.regularParams b) : InSqAddBoundaryIdeal S S.regularParams (a + b) := by
  obtain ⟨c, d, hc, hd, rfl⟩ := ha
  obtain ⟨c', d', hc', hd', rfl⟩ := hb
  refine ⟨c + c', d + d', fun l l' => S.kummerNormalization.add_mem (hc l l') (hc' l l'), fun i => S.kummerNormalization.add_mem (hd i) (hd' i), ?_⟩
  have e : (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then (d + d') i * S.regularParams i else 0) =
      (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then d i * S.regularParams i else 0) +
        ∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then d' i * S.regularParams i else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp [add_mul]
  have e2 : (∑ l, ∑ l', (c + c') l l' * S.regularParams l * S.regularParams l') =
      (∑ l, ∑ l', c l l' * S.regularParams l * S.regularParams l') + ∑ l, ∑ l', c' l l' * S.regularParams l * S.regularParams l' := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l' _ => ?_; simp [add_mul]
  rw [e, e2]; ring

theorem inSqAddBoundaryIdeal_mul_left {r a : E} (hr : r ∈ S.kummerNormalization) (ha : InSqAddBoundaryIdeal S S.regularParams a) : InSqAddBoundaryIdeal S S.regularParams (r * a) := by
  obtain ⟨c, d, hc, hd, rfl⟩ := ha
  refine ⟨fun l l' => r * c l l', fun i => r * d i, fun l l' => S.kummerNormalization.mul_mem hr (hc l l'),
    fun i => S.kummerNormalization.mul_mem hr (hd i), ?_⟩
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' _ => ?_; ring
  · refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> ring

theorem exists_sum_params_of_isInMaximalIdeal (hSt : S.IsStandardRings) {z : E} (hz : IsInMaximalIdeal S.kummerNormalization z) :
    ∃ c : Fin S.dim → E, (∀ l, c l ∈ S.kummerNormalization) ∧ z = ∑ l, c l * S.regularParams l := by
  obtain ⟨hreg, hspan, -⟩ := hSt.kummerNormalization_regular
  have hmem : (⟨z, hz.1⟩ : S.kummerNormalization) ∈ maximalIdeal S.kummerNormalization := by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnitIn]; exact hz.2
  rw [← hspan] at hmem
  have hP : ∀ x ∈ Ideal.span {a : S.kummerNormalization | ∃ i, (a : E) = S.regularParams i},
      ∃ c : Fin S.dim → E, (∀ l, c l ∈ S.kummerNormalization) ∧ (x : E) = ∑ l, c l * S.regularParams l := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi⟩ := hx
      refine ⟨Pi.single i 1, fun l => ?_, ?_⟩
      · by_cases h : l = i
        · subst h; simp [S.kummerNormalization.one_mem]
        · simp [h, S.kummerNormalization.zero_mem]
      · rw [hi]; simp [Pi.single_apply]
    | zero => exact ⟨0, fun _ => S.kummerNormalization.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, ex⟩ := hx
      obtain ⟨c', hc', ey⟩ := hy
      refine ⟨c + c', fun l => S.kummerNormalization.add_mem (hc l) (hc' l), ?_⟩
      simp only [Subalgebra.coe_add, ex, ey, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    | smul r x _ hx =>
      obtain ⟨c, hc, ex⟩ := hx
      refine ⟨fun l => (r : E) * c l, fun l => S.kummerNormalization.mul_mem r.2 (hc l), ?_⟩
      simp only [smul_eq_mul, Subalgebra.coe_mul, ex, Finset.mul_sum, mul_assoc]
  exact hP _ hmem

theorem inSqAddBoundaryIdeal_mul_of_isInMaximalIdeal (hSt : S.IsStandardRings) {a b : E} (ha : IsInMaximalIdeal S.kummerNormalization a) (hb : IsInMaximalIdeal S.kummerNormalization b) :
    InSqAddBoundaryIdeal S S.regularParams (a * b) := by
  obtain ⟨c, hc, rfl⟩ := exists_sum_params_of_isInMaximalIdeal hSt ha
  obtain ⟨c', hc', rfl⟩ := exists_sum_params_of_isInMaximalIdeal hSt hb
  refine ⟨fun l l' => c l * c' l', 0, fun l l' => S.kummerNormalization.mul_mem (hc l) (hc' l'), fun _ => S.kummerNormalization.zero_mem, ?_⟩
  simp only [Pi.zero_apply, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  ring

theorem inSqAddBoundaryIdeal_of_memMaxSqAddBoundary (hV : D.IsValidWithoutGoodOrDensity n ρ) (hSt : S.IsStandardRings) (hC : SameTowerData S D) {z : E} (hz : MemMaxSqAddBoundary D z) :
    InSqAddBoundaryIdeal S S.regularParams z := by
  obtain ⟨hloc, -⟩ := hV.isNormalized
  obtain ⟨w, hw, rfl⟩ := hz
  have hmI : ∀ x ∈ nonunitSpan D, IsInMaximalIdeal D.boundaryNormalization (x : E) := by
    intro x hx
    have : x ∈ maximalIdeal D.boundaryNormalization := by
      refine (Ideal.span_le.2 ?_) hx
      intro a ha; exact (mem_maximalIdeal a).2 ha
    exact ⟨x.2, fun hu => ((mem_maximalIdeal x).1 this) ((isUnit_iff_isUnitIn _ x).2 hu)⟩
  have hOS : ∀ x : D.boundaryNormalization, (x : E) ∈ S.kummerNormalization := fun x => (mem_boundaryNormalization_iff_of_compat hV hSt hC _).1 x.2
  rw [maxSqAddBoundaryIdeal, Submodule.mem_sup] at hw
  obtain ⟨x, hx, y, hy, rfl⟩ := hw
  rw [Subalgebra.coe_add]
  refine inSqAddBoundaryIdeal_add ?_ ?_
  · rw [pow_two] at hx
    refine Submodule.mul_induction_on (C := fun x : D.boundaryNormalization => InSqAddBoundaryIdeal S S.regularParams (x : E)) hx ?_ ?_
    · intro a ha b hb
      show InSqAddBoundaryIdeal S S.regularParams ((a : E) * (b : E))
      exact inSqAddBoundaryIdeal_mul_of_isInMaximalIdeal hSt ((isInMaximalIdeal_boundaryNormalization_iff_of_compat hV hSt hC _).1 (hmI a ha)) ((isInMaximalIdeal_boundaryNormalization_iff_of_compat hV hSt hC _).1 (hmI b hb))
    · intro a b ha hb
      show InSqAddBoundaryIdeal S S.regularParams ((a : E) + (b : E))
      exact inSqAddBoundaryIdeal_add ha hb
  · induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi⟩ := hx
      have hi' : (i : ℕ) < S.dim := lt_of_lt_of_le (hC.r'_eq ▸ i.2) hSt.numRoots_le
      refine ⟨0, Pi.single ⟨i, hi'⟩ 1, fun _ _ => S.kummerNormalization.zero_mem, fun l => ?_, ?_⟩
      · by_cases h : l = ⟨i, hi'⟩
        · subst h; simp [S.kummerNormalization.one_mem]
        · simp [h, S.kummerNormalization.zero_mem]
      · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single ⟨i, hi'⟩]
        · rw [if_pos (hC.r'_eq ▸ i.2)]; simp [← hi, hC.n_eq i ⟨i, hi'⟩ rfl]
        · intro l _ hl; simp [hl]
        · simp
    | zero => exact inSqAddBoundaryIdeal_zero
    | add a b _ _ ha hb => rw [Subalgebra.coe_add]; exact inSqAddBoundaryIdeal_add ha hb
    | smul r a _ ha => rw [smul_eq_mul, Subalgebra.coe_mul]; exact inSqAddBoundaryIdeal_mul_left (hOS r) ha

theorem memMaxSqAddBoundary_zero : MemMaxSqAddBoundary D 0 := ⟨0, (maxSqAddBoundaryIdeal D).zero_mem, rfl⟩

theorem memMaxSqAddBoundary_add {a b : E} (ha : MemMaxSqAddBoundary D a) (hb : MemMaxSqAddBoundary D b) : MemMaxSqAddBoundary D (a + b) := by
  obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨x + y, (maxSqAddBoundaryIdeal D).add_mem hx hy, rfl⟩

theorem memMaxSqAddBoundary_neg {a : E} (ha : MemMaxSqAddBoundary D a) : MemMaxSqAddBoundary D (-a) := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact ⟨-x, (maxSqAddBoundaryIdeal D).neg_mem hx, rfl⟩

theorem memMaxSqAddBoundary_sub {a b : E} (ha : MemMaxSqAddBoundary D a) (hb : MemMaxSqAddBoundary D b) : MemMaxSqAddBoundary D (a - b) := by
  rw [sub_eq_add_neg]; exact memMaxSqAddBoundary_add ha (memMaxSqAddBoundary_neg hb)

theorem memMaxSqAddBoundary_mul_left {r a : E} (hr : r ∈ D.boundaryNormalization) (ha : MemMaxSqAddBoundary D a) : MemMaxSqAddBoundary D (r * a) := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact ⟨⟨r, hr⟩ * x, (maxSqAddBoundaryIdeal D).mul_mem_left _ hx, rfl⟩

theorem memMaxSqAddBoundary_sum {ι : Type*} (s : Finset ι) {f : ι → E} (h : ∀ i ∈ s, MemMaxSqAddBoundary D (f i)) : MemMaxSqAddBoundary D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memMaxSqAddBoundary_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memMaxSqAddBoundary_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_boundaryNormalization_of_memMaxSqAddBoundary {a : E} (ha : MemMaxSqAddBoundary D a) : a ∈ D.boundaryNormalization := by
  obtain ⟨x, -, rfl⟩ := ha; exact x.2

theorem memMaxSqAddBoundary_apply_of_tang (hV : D.IsValidWithoutGoodOrDensity n ρ) {X : Derivation k E E} (hX : Slicing.IsLogDerivation D.boundaryNormalization D.n X) (hT : PreservesMaxIdeal D X)
    {z : E} (hz : MemMaxSqAddBoundary D z) : MemMaxSqAddBoundary D (X z) := by
  obtain ⟨hloc, -⟩ := hV.isNormalized
  have hmI : ∀ x ∈ nonunitSpan D, IsInMaximalIdeal D.boundaryNormalization (x : E) := by
    intro x hx
    have : x ∈ maximalIdeal D.boundaryNormalization := by
      refine (Ideal.span_le.2 ?_) hx
      intro a ha; exact (mem_maximalIdeal a).2 ha
    exact ⟨x.2, fun hu => ((mem_maximalIdeal x).1 this) ((isUnit_iff_isUnitIn _ x).2 hu)⟩
  have hmI' : ∀ x : D.boundaryNormalization, IsInMaximalIdeal D.boundaryNormalization (x : E) → x ∈ nonunitSpan D := by
    intro x hx
    exact Ideal.subset_span (fun hu => hx.2 ((isUnit_iff_isUnitIn _ x).1 hu))
  have hJ : ∀ x : D.boundaryNormalization, x ∈ maxSqAddBoundaryIdeal D → MemMaxSqAddBoundary D (x : E) := fun x hx => ⟨x, hx, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' := hw
  rw [maxSqAddBoundaryIdeal, Submodule.mem_sup] at hw'
  obtain ⟨x, hx, y, hy, rfl⟩ := hw'
  clear hw
  rw [Subalgebra.coe_add, map_add]
  refine memMaxSqAddBoundary_add ?_ ?_
  · rw [pow_two] at hx
    refine Submodule.mul_induction_on (C := fun x : D.boundaryNormalization => MemMaxSqAddBoundary D (X (x : E))) hx ?_ ?_
    · intro a ha b hb
      show MemMaxSqAddBoundary D (X ((a : E) * (b : E)))
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hXa : IsInMaximalIdeal D.boundaryNormalization (X a) := hT _ (hmI a ha)
      have hXb : IsInMaximalIdeal D.boundaryNormalization (X b) := hT _ (hmI b hb)
      refine memMaxSqAddBoundary_add ⟨a * ⟨X b, hXb.1⟩, ?_, rfl⟩ ⟨b * ⟨X a, hXa.1⟩, ?_, rfl⟩
      · exact Ideal.mem_sup_left (by rw [pow_two]; exact Submodule.mul_mem_mul ha (hmI' _ hXb))
      · exact Ideal.mem_sup_left (by rw [pow_two]; exact Submodule.mul_mem_mul hb (hmI' _ hXa))
    · intro a b ha hb
      show MemMaxSqAddBoundary D (X ((a : E) + (b : E)))
      rw [map_add]; exact memMaxSqAddBoundary_add ha hb
  · induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨v, hv, hXv⟩ := hX.2 i
      rw [← hi, hXv, mul_comm]
      exact memMaxSqAddBoundary_mul_left hv ⟨x, Ideal.mem_sup_right (Ideal.subset_span ⟨i, hi⟩), hi.symm⟩
    | zero => simpa using memMaxSqAddBoundary_zero
    | add a b _ _ ha hb => rw [Subalgebra.coe_add, map_add]; exact memMaxSqAddBoundary_add ha hb
    | smul r a ha' ha =>
      rw [smul_eq_mul, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (a : E)]
      exact memMaxSqAddBoundary_add (memMaxSqAddBoundary_mul_left r.2 ha) (memMaxSqAddBoundary_mul_left (hX.1 _ r.2) ⟨a, Ideal.mem_sup_right ha', rfl⟩)

end Foliation.AllRanks.Local.TerminalCase
