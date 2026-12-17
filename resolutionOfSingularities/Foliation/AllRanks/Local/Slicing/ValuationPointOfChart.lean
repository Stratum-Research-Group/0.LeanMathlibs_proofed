import Foliation.AllRanks.Local.Slicing.SlicingLemmaAssembly
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.AllRanks.Local.TowerCharts.ChartConclusionPartsWithoutDensity
import Foliation.AllRanks.Local.TowerCharts.BlowupGlueNoFrame

universe u

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts

section Frac

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem isFractionRing_of_forall_eq_div (B : Subalgebra k F) (hF : ∀ x : F, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b) :
    IsFractionRing B F := by
  have hinj : Function.Injective (algebraMap B F) := Subtype.val_injective
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · intro ⟨d, hd⟩
    refine IsUnit.mk0 _ ?_
    intro h0
    exact (mem_nonZeroDivisors_iff_ne_zero.1 hd) (hinj (by rw [h0, map_zero]))
  · intro z
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF z
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero ?_⟩), ?_⟩
    · intro h; exact hb0 (congrArg Subtype.val h)
    · show a / b * b = a
      rw [div_mul_cancel₀ _ hb0]
  · intro x y h
    exact ⟨1, by rw [hinj h]⟩

end Frac

section Link

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable (D : UniformizationData k Ω E)

def baseRingAsSubalgebra : Subalgebra k D.K := D.A.comap D.K.val

theorem map_comap_val_of_forall_mem {K : IntermediateField k E} {B : Subalgebra k E} (h : ∀ z ∈ B, z ∈ K) :
    (B.comap K.val).map K.val = B := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hz
    exact hx
  · intro hz
    exact Subalgebra.mem_map.mpr ⟨⟨z, h z hz⟩, hz, rfl⟩

def baseRingAsSubalgebraHom : baseRingAsSubalgebra D →ₐ[k] D.A where
  toFun a := ⟨((a : D.K) : E), a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {D}

theorem baseRingAsSubalgebraHom_bijective {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : Function.Bijective (baseRingAsSubalgebraHom D) := by
  refine ⟨fun a b h => ?_, fun a => ⟨⟨⟨a, hv.A_subset_K a.2⟩, a.2⟩, rfl⟩⟩
  have h' := congrArg (fun z : D.A => (z : E)) h
  apply Subtype.ext; apply Subtype.ext
  exact h'

theorem exists_eq_div_baseRingAsSubalgebra {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) :
    ∀ x : D.K, ∃ a ∈ baseRingAsSubalgebra D, ∃ b ∈ baseRingAsSubalgebra D, b ≠ 0 ∧ x = a / b := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hv.K_eq_fractions x x.2
  refine ⟨⟨a, hv.A_subset_K ha⟩, ha, ⟨b, hv.A_subset_K hb⟩, hb, fun h => hb0 (congrArg Subtype.val h), ?_⟩
  apply Subtype.ext
  rw [IntermediateField.coe_div]
  exact hx

theorem baseRingAsSubalgebra_isChart {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : Desingularization.LogRegularModels.IsAffineChart (baseRingAsSubalgebra D) := by
  refine ⟨?_, exists_eq_div_baseRingAsSubalgebra hv, ?_⟩
  · refine Subalgebra.fg_of_fg_map _ D.K.val D.K.val.injective ?_
    rw [baseRingAsSubalgebra, map_comap_val_of_forall_mem (fun z hz => hv.A_subset_K hz)]
    exact hv.A_fg
  · intro x hx
    haveI : IsFractionRing (baseRingAsSubalgebra D) D.K := isFractionRing_of_forall_eq_div _ (exists_eq_div_baseRingAsSubalgebra hv)
    haveI : IsIntegrallyClosed D.A := hv.A_isIntegrallyClosed
    haveI : IsIntegrallyClosed (baseRingAsSubalgebra D) :=
      IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective (baseRingAsSubalgebraHom D) (baseRingAsSubalgebraHom_bijective hv)).symm
    obtain ⟨y, rfl⟩ := (isIntegrallyClosed_iff D.K).mp this hx
    exact y.2

theorem mem_functionField_of_mem_valuationRing {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : ∀ z ∈ D.localRing, z ∈ D.K := by
  intro z hz
  have : D.localRing ≤ D.K.toSubalgebra := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, b, -, rfl⟩
    exact D.K.div_mem (hv.A_subset_K a.2) (hv.A_subset_K b.2)
  exact this hz

theorem pointEval_ne_zero_of_not_mem {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {b : D.A} (hb : b ∉ D.supportPrime) : D.ρ b ≠ 0 := by
  intro h
  apply hb
  rw [← hv.ker_ρ]
  exact h

theorem ne_zero_of_not_mem_centre {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {b : D.A} (hb : b ∉ D.supportPrime) : (b : E) ≠ 0 :=
  coe_ne_zero_of_not_mem_prime D.A D.supportPrime hv.supportPrime_isPrime hb

open Classical in

noncomputable def normValuation (x : D.K) : ℝ :=
  if h : ∃ a b : D.A, b ∉ D.supportPrime ∧ (x : E) = a / b then ‖D.ρ h.choose‖ / ‖D.ρ h.choose_spec.choose‖ else 0

theorem normValuation_eq_div {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {x : D.K} {a b : D.A} (hb : b ∉ D.supportPrime) (hx : (x : E) = a / b) :
    normValuation x = ‖D.ρ a‖ / ‖D.ρ b‖ := by
  have h : ∃ a b : D.A, b ∉ D.supportPrime ∧ (x : E) = a / b := ⟨a, b, hb, hx⟩
  rw [normValuation, dif_pos h]
  set a' := h.choose
  set b' := h.choose_spec.choose
  have hb' : b' ∉ D.supportPrime := h.choose_spec.choose_spec.1
  have hx' : (x : E) = a' / b' := h.choose_spec.choose_spec.2
  have hb0 := ne_zero_of_not_mem_centre hv hb
  have hb0' := ne_zero_of_not_mem_centre hv hb'
  have e : a * b' = a' * b := by
    apply Subtype.ext
    push_cast
    rw [hx, eq_div_iff hb0', div_mul_eq_mul_div, div_eq_iff hb0] at hx'
    linear_combination hx'
  have e2 := congrArg (fun z => ‖D.ρ z‖) e
  simp only [map_mul, norm_mul] at e2
  have n1 : ‖D.ρ b‖ ≠ 0 := norm_ne_zero_iff.mpr (pointEval_ne_zero_of_not_mem hv hb)
  have n2 : ‖D.ρ b'‖ ≠ 0 := norm_ne_zero_iff.mpr (pointEval_ne_zero_of_not_mem hv hb')
  rw [div_eq_div_iff n2 n1]
  linarith

noncomputable def pointOfBaseData {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : Desingularization.LogRegularModels.SeminormPoint k D.K where
  R := D.localRing.comap D.K.val
  v := normValuation
  junk x hx := by
    rw [normValuation, dif_neg]
    rintro ⟨a, b, hb, h⟩
    exact hx ((mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).mpr ⟨a, b, hb, h⟩)
  nonneg x := by
    unfold normValuation; split_ifs
    · exact div_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact le_rfl
  one := by
    have h1 : (1 : D.A) ∉ D.supportPrime := fun h => hv.supportPrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    rw [normValuation_eq_div hv h1 (a := 1) (by simp)]
    simp
  mul x hx y hy := by
    obtain ⟨a, b, hb, hxe⟩ := (mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).mp hx
    replace hxe : (x : E) = (a : E) / (b : E) := hxe
    obtain ⟨c, d, hd, hye⟩ := (mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).mp hy
    replace hye : (y : E) = (c : E) / (d : E) := hye
    have hbd : b * d ∉ D.supportPrime := fun h => (hv.supportPrime_isPrime.mem_or_mem h).elim hb hd
    rw [normValuation_eq_div hv hb hxe, normValuation_eq_div hv hd hye, normValuation_eq_div hv hbd (a := a * c) (by push_cast; rw [hxe, hye, div_mul_div_comm])]
    simp only [map_mul, norm_mul]
    rw [mul_div_mul_comm]
  add x hx y hy := by
    obtain ⟨a, b, hb, hxe⟩ := (mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).mp hx
    replace hxe : (x : E) = (a : E) / (b : E) := hxe
    obtain ⟨c, d, hd, hye⟩ := (mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).mp hy
    replace hye : (y : E) = (c : E) / (d : E) := hye
    have hbd : b * d ∉ D.supportPrime := fun h => (hv.supportPrime_isPrime.mem_or_mem h).elim hb hd
    have hb0 := ne_zero_of_not_mem_centre hv hb
    have hd0 := ne_zero_of_not_mem_centre hv hd
    rw [normValuation_eq_div hv hb hxe, normValuation_eq_div hv hd hye, normValuation_eq_div hv hbd (a := a * d + b * c) (by
      push_cast; rw [hxe, hye]; field_simp)]
    have n1 : 0 < ‖D.ρ b‖ := norm_pos_iff.mpr (pointEval_ne_zero_of_not_mem hv hb)
    have n2 : 0 < ‖D.ρ d‖ := norm_pos_iff.mpr (pointEval_ne_zero_of_not_mem hv hd)
    simp only [map_mul, map_add, norm_mul]
    rw [div_le_iff₀ (mul_pos n1 n2)]
    calc ‖D.ρ a * D.ρ d + D.ρ b * D.ρ c‖ ≤ max ‖D.ρ a * D.ρ d‖ ‖D.ρ b * D.ρ c‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ = max (‖D.ρ a‖ / ‖D.ρ b‖) (‖D.ρ c‖ / ‖D.ρ d‖) * (‖D.ρ b‖ * ‖D.ρ d‖) := by
          rw [max_mul_of_nonneg _ _ (mul_pos n1 n2).le, norm_mul, norm_mul]
          congr 1 <;> field_simp
  triv c := by
    have h1 : (1 : D.A) ∉ D.supportPrime := fun h => hv.supportPrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    rw [normValuation_eq_div hv h1 (a := algebraMap k D.A c) (by simp)]
    rw [map_one, norm_one, div_one, AlgHom.commutes]
    by_cases hc : c = 0
    · simp [hc]
    · exact (hv.norm_algebraMap_eq_one c hc).le
  supp x hx := by
    obtain ⟨a, b, hb, hxe⟩ := (mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).mp hx
    replace hxe : (x : E) = (a : E) / (b : E) := hxe
    have hb0 := ne_zero_of_not_mem_centre hv hb
    rw [normValuation_eq_div hv hb hxe]
    have n1 : ‖D.ρ b‖ ≠ 0 := norm_ne_zero_iff.mpr (pointEval_ne_zero_of_not_mem hv hb)
    rw [div_eq_zero_iff, or_iff_left n1, norm_eq_zero]
    constructor
    · rintro ha ⟨-, hx0, hxinv⟩
      obtain ⟨c, d, hd, hie⟩ := (mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).mp hxinv
      replace hie : ((x⁻¹ : D.K) : E) = (c : E) / (d : E) := hie
      have hx0' : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
      have hd0 := ne_zero_of_not_mem_centre hv hd
      have e : a * c = b * d := by
        apply Subtype.ext
        push_cast
        have h1 : (x : E) * ((x⁻¹ : D.K) : E) = 1 := by
          rw [IntermediateField.coe_inv, mul_inv_cancel₀ hx0']
        rw [hxe, hie] at h1
        field_simp at h1
        linear_combination h1
      have hmem : b * d ∈ D.supportPrime := by
        rw [← e]
        have : a ∈ D.supportPrime := by rw [← hv.ker_ρ]; exact ha
        exact D.supportPrime.mul_mem_right c this
      exact (hv.supportPrime_isPrime.mem_or_mem hmem).elim hb hd
    · intro hU
      by_contra ha
      have ha' : a ∉ D.supportPrime := fun h => ha (by rw [← hv.ker_ρ] at h; exact h)
      have ha0 := ne_zero_of_not_mem_centre hv ha'
      apply hU
      refine ⟨hx, fun h => ?_, ?_⟩
      · have : (x : E) = 0 := by rw [h]; rfl
        rw [hxe] at this
        exact div_ne_zero ha0 hb0 this
      · show ((x⁻¹ : D.K) : E) ∈ D.localRing
        rw [IntermediateField.coe_inv, hxe, inv_div]
        exact (mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).mpr ⟨b, a, ha', rfl⟩

def centreIdeal {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : Ideal D.A where
  carrier := {a | ‖D.ρ a‖ < 1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    show ‖D.ρ (a + b)‖ < 1
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  smul_mem' c a ha := by
    show ‖D.ρ (c * a)‖ < 1
    rw [map_mul, norm_mul]
    calc ‖D.ρ c‖ * ‖D.ρ a‖ ≤ 1 * ‖D.ρ a‖ := by gcongr; exact hv.norm_le_one c
      _ < 1 := by rw [one_mul]; exact ha

theorem centreIdeal_isPrime {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : (centreIdeal hv).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : (1 : D.A) ∈ centreIdeal hv := by rw [h]; trivial
    have h1 : ‖D.ρ 1‖ < 1 := this
    rw [map_one, norm_one] at h1
    exact lt_irrefl _ h1
  · have h : ‖D.ρ (a * b)‖ < 1 := hab
    rw [map_mul, norm_mul] at h
    by_contra hc
    push_neg at hc
    have ha : ¬ ‖D.ρ a‖ < 1 := hc.1
    have hb : ¬ ‖D.ρ b‖ < 1 := hc.2
    have ha1 : ‖D.ρ a‖ = 1 := le_antisymm (hv.norm_le_one a) (not_lt.mp ha)
    have hb1 : ‖D.ρ b‖ = 1 := le_antisymm (hv.norm_le_one b) (not_lt.mp hb)
    rw [ha1, hb1, one_mul] at h
    exact lt_irrefl _ h

theorem isLinkedToModel_baseRingAsSubalgebra_pointOfBaseData {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) :
    IsLinkedToModel D (Desingularization.LogRegularModels.spec (baseRingAsSubalgebra D)) (baseRingAsSubalgebra D) (pointOfBaseData hv) := by
  classical
  have hP := centreIdeal_isPrime hv
  let P : Ideal (baseRingAsSubalgebra D) := (centreIdeal hv).comap (baseRingAsSubalgebraHom D)
  have hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have h1 : (1 : D.A) ∉ D.supportPrime := fun h => hv.supportPrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)

  have hnP : ∀ b : baseRingAsSubalgebra D, b ∉ P → ‖D.ρ (baseRingAsSubalgebraHom D b)‖ = 1 := fun b hb =>
    le_antisymm (hv.norm_le_one _) (not_lt.mp hb)
  have hnPT : ∀ b : baseRingAsSubalgebra D, b ∉ P → baseRingAsSubalgebraHom D b ∉ D.supportPrime := by
    intro b hb h
    have h0 : D.ρ (baseRingAsSubalgebraHom D b) = 0 := by rw [← RingHom.mem_ker, hv.ker_ρ]; exact h
    have := hnP b hb
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  refine ⟨baseRingAsSubalgebra_isChart hv, le_rfl, ⟨Desingularization.LogRegularModels.localizationAt (baseRingAsSubalgebra D) P, ⟨P, hPp, rfl⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · show ((x : D.K) : E) ∈ D.localRing
      exact mem_localizationAt_of_mem D.A hv.supportPrime_isPrime ⟨_, hx⟩
    · show (((b : D.K)⁻¹ : D.K) : E) ∈ D.localRing
      rw [IntermediateField.coe_inv]
      refine (mem_localizationAt_iff D.A D.supportPrime hv.supportPrime_isPrime _).mpr ⟨1, baseRingAsSubalgebraHom D b, hnPT b hb, ?_⟩
      simp [baseRingAsSubalgebraHom]
  · intro f hf
    obtain ⟨a, b, hb, rfl⟩ := TowerCharts.exists_div_of_mem_localizationAt hPp hf
    have hfe : (((a : D.K) / (b : D.K) : D.K) : E) = (baseRingAsSubalgebraHom D a : E) / (baseRingAsSubalgebraHom D b : E) := by
      rw [IntermediateField.coe_div]; rfl
    rw [(show (pointOfBaseData hv).v = normValuation from rfl), normValuation_eq_div hv (hnPT b hb) hfe, hnP b hb, div_one]
    refine ⟨hv.norm_le_one _, ?_⟩
    constructor
    · rintro ha ⟨-, hf0, hfinv⟩
      obtain ⟨c, d, hd, hce⟩ := TowerCharts.exists_div_of_mem_localizationAt hPp hfinv
      have hb0 : ((b : D.K)) ≠ 0 := by
        intro h
        have : (baseRingAsSubalgebraHom D b : E) = 0 := by show ((b : D.K) : E) = 0; rw [h]; rfl
        exact ne_zero_of_not_mem_centre hv (hnPT b hb) this
      have hd0 : ((d : D.K)) ≠ 0 := by
        intro h
        have : (baseRingAsSubalgebraHom D d : E) = 0 := by show ((d : D.K) : E) = 0; rw [h]; rfl
        exact ne_zero_of_not_mem_centre hv (hnPT d hd) this
      have e : (a : D.K) * c = b * d := by
        have h2 : ((a : D.K) / b) * ((a : D.K) / b)⁻¹ = 1 := mul_inv_cancel₀ hf0
        rw [hce] at h2
        field_simp at h2
        linear_combination h2
      have e2 : baseRingAsSubalgebraHom D a * baseRingAsSubalgebraHom D c = baseRingAsSubalgebraHom D b * baseRingAsSubalgebraHom D d := by
        apply Subtype.ext
        show ((a : D.K) : E) * ((c : D.K) : E) = ((b : D.K) : E) * ((d : D.K) : E)
        rw [← IntermediateField.coe_mul, ← IntermediateField.coe_mul, e]
      have e3 := congrArg (fun z => ‖D.ρ z‖) e2
      simp only [map_mul, norm_mul] at e3
      rw [hnP b hb, hnP d hd, one_mul] at e3
      have hc1 := hv.norm_le_one (baseRingAsSubalgebraHom D c)
      have : ‖D.ρ (baseRingAsSubalgebraHom D a)‖ * ‖D.ρ (baseRingAsSubalgebraHom D c)‖ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hc1) ha
      rw [e3] at this
      exact lt_irrefl _ this
    · intro hU
      by_contra ha
      apply hU
      have haP : a ∉ P := ha
      have ha0 : (a : D.K) ≠ 0 := by
        intro h
        have : (baseRingAsSubalgebraHom D a : E) = 0 := by show ((a : D.K) : E) = 0; rw [h]; rfl
        exact ne_zero_of_not_mem_centre hv (hnPT a haP) this
      have hb0 : (b : D.K) ≠ 0 := by
        intro h
        have : (baseRingAsSubalgebraHom D b : E) = 0 := by show ((b : D.K) : E) = 0; rw [h]; rfl
        exact ne_zero_of_not_mem_centre hv (hnPT b hb) this
      refine ⟨hf, div_ne_zero ha0 hb0, ?_⟩
      rw [inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl b.2))
        (Algebra.subset_adjoin (Or.inr ⟨a, haP, rfl⟩))
  · exact (map_comap_val_of_forall_mem (fun z hz => hv.A_subset_K hz)).symm
  · exact (map_comap_val_of_forall_mem (mem_functionField_of_mem_valuationRing hv)).symm
  · intro a h
    rw [(show (pointOfBaseData hv).v = normValuation from rfl), normValuation_eq_div hv h1 (a := a) (by simp)]
    simp

end Link

end Foliation.AllRanks.Local.Slicing
