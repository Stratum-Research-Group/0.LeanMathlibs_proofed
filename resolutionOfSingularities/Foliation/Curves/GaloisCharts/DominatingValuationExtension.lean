import Foliation.Curves.GaloisCharts.CoarseModelSeparated
import Foliation.Curves.GaloisCharts.ValuationSubringByCentre

open Foliation.Statement CompleteModels
open scoped Pointwise

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

section Loc
variable {k L : Type u} [Field k] [Field L] [Algebra k L] (B : Subalgebra k L) (P : Ideal B) [hP : P.IsPrime]

theorem coe_ne_zero_of_not_mem_prime {s : B} (hs : s ∉ P) : (s : L) ≠ 0 := by
  intro h
  apply hs
  have : s = 0 := Subtype.ext h
  rw [this]; exact P.zero_mem

theorem div_isNonunitIn_localizationSet_iff (a s : B) (hs : s ∉ P) :
    IsNonunitIn (localizationSet k B P) ((a : L) / (s : L)) ↔ a ∈ P := by
  have hs0 := coe_ne_zero_of_not_mem_prime B P hs
  constructor
  · intro h
    by_contra ha
    have ha0 := coe_ne_zero_of_not_mem_prime B P ha
    rcases h with h | h
    · exact (div_ne_zero ha0 hs0) h
    · apply h
      refine ⟨s, a, ha, ?_⟩
      rw [inv_div]
  · intro ha
    by_cases ha0 : (a : L) = 0
    · left; rw [ha0, zero_div]
    · right
      rintro ⟨c, t, ht, heq⟩
      rw [inv_div] at heq
      have ht0 := coe_ne_zero_of_not_mem_prime B P ht
      have h1 : (s : L) * (t : L) = (a : L) * (c : L) := by
        rw [div_eq_div_iff ha0 ht0] at heq
        linear_combination heq
      have h2 : s * t = a * c := Subtype.ext (by simpa using h1)
      have h3 : s * t ∈ P := by rw [h2]; exact P.mul_mem_right c ha
      rcases hP.mem_or_mem h3 with h4 | h4
      · exact hs h4
      · exact ht h4

theorem mem_ideal_iff_isNonunitIn_localizationSet (b : B) : b ∈ P ↔ IsNonunitIn (localizationSet k B P) (b : L) := by
  have h1 : (1 : B) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h)
  have := div_isNonunitIn_localizationSet_iff B P b 1 h1
  simp only [OneMemClass.coe_one, div_one] at this
  exact this.symm

theorem ringDominates_localizationSet_of_centre (W : ValuationSubring L) (hBW : ∀ b : B, (b : L) ∈ W)
    (hc : ∀ b : B, b ∈ P ↔ IsNonunitIn (W : Set L) (b : L)) :
    RingDominates (localizationSet k B P) (W : Set L) := by
  have hunit : ∀ s : B, s ∉ P → (s : L) ≠ 0 ∧ (s : L)⁻¹ ∈ W := by
    intro s hs
    have h := (not_congr (hc s)).1 hs
    simp only [IsNonunitIn, not_or, not_not] at h
    exact h
  constructor
  · rintro x ⟨a, s, hs, rfl⟩
    rw [div_eq_mul_inv]
    exact W.mul_mem _ _ (hBW a) (hunit s hs).2
  · rintro x ⟨a, s, hs, rfl⟩
    rw [div_isNonunitIn_localizationSet_iff B P a s hs, hc a]
    obtain ⟨hs0, hsi⟩ := hunit s hs
    have hsW := hBW s
    simp only [IsNonunitIn]
    rw [div_eq_zero_iff, inv_div]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases ha0 : (a : L) = 0
        · exact Or.inl (Or.inl ha0)
        · right
          intro h'
          apply h
          have : (a : L)⁻¹ = (s : L)⁻¹ * ((s : L) / (a : L)) := by field_simp
          rw [this]; exact W.mul_mem _ _ hsi h'
    · rintro (h | h)
      · rcases h with h | h
        · exact Or.inl h
        · exact absurd h hs0
      · right
        intro h'
        apply h
        rw [div_eq_mul_inv]; exact W.mul_mem _ _ hsW h'

end Loc

section Ext
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem exists_valuationSubring_comap_algebraMap_eq (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, ∀ a : K, algebraMap K L a ∈ W ↔ a ∈ V := by
  let f : V →+* L := (algebraMap K L).comp V.subtype
  have hf : Function.Injective f := (algebraMap K L).injective.comp Subtype.val_injective
  obtain ⟨W, hW⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.range f)
  obtain ⟨hsub, hloc⟩ := (LocalSubring.le_def).1 hW
  have hrng : ∀ v : V, f v ∈ (LocalSubring.range f).toSubring := fun v => ⟨v, rfl⟩
  refine ⟨W, fun a => ⟨fun ha => ?_, fun ha => hsub (hrng ⟨a, ha⟩)⟩⟩
  by_contra haV
  have ha0 : a ≠ 0 := fun h => haV (h ▸ V.zero_mem)
  have hai : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left haV
  let y : (LocalSubring.range f).toSubring := ⟨f ⟨a⁻¹, hai⟩, hrng _⟩
  have hy : ¬ IsUnit y := by
    rintro ⟨⟨_, z, hyz, _⟩, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : V, f v = (z : L) := z.2
    have h1 : f (⟨a⁻¹, hai⟩ * v) = f 1 := by
      rw [map_mul, hv, map_one]; exact congrArg Subtype.val hyz
    have h2 := hf h1
    have h3 : (a⁻¹ * (v : K)) = 1 := congrArg Subtype.val h2
    apply haV
    have : (v : K) = a := by
      field_simp at h3; exact h3
    rw [← this]; exact v.2
  apply hy
  apply hloc.map_nonunit
  refine isUnit_iff_exists_inv.2 ⟨(⟨algebraMap K L a, ha⟩ : W.toLocalSubring.toSubring), ?_⟩
  apply Subtype.ext
  show f ⟨a⁻¹, hai⟩ * algebraMap K L a = 1
  show algebraMap K L a⁻¹ * algebraMap K L a = 1
  rw [← map_mul, inv_mul_cancel₀ ha0, map_one]

theorem mem_valuationSubring_of_isIntegral {R : Type*} [CommRing R] [Algebra R L] (W : ValuationSubring L)
    (hR : ∀ r : R, algebraMap R L r ∈ W) (b : L) (hb : IsIntegral R b) : b ∈ W := by
  obtain ⟨f, hmon, hf⟩ := hb
  by_contra hbW
  have hv : 1 < W.valuation b := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hbW
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, map_one,
    one_mul] at hf
  have hpos : (0 : W.ValueGroup) < W.valuation b := zero_lt_one.trans hv
  have hlt : W.valuation (∑ i ∈ Finset.range f.natDegree, algebraMap R L (f.coeff i) * b ^ i)
      < W.valuation (b ^ f.natDegree) := by
    refine Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ hpos.ne') fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 : W.valuation (algebraMap R L (f.coeff i)) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (hR _)
    rw [map_mul, map_pow, map_pow]
    calc W.valuation (algebraMap R L (f.coeff i)) * W.valuation b ^ i ≤ 1 * W.valuation b ^ i :=
          (by gcongr)
      _ = W.valuation b ^ i := one_mul _
      _ < W.valuation b ^ f.natDegree := pow_lt_pow_right₀ hv hi
  rw [eq_neg_of_add_eq_zero_right hf, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

end Ext

end Foliation.Curves.GaloisCharts

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

theorem existsDominatingValuationExtension : ExistsDominatingValuationExtension.{u} := by
  intro k K L _ _ _ _ _ _ _ _ _ B hB P hP O hO V hV
  classical
  have hmem : ∀ (g : L ≃ₐ[K] L) (b : L), b ∈ B → g b ∈ B := fun g b hb => by
    rw [← hB g]; exact Subalgebra.mem_map.2 ⟨b, hb, rfl⟩

  have hBO : ∀ b : B, (b : L) ∈ O := fun b => by
    have : (b : L) ∈ (O : Set L) := by
      rw [hO]; exact ⟨b, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), by simp⟩
    exact this
  set C := comapBaseField k K B with hC
  have hCV : ∀ c : C, (c : K) ∈ V := fun c => hV.1 (hBO ⟨_, c.2⟩)

  let ι : C →+* B := ((algebraMap K L).comp (C.val : C →ₐ[k] K).toRingHom).codRestrict B (fun c => c.2)
  letI : Algebra C B := ι.toAlgebra
  have hιL : ∀ c : C, ((algebraMap C B c : B) : L) = algebraMap K L (c : K) := fun _ => rfl
  haveI : IsScalarTower C B L := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  letI act : MulSemiringAction (L ≃ₐ[K] L) B :=
  { smul := fun g b => ⟨g b, hmem g b b.2⟩
    one_smul := fun b => Subtype.ext rfl
    mul_smul := fun g h b => Subtype.ext rfl
    smul_zero := fun g => Subtype.ext (map_zero g)
    smul_add := fun g a b => Subtype.ext (map_add g _ _)
    smul_one := fun g => Subtype.ext (map_one g)
    smul_mul := fun g a b => Subtype.ext (map_mul g _ _) }
  have hsmul : ∀ (g : L ≃ₐ[K] L) (b : B), ((g • b : B) : L) = g b := fun _ _ => rfl
  haveI : SMulCommClass (L ≃ₐ[K] L) C B := ⟨fun g c b => by
    apply Subtype.ext
    rw [hsmul, Algebra.smul_def, Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_mul, hsmul, map_mul, hιL,
      g.commutes]⟩
  haveI : Algebra.IsInvariant C B (L ≃ₐ[K] L) := ⟨fun b hb => by
    have hfix : (b : L) ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g _
      exact congrArg (fun t : B => (t : L)) (hb g)
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
    obtain ⟨a, ha⟩ := hfix
    have haC : a ∈ C := by
      show IsScalarTower.toAlgHom k K L a ∈ B
      rw [IsScalarTower.coe_toAlgHom', ha]; exact b.2
    exact ⟨⟨a, haC⟩, Subtype.ext ha⟩⟩

  obtain ⟨W₀, hW₀⟩ := exists_valuationSubring_comap_algebraMap_eq (L := L) V
  have hBW₀ : ∀ b : B, (b : L) ∈ W₀ := by
    intro b
    haveI : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral C B (L ≃ₐ[K] L)
    have hint : IsIntegral C b := Algebra.IsIntegral.isIntegral b
    have hint' : IsIntegral C (b : L) := hint.map (IsScalarTower.toAlgHom C B L)
    exact mem_valuationSubring_of_isIntegral (R := C) W₀ (fun c => (hW₀ (c : K)).2 (hCV c)) _ hint'

  let φ : B →+* W₀ := (algebraMap B L).codRestrict W₀ hBW₀
  let P' : Ideal B := (IsLocalRing.maximalIdeal W₀).comap φ
  have hP'mem : ∀ b : B, b ∈ P' ↔ ¬ ((b : L) ≠ 0 ∧ (b : L)⁻¹ ∈ W₀) := by
    intro b
    show φ b ∈ IsLocalRing.maximalIdeal W₀ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (valuationSubring_isUnit_mk_iff W₀ _ (hBW₀ b))
  haveI : P'.IsPrime := Ideal.comap_isPrime φ (IsLocalRing.maximalIdeal W₀)
  have hunder : P'.under C = P.under C := by
    ext c
    show algebraMap C B c ∈ P' ↔ algebraMap C B c ∈ P
    rw [hP'mem, mem_ideal_iff_isNonunitIn_localizationSet B P, ← hO, hιL]
    have hd := hV.2 (c : K) (hBO ⟨_, c.2⟩)
    have e1 : IsNonunitIn (comapBaseField k K O : Set K) (c : K) ↔ IsNonunitIn (O : Set L) (algebraMap K L (c : K)) := by
      simp only [IsNonunitIn]
      apply or_congr
      · rw [map_eq_zero_iff _ (algebraMap K L).injective]
      · rw [← map_inv₀]; exact Iff.rfl
    rw [← e1, hd]
    simp only [IsNonunitIn, ← map_inv₀, hW₀, ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]
    tauto
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C B (L ≃ₐ[K] L) P' P hunder

  let W : ValuationSubring L := W₀.comap ((g⁻¹ : L ≃ₐ[K] L) : L →+* L)
  have hWmem : ∀ y, y ∈ W ↔ (g⁻¹ : L ≃ₐ[K] L) y ∈ W₀ := fun y => ValuationSubring.mem_comap
  refine ⟨W, fun a => ?_, ?_⟩
  · rw [hWmem, AlgEquiv.commutes]; exact hW₀ a
  · rw [hO]
    have hBW : ∀ b : B, (b : L) ∈ W := fun b => by
      rw [hWmem, ← hsmul]; exact hBW₀ _
    refine ringDominates_localizationSet_of_centre B P W hBW fun b => ?_
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hP'mem, hsmul]
    have e2 : (b : L)⁻¹ ∈ (W : Set L) ↔ ((g⁻¹ : L ≃ₐ[K] L) (b : L))⁻¹ ∈ W₀ := by
      rw [SetLike.mem_coe, hWmem, map_inv₀]
    simp only [IsNonunitIn, e2, ne_eq, map_eq_zero_iff _ (g⁻¹ : L ≃ₐ[K] L).injective]
    tauto

end Foliation.Curves.GaloisCharts
