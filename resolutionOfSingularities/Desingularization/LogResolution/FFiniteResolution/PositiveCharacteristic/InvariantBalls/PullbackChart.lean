import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UniversalAmbientField
import Desingularization.LogResolution.ThickLocalUniformization.ChartRingRegularity
import Desingularization.LogResolution.ThickLocalUniformization.ChartRingCoordinates
import Desingularization.LogResolution.ThickLocalUniformization.UnitBallSubring
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.ValueGroupSpanning
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationCriterion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizationFinite
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
open scoped NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.PullbackCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

section
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] {w : Valuation Ω ℝ≥0} {L : IntermediateField F Ω}

def toChart (C : ValuationChart w L) : Desingularization.LogResolution.ValuationCenters.Chart w L where
  r := C.r
  c := C.c
  s := C.s
  x := C.x
  y := C.y
  W := C.W
  R := C.R
  aff := C.aff
  x_mem := C.x_mem
  y_mem := C.y_mem
  W_mem := C.W_mem
  max_eq := C.max_eq
  valIndep := C.valIndep
  r_eq := C.r_eq
  res_pb := C.res_pb
  res_pind := C.res_pind
  res_int := C.res_int
  pb := C.pb

theorem mem_of_mem_of_isAffineModel {κ : Subfield Ω} {B : Subalgebra F Ω} (hB : IsAffineModel κ w L B) : ∀ f ∈ B, f ∈ L := by
  intro f hf; exact (hB.2.2 f).2 ⟨f, hf, 1, B.one_mem, by simp⟩

theorem mem_of_mem_centerRing (C : ValuationChart w L) : ∀ f ∈ C.R, f ∈ L := by
  obtain ⟨κ, B, hB, hR⟩ := C.aff
  intro f hf
  have : f ∈ (C.R : Set Ω) := hf
  rw [hR] at this
  obtain ⟨g, hg, h, hh, -, rfl⟩ := this
  exact div_mem (mem_of_mem_of_isAffineModel hB g hg) (mem_of_mem_of_isAffineModel hB h hh)

theorem le_one_of_mem_centerRing (C : ValuationChart w L) : ∀ f ∈ C.R, w f ≤ 1 := by
  obtain ⟨κ, B, hB, hR⟩ := C.aff
  intro f hf
  have : f ∈ (C.R : Set Ω) := hf
  rw [hR] at this
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := this
  rw [map_div₀, h1, div_one]; exact hB.2.1 g hg

theorem inv_mem_centerRing_of_eq_one (C : ValuationChart w L) : ∀ f ∈ C.R, w f = 1 → f⁻¹ ∈ C.R := by
  obtain ⟨κ, B, hB, hR⟩ := C.aff
  intro f hf hf1
  have : f ∈ (C.R : Set Ω) := hf
  rw [hR] at this
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := this
  have hg1 : w g = 1 := by rw [map_div₀, h1, div_one] at hf1; exact hf1
  have : (g / h)⁻¹ ∈ (C.R : Set Ω) := by
    rw [hR, inv_div]; exact ⟨h, hh, g, hg, hg1, rfl⟩
  exact this

theorem eq_one_of_inv_mem_centerRing (C : ValuationChart w L) {f : Ω} (hf : f ∈ C.R) (hf' : f⁻¹ ∈ C.R) (h0 : f ≠ 0) : w f = 1 := by
  have h1 := le_one_of_mem_centerRing C f hf
  have h2 := le_one_of_mem_centerRing C _ hf'
  rw [map_inv₀] at h2
  have hw0 : w f ≠ 0 := by simpa using h0
  have : 1 ≤ w f := by
    by_contra hlt; push Not at hlt
    have : 1 < (w f)⁻¹ := one_lt_inv_iff₀.2 ⟨pos_iff_ne_zero.2 hw0, hlt⟩
    exact absurd h2 (not_le.2 this)
  exact le_antisymm h1 this
end

section
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField (PrimeField Ω) Ω}

theorem normValuation_apply (z : Ω) : ((normValuation Ω z : ℝ≥0) : ℝ) = ‖z‖ := rfl

noncomputable def partialInv (P : K →ₐ[k] Ω) (z : Ω) : K := Function.invFun P z

theorem apply_partialInv_of_exists (P : K →ₐ[k] Ω) {z : Ω} (hz : ∃ f, P f = z) : P (partialInv P z) = z :=
  Function.invFun_eq hz

theorem toFun_eq_normValuation (hP : IsIsometricEmbedding η P) (f : K) : η.v f = ((normValuation Ω (P f) : ℝ≥0) : ℝ) := by
  rw [normValuation_apply, hP.2]

theorem eq_of_algHom_apply_eq (P : K →ₐ[k] Ω) {f g : K} (h : P f = P g) : f = g := (P : K →+* Ω).injective h

theorem algebraMap_mem_centerRing {C' : ValuationChart (normValuation Ω) L} (hG : C'.IsCenterOfFiniteType (groundField k Ω)) (c : k) : algebraMap k Ω c ∈ C'.R := by
  obtain ⟨B, hB, hR⟩ := hG
  have hc : algebraMap k Ω c ∈ B := hB.1.1 _ ⟨c, rfl⟩
  have : algebraMap k Ω c ∈ (C'.R : Set Ω) := by
    rw [hR]; exact ⟨_, hc, 1, B.one_mem, map_one _, by rw [div_one]⟩
  exact this

def preimageSubalgebra (P : K →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) L) (hG : C'.IsCenterOfFiniteType (groundField k Ω)) : Subalgebra k K where
  carrier := {f | P f ∈ C'.R}
  mul_mem' := fun {a b} ha hb => by
    show P (a * b) ∈ C'.R
    rw [map_mul]; exact C'.R.mul_mem ha hb
  add_mem' := fun {a b} ha hb => by
    show P (a + b) ∈ C'.R
    rw [map_add]; exact C'.R.add_mem ha hb
  algebraMap_mem' := fun c => by
    show P (algebraMap k K c) ∈ C'.R
    rw [AlgHom.commutes]; exact algebraMap_mem_centerRing hG c

section
variable (C' : ValuationChart (normValuation Ω) L) (hG : C'.IsCenterOfFiniteType (groundField k Ω))

theorem mem_preimageSubalgebra_iff {f : K} : f ∈ preimageSubalgebra P C' hG ↔ P f ∈ C'.R := Iff.rfl

variable {C' hG}
variable (hL : IsImageOf P L)
include hL

theorem apply_partialInv_of_mem_centerRing {z : Ω} (hz : z ∈ C'.R) : P (partialInv P z) = z :=
  apply_partialInv_of_exists P ((hL z).1 (mem_of_mem_centerRing C' z hz))

theorem partialInv_mem_preimageSubalgebra {z : Ω} (hz : z ∈ C'.R) : partialInv P z ∈ preimageSubalgebra P C' hG := by
  rw [mem_preimageSubalgebra_iff, apply_partialInv_of_mem_centerRing hL hz]; exact hz
omit hL

theorem isUnitIn_preimageSubalgebra_iff {f : K} (hf : f ∈ preimageSubalgebra P C' hG) : IsUnitIn (preimageSubalgebra P C' hG) f ↔ normValuation Ω (P f) = 1 := by
  rw [mem_preimageSubalgebra_iff] at hf
  constructor
  · rintro ⟨-, h0, hi⟩
    rw [mem_preimageSubalgebra_iff, map_inv₀] at hi
    exact eq_one_of_inv_mem_centerRing C' hf hi (by intro h; apply h0; exact eq_of_algHom_apply_eq P (by rw [h, map_zero]))
  · intro h1
    have h0 : P f ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
    refine ⟨(mem_preimageSubalgebra_iff C' hG).2 hf, fun h => h0 (by rw [h, map_zero]), ?_⟩
    rw [mem_preimageSubalgebra_iff, map_inv₀]; exact inv_mem_centerRing_of_eq_one C' _ hf h1

theorem mem_nonUnitsIn_preimageSubalgebra_iff {f : K} : f ∈ nonUnitsIn (preimageSubalgebra P C' hG) ↔ f ∈ preimageSubalgebra P C' hG ∧ normValuation Ω (P f) < 1 := by
  constructor
  · rintro ⟨hf, hu⟩
    exact ⟨hf, lt_of_le_of_ne (le_one_of_mem_centerRing C' _ ((mem_preimageSubalgebra_iff C' hG).1 hf)) fun h => hu ((isUnitIn_preimageSubalgebra_iff hf).2 h)⟩
  · rintro ⟨hf, hl⟩
    exact ⟨hf, fun hu => absurd ((isUnitIn_preimageSubalgebra_iff hf).1 hu) (ne_of_lt hl)⟩

theorem hasCenter_preimageSubalgebra (hP : IsIsometricEmbedding η P) : η.HasCenterOn (preimageSubalgebra P C' hG) := by
  refine ⟨by rw [hP.1]; exact le_top, fun f hf => ⟨?_, ?_⟩⟩
  · rw [toFun_eq_normValuation hP]; exact_mod_cast le_one_of_mem_centerRing C' _ ((mem_preimageSubalgebra_iff C' hG).1 hf)
  · rw [toFun_eq_normValuation hP, isUnitIn_preimageSubalgebra_iff hf]
    constructor
    · intro h h'; rw [h'] at h; simp at h
    · intro h
      have := le_one_of_mem_centerRing C' _ ((mem_preimageSubalgebra_iff C' hG).1 hf)
      exact_mod_cast lt_of_le_of_ne this h
end
end

section
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField (PrimeField Ω) Ω}

noncomputable def pullbackX (P : K →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) L) : Fin C'.r → K := fun i => partialInv P (C'.x i)
noncomputable def pullbackY (P : K →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) L) : Fin C'.c → K := fun i => partialInv P (C'.y i)
noncomputable def pullbackW (P : K →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) L) : Fin C'.s → K := fun i => partialInv P (C'.W i)

theorem ringExpChar_eq_of_algebra (k K Ω : Type u) [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω] :
    ringExpChar K = ringExpChar Ω :=
  (Desingularization.LogResolution.ringExpChar_eq_of_algebra k K).trans (Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω).symm

variable {C' : ValuationChart (normValuation Ω) L} {hG : C'.IsCenterOfFiniteType (groundField k Ω)} (hL : IsImageOf P L)
include hL

theorem apply_pullbackX (i) : P (pullbackX P C' i) = C'.x i := apply_partialInv_of_mem_centerRing hL (C'.x_mem i).1
theorem apply_pullbackY (i) : P (pullbackY P C' i) = C'.y i := apply_partialInv_of_mem_centerRing hL (C'.y_mem i).1
theorem apply_pullbackW (i) : P (pullbackW P C' i) = C'.W i := apply_partialInv_of_mem_centerRing hL (C'.W_mem i)
theorem pullbackX_mem_preimageSubalgebra (i) : pullbackX P C' i ∈ preimageSubalgebra P C' hG := partialInv_mem_preimageSubalgebra hL (C'.x_mem i).1
theorem pullbackY_mem_preimageSubalgebra (i) : pullbackY P C' i ∈ preimageSubalgebra P C' hG := partialInv_mem_preimageSubalgebra hL (C'.y_mem i).1
theorem pullbackW_mem_preimageSubalgebra (i) : pullbackW P C' i ∈ preimageSubalgebra P C' hG := partialInv_mem_preimageSubalgebra hL (C'.W_mem i)

theorem pullbackX_ne_zero (i) : pullbackX P C' i ≠ 0 := by
  intro h; have := apply_pullbackX (C' := C') hL i; rw [h, map_zero] at this; exact C'.valIndep.1 i this.symm

theorem nonUnitsIn_preimageSubalgebra_eq_spanIn : nonUnitsIn (preimageSubalgebra P C' hG) = spanIn (preimageSubalgebra P C' hG) (Set.range (pullbackX P C') ∪ Set.range (pullbackY P C')) := by
  ext f
  rw [mem_nonUnitsIn_preimageSubalgebra_iff]
  constructor
  · rintro ⟨hf, hl⟩
    obtain ⟨a, b, ha, hb, he⟩ := C'.max_eq (P f) ((mem_preimageSubalgebra_iff C' hG).1 hf) hl
    have hf' : f = ∑ i, partialInv P (a i) * pullbackX P C' i + ∑ j, partialInv P (b j) * pullbackY P C' j := by
      apply eq_of_algHom_apply_eq P
      simp only [map_add, map_sum, map_mul, apply_pullbackX hL, apply_pullbackY hL, apply_partialInv_of_mem_centerRing hL (ha _), apply_partialInv_of_mem_centerRing hL (hb _)]
      exact he
    show f ∈ Submodule.span (preimageSubalgebra P C' hG) _
    rw [hf']
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun j _ => ?_)
    · have := Submodule.smul_mem (Submodule.span (preimageSubalgebra P C' hG) (Set.range (pullbackX P C') ∪ Set.range (pullbackY P C')))
        (⟨partialInv P (a i), partialInv_mem_preimageSubalgebra hL (ha i)⟩ : preimageSubalgebra P C' hG) (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      simpa [Subalgebra.smul_def] using this
    · have := Submodule.smul_mem (Submodule.span (preimageSubalgebra P C' hG) (Set.range (pullbackX P C') ∪ Set.range (pullbackY P C')))
        (⟨partialInv P (b j), partialInv_mem_preimageSubalgebra hL (hb j)⟩ : preimageSubalgebra P C' hG) (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
      simpa [Subalgebra.smul_def] using this
  · intro hf
    change f ∈ Submodule.span (preimageSubalgebra P C' hG) _ at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨pullbackX_mem_preimageSubalgebra hL i, by rw [apply_pullbackX hL]; exact (C'.x_mem i).2⟩
      · exact ⟨pullbackY_mem_preimageSubalgebra hL j, by rw [apply_pullbackY hL]; exact (C'.y_mem j).2⟩
    | zero => exact ⟨zero_mem _, by simp⟩
    | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [map_add]; exact Valuation.map_add_lt _ hx.2 hy.2⟩
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨mul_mem a.2 hx.1, ?_⟩
      rw [map_mul, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (le_one_of_mem_centerRing C' _ ((mem_preimageSubalgebra_iff C' hG).1 a.2)) (by positivity) hx.2

theorem isResiduePBasisLift_pullbackW : IsResiduePBasisLift (preimageSubalgebra P C' hG) (pullbackW P C') := by
  have hp : ringExpChar K = ringExpChar Ω := ringExpChar_eq_of_algebra k K Ω
  have hW : ∀ l, P (pullbackW P C' l) = C'.W l := apply_pullbackW hL
  refine ⟨pullbackW_mem_preimageSubalgebra hL, ?_, ?_⟩
  · rw [hp]
    intro f hf
    obtain ⟨g, hg, hlt⟩ := C'.res_pb (P f) ((mem_preimageSubalgebra_iff C' hG).1 hf)
    have hgP : ∀ I, P (partialInv P (g I)) = g I := fun I => apply_partialInv_of_mem_centerRing hL (hg I)
    refine ⟨fun I => partialInv P (g I), fun I => partialInv_mem_preimageSubalgebra hL (hg I), ?_⟩
    rw [mem_nonUnitsIn_preimageSubalgebra_iff]
    refine ⟨sub_mem hf (Subalgebra.sum_mem _ fun I _ => Subalgebra.mul_mem _
      (Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (pullbackW_mem_preimageSubalgebra hL l) _)
      (Subalgebra.pow_mem _ (partialInv_mem_preimageSubalgebra hL (hg I)) _)), ?_⟩
    simpa only [map_sub, map_sum, map_mul, map_prod, map_pow, hW, hgP] using hlt
  · rw [hp]
    intro c hc hs
    obtain ⟨-, hslt⟩ := mem_nonUnitsIn_preimageSubalgebra_iff.1 hs
    have key := C'.res_pind (fun I => P (c I)) (fun I => (mem_preimageSubalgebra_iff C' hG).1 (hc I))
      (by simpa only [map_sum, map_mul, map_prod, map_pow, hW] using hslt)
    intro β; exact mem_nonUnitsIn_preimageSubalgebra_iff.2 ⟨hc β, key β⟩

theorem hasPDegree_add_numCoords [Desingularization.LogResolution.FFiniteCharPos k] : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasPDegree (ringExpChar K) K (C'.r + C'.c + C'.s) := by
  obtain ⟨hpr, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨hpr⟩
  haveI : CharP Ω (ringExpChar k) := charP_of_injective_algebraMap (algebraMap k Ω).injective _
  have hsp := (Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.coordinatesPSpanAndPDegree_of_charP (k := PrimeField Ω) (w := normValuation Ω) (ringExpChar k) (fun c => c.2)) L (toChart C')
  have hd : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) L (C'.r + C'.c + C'.s) := hsp.2
  let φ : K →+* L := (P : K →+* Ω).codRestrict L (fun f => (hL _).2 ⟨f, rfl⟩)
  have hbij : Function.Bijective φ := ⟨fun a b h => eq_of_algHom_apply_eq P (congrArg Subtype.val h), fun z => by
    obtain ⟨f, hf⟩ := (hL z).1 z.2; exact ⟨f, Subtype.ext hf⟩⟩
  have hK := Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.hasPDegree_of_ringEquiv (RingEquiv.ofBijective φ hbij).symm hd
  have h1 : 1 < ringExpChar Ω := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω]; exact Desingularization.LogResolution.FFiniteCharPos.pos
  rw [ringExpChar_eq_of_algebra k K Ω]
  exact ⟨h1, hK⟩

theorem exists_isUnitIn_div_prod_of_isMonomial {f : K} (h : C'.IsMonomial (P f)) : ∃ a : Fin C'.r → ℤ, IsUnitIn (preimageSubalgebra P C' hG) (f / ∏ i, pullbackX P C' i ^ a i) := by
  obtain ⟨e, he, he1, a, hea⟩ := h
  refine ⟨a, ?_⟩
  have hx0 : ∏ i, C'.x i ^ a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C'.valIndep.1 i)
  have hPe : P (f / ∏ i, pullbackX P C' i ^ a i) = e := by
    rw [map_div₀, map_prod]
    simp only [map_zpow₀, apply_pullbackX hL]
    rw [hea, mul_div_cancel_right₀ _ hx0]
  have hm : f / ∏ i, pullbackX P C' i ^ a i ∈ preimageSubalgebra P C' hG := by
    show P _ ∈ C'.R
    rw [hPe]; exact he
  exact (isUnitIn_preimageSubalgebra_iff hm).2 (by rw [hPe]; exact he1)
end

section
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField (PrimeField Ω) Ω}

theorem isPoint_preimageSubalgebra [Desingularization.LogResolution.FFiniteCharPos k] {C' : ValuationChart (normValuation Ω) L} (hG : C'.IsCenterOfFiniteType (groundField k Ω)) (hL : IsImageOf P L) : IsPoint (preimageSubalgebra P C' hG) := by
  obtain ⟨hpr, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨hpr⟩
  haveI : CharP Ω (ringExpChar k) := charP_of_injective_algebraMap (algebraMap k Ω).injective _
  have hG' := hG
  obtain ⟨Bg, hB, hR⟩ := hG'
  have hBL : ∀ z ∈ Bg, z ∈ L := mem_of_mem_of_isAffineModel hB
  have hBR : ∀ z ∈ Bg, z ∈ C'.R := fun z hz => by
    have : z ∈ (C'.R : Set Ω) := by rw [hR]; exact ⟨z, hz, 1, Bg.one_mem, map_one _, by rw [div_one]⟩
    exact this
  have hB0 : ∀ z ∈ Bg, P (partialInv P z) = z := fun z hz => apply_partialInv_of_exists P ((hL z).1 (hBL z hz))
  let B₀ : Subalgebra k K :=
    { carrier := {f | P f ∈ Bg}
      mul_mem' := fun {a b} ha hb => by
        show P (a * b) ∈ Bg
        rw [map_mul]; exact Bg.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by
        show P (a + b) ∈ Bg
        rw [map_add]; exact Bg.add_mem ha hb
      algebraMap_mem' := fun c => by
        show P (algebraMap k K c) ∈ Bg
        rw [AlgHom.commutes]; exact hB.1.1 _ ⟨c, rfl⟩ }
  have hmB₀ : ∀ f, f ∈ B₀ ↔ P f ∈ Bg := fun f => Iff.rfl
  have hpB : ∀ z ∈ Bg, partialInv P z ∈ B₀ := fun z hz => by rw [hmB₀, hB0 z hz]; exact hz
  have hB₀R : ∀ f ∈ B₀, f ∈ preimageSubalgebra P C' hG := fun f hf => hBR _ hf
  have hFG : B₀.FG := by
    classical
    obtain ⟨S, hS⟩ := hB.1.2.2
    refine ⟨S.image (partialInv P), le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff]
      intro f hf
      rw [Finset.coe_image] at hf
      obtain ⟨z, hz, rfl⟩ := hf
      have hzB : z ∈ Bg := by rw [hS]; exact Algebra.subset_adjoin (Or.inr hz)
      exact hpB z hzB
    · intro f hf
      have hPf : P f ∈ Bg := hf
      have hle : Bg ≤ imageSubalgebra P (Algebra.adjoin k ((S.image (partialInv P) : Finset K) : Set K)) := by
        rw [hS, Algebra.adjoin_le_iff]
        rintro z (hz | hz)
        · obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hz
          exact ⟨algebraMap k K c, Subalgebra.algebraMap_mem _ c, P.commutes c⟩
        · have hzB : z ∈ Bg := by rw [hS]; exact Algebra.subset_adjoin (Or.inr hz)
          exact ⟨partialInv P z, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)), hB0 z hzB⟩
      obtain ⟨g, hg, hge⟩ := hle hPf
      rw [← eq_of_algHom_apply_eq P hge]; exact hg
  have hFrac : IsFractionSubalgebra B₀ := by
    intro x
    obtain ⟨g, hg, h, hh, he⟩ := (hB.2.2 (P x)).1 ((hL _).2 ⟨x, rfl⟩)
    by_cases h0 : h = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      rw [h0, div_zero] at he
      rw [zero_div]; exact eq_of_algHom_apply_eq P (by rw [he, map_zero])
    · refine ⟨partialInv P g, hpB g hg, partialInv P h, hpB h hh, ?_, ?_⟩
      · intro hz; apply h0; rw [← hB0 h hh, hz, map_zero]
      · apply eq_of_algHom_apply_eq P
        rw [map_div₀, hB0 g hg, hB0 h hh]; exact he
  have hA := ((normalizationFinite_of_fFiniteCharPos k) hFG hFrac).1
  refine ⟨GlobalPresentations.normalization B₀, hA, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.2 ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    by_cases h1 : normValuation Ω (P x) = 1
    · exact Or.inl ((isUnitIn_preimageSubalgebra_iff hx).2 h1)
    · right
      have hlt : normValuation Ω (P x) < 1 := lt_of_le_of_ne (le_one_of_mem_centerRing C' _ hx) h1
      refine (isUnitIn_preimageSubalgebra_iff (sub_mem (one_mem _) hx)).2 ?_
      rw [map_sub, map_one]; exact Valuation.map_one_sub_of_lt _ hlt
  · rw [GlobalPresentations.normalization, Algebra.adjoin_le_iff]
    intro x hx
    have hx' : IsIntegral B₀ x := hx
    have hN := Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.chartRingIsIntegrallyClosed_of_charP (k := PrimeField Ω) (w := normValuation Ω) (ringExpChar k) (fun c => c.2) L (toChart C')
      (P x) ((hL _).2 ⟨x, rfl⟩)
    apply hN
    let φ : B₀ →+* C'.R := RingHom.codRestrict (P.toRingHom.comp (algebraMap B₀ K)) C'.R.toSubsemiring
      (fun b => hBR _ b.2)
    exact IsIntegral.map_of_comp_eq φ P.toRingHom (by ext; rfl) hx'
  · intro x hx
    have hx' : P x ∈ (C'.R : Set Ω) := hx
    rw [hR] at hx'
    obtain ⟨g, hg, h, hh, h1, he⟩ := hx'
    have hsub : ∀ z ∈ B₀, z ∈ GlobalPresentations.normalization B₀ := fun z hz =>
      Algebra.subset_adjoin (isIntegral_algebraMap (R := B₀) (x := (⟨z, hz⟩ : B₀)))
    refine ⟨partialInv P g, hsub _ (hpB g hg), partialInv P h, hsub _ (hpB h hh), ?_, ?_⟩
    · rw [isUnitIn_preimageSubalgebra_iff (hB₀R _ (hpB h hh)), hB0 h hh]; exact h1
    · apply eq_of_algHom_apply_eq P
      rw [map_div₀, hB0 g hg, hB0 h hh]; exact he
end

section
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField (PrimeField Ω) Ω}

noncomputable def pullbackChart [Desingularization.LogResolution.FFiniteCharPos k] (hP : IsIsometricEmbedding η P) (hL : IsImageOf P L) (C' : ValuationChart (normValuation Ω) L) (hG : C'.IsCenterOfFiniteType (groundField k Ω)) :
    LogRegularLocalRing η where
  r := C'.r
  c := C'.c
  d := C'.s
  R := preimageSubalgebra P C' hG
  x := pullbackX P C'
  y := pullbackY P C'
  W := pullbackW P C'
  pt := isPoint_preimageSubalgebra hG hL
  cen := hasCenter_preimageSubalgebra hP
  x_ne := pullbackX_ne_zero hL
  maxl := nonUnitsIn_preimageSubalgebra_eq_spanIn hL
  res := isResiduePBasisLift_pullbackW hL
  dim := hasPDegree_add_numCoords hL

variable [Desingularization.LogResolution.FFiniteCharPos k] (hP : IsIsometricEmbedding η P) (hL : IsImageOf P L) (C' : ValuationChart (normValuation Ω) L) (hG : C'.IsCenterOfFiniteType (groundField k Ω))

theorem isChart_pullbackChart : (pullbackChart hP hL C' hG).IsChart := by
  have hx : ∀ i, η.v (pullbackX P C' i) = ((normValuation Ω (C'.x i) : ℝ≥0) : ℝ) := fun i => by rw [toFun_eq_normValuation hP, apply_pullbackX hL]
  refine ⟨fun a ha => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · change ∏ i, η.v (pullbackX P C' i) ^ a i = 1 at ha
    simp only [hx] at ha
    apply C'.valIndep.2
    exact_mod_cast ha
  · have hS := Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.ValueGroupSpans.valueSpans_monomialParams (k := PrimeField Ω) (w := normValuation Ω) (fun c => c.2) (toChart C')
    have hPf : P f ≠ 0 := fun h => hf (eq_of_algHom_apply_eq P (by rw [h, map_zero]))
    obtain ⟨n, hn, α, he⟩ := hS (P f) ((hL _).2 ⟨f, rfl⟩) hPf
    refine ⟨n, α, hn, ?_⟩
    change η.v f ^ n = ∏ i, η.v (pullbackX P C' i) ^ α i
    rw [Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.ValueGroupSpans.valuation_laurentMonomial] at he
    simp only [hx, toFun_eq_normValuation hP f]
    exact_mod_cast he
  · change η.v f ≤ 1 at hf
    rw [toFun_eq_normValuation hP] at hf
    have hf' : normValuation Ω (P f) ≤ 1 := by exact_mod_cast hf
    obtain ⟨G, hGm, hGc, hlt⟩ := C'.res_int (P f) ((hL _).2 ⟨f, rfl⟩) hf'
    have hlift : G ∈ Polynomial.lifts (P : K →+* Ω) :=
      (Polynomial.lifts_iff_coeff_lifts G).2 fun i => (hL _).1 (mem_of_mem_centerRing C' _ (hGc i))
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts G).1 hlift
    have hcoef : ∀ i, P (q.coeff i) = G.coeff i := fun i => by rw [← hq, Polynomial.coeff_map]; rfl
    have hev : P (q.eval f) = G.eval (P f) := by
      rw [← hq, Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (P : K →+* Ω) f).symm
    have hmem : ∀ i, q.coeff i ∈ preimageSubalgebra P C' hG := fun i => by
      show P _ ∈ C'.R
      rw [hcoef]; exact hGc i
    refine ⟨q, hmem, ⟨G.natDegree, ?_⟩, ?_⟩
    · refine (isUnitIn_preimageSubalgebra_iff (hmem _)).2 ?_
      rw [hcoef, hGm.coeff_natDegree, map_one]
    · change η.v (q.eval f) < 1
      rw [toFun_eq_normValuation hP, hev]; exact_mod_cast hlt

theorem isImageChart_pullbackChart : IsImageChart P (pullbackChart hP hL C' hG) C' := by
  refine ⟨?_, rfl, fun i => (apply_pullbackX hL i).symm⟩
  ext z; constructor
  · intro hz; exact ⟨partialInv P z, partialInv_mem_preimageSubalgebra (hG := hG) hL hz, apply_partialInv_of_mem_centerRing hL hz⟩
  · rintro ⟨f, hf, rfl⟩; exact hf

theorem isAdaptedMonomial_pullbackChart (f : K) (h : C'.IsAdaptedMonomial (P f)) : (pullbackChart hP hL C' hG).IsAdaptedMonomial f := by
  obtain ⟨hm, h2, h3⟩ := h
  refine ⟨exists_isUnitIn_div_prod_of_isMonomial (hG := hG) hL hm, fun hv => ?_, fun hv => ?_⟩
  · change η.v f ≤ 1 at hv; rw [toFun_eq_normValuation hP] at hv
    exact h2 (by exact_mod_cast hv)
  · change η.v f < 1 at hv; rw [toFun_eq_normValuation hP] at hv
    have := h3 (by exact_mod_cast hv)
    show P (f / ∏ i, pullbackX P C' i) ∈ C'.R
    rw [map_div₀, map_prod]; simp only [apply_pullbackX hL]; exact this

theorem mem_imageSubalgebra_iff {A : Subalgebra k K} {z : Ω} : z ∈ imageSubalgebra P A ↔ ∃ x ∈ A, P x = z := Iff.rfl

theorem hasMonomialDenominators_pullbackChart (A : Subalgebra k K) (h : C'.HasMonomialDenominators (imageSubalgebra P A)) : (pullbackChart hP hL C' hG).HasMonomialDenominators A := by
  obtain ⟨hle, hden⟩ := h
  refine ⟨fun f hf => hle (mem_imageSubalgebra_iff.2 ⟨f, hf, rfl⟩), fun f hf => ?_⟩
  obtain ⟨b, hb, hbm, hfb⟩ := hden (P f) hf
  obtain ⟨b₀, hb₀, rfl⟩ := mem_imageSubalgebra_iff.1 hb
  obtain ⟨g, hg, hge⟩ := mem_imageSubalgebra_iff.1 hfb
  refine ⟨b₀, hb₀, exists_isUnitIn_div_prod_of_isMonomial (hG := hG) hL hbm, ?_⟩
  have : f * b₀ = g := eq_of_algHom_apply_eq P (by rw [map_mul]; exact hge.symm)
  rw [this]; exact hg
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.PullbackCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
universe u
theorem chartOverGroundLifts (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : ChartOverGroundLifts k := by
  intro K _ _ Ω _ _ _ η P L hP hL C' hG
  exact ⟨PullbackCharts.pullbackChart hP hL C' hG, PullbackCharts.isChart_pullbackChart hP hL C' hG, PullbackCharts.isImageChart_pullbackChart hP hL C' hG,
    fun f h => PullbackCharts.isAdaptedMonomial_pullbackChart hP hL C' hG f h, fun A h => PullbackCharts.hasMonomialDenominators_pullbackChart hP hL C' hG A h⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
