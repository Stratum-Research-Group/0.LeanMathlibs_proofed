import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.ThickLocalUniformization.LiftInBall
open IntermediateField Matrix
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ValuationNorm
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

section
variable {F : Type u} [Field F] (v : Valuation F ℝ≥0)

noncomputable def toAbsoluteValue : AbsoluteValue F ℝ where
  toFun x := v x
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have h : v (x + y) ≤ v x + v y := (v.map_add x y).trans (max_le (le_add_right le_rfl) (le_add_left le_rfl))
    exact_mod_cast h

@[reducible] noncomputable def toNormedField : NormedField F := (toAbsoluteValue v).toNormedField

theorem toNormedField_norm (x : F) : letI := toNormedField v; ‖x‖ = (v x : ℝ) := rfl

theorem isUltrametricDist_toNormedField : letI := toNormedField v; IsUltrametricDist F := by
  letI := toNormedField v
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  have h := v.map_add x y
  show ((v (x + y) : ℝ≥0) : ℝ) ≤ max (v x : ℝ) (v y : ℝ)
  exact_mod_cast h

theorem completeSpace_toNormedField (h : Desingularization.LogResolution.ThickLocalUniformization.IsCompleteValuation v) : letI := toNormedField v; CompleteSpace F := by
  letI := toNormedField v
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  rw [Metric.cauchySeq_iff] at hx
  obtain ⟨y, hy⟩ := h x fun ε hε => by
    obtain ⟨N, hN⟩ := hx ε (by exact_mod_cast hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [dist_eq_norm] at this
    exact_mod_cast (show ((v (x m - x n) : ℝ≥0) : ℝ) < ε from this)
  refine ⟨y, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hy ⟨ε, hε.le⟩ (by exact_mod_cast hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact_mod_cast (show ((v (x n - y) : ℝ≥0) : ℝ) < ε from hN n hn)
end

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

def coordInRing (C : ValuationChart w K) (i : C.CoordinateIndex) : C.R := ⟨C.coords i, C.coords_mem i⟩
theorem logNormalizer_mem (C : ValuationChart w K) (i : C.CoordinateIndex) : C.logNormalizer i ∈ C.R := by
  rcases i with j | j
  · exact (C.x_mem j).1
  · exact C.R.one_mem
def nuInRing (C : ValuationChart w K) (i : C.CoordinateIndex) : C.R := ⟨C.logNormalizer i, logNormalizer_mem C i⟩

theorem spansByPMonomials_coordInRing (hS : ChartCoordsSpanPBasis k Ω w) (C : ValuationChart w K) : DualDerivations.SpansByPMonomials (ringExpChar Ω) (coordInRing C) := by
  intro f
  obtain ⟨a, ha, hf⟩ := (hS K C).1 f f.2
  refine ⟨fun I => ⟨a I, ha I⟩, Subtype.ext ?_⟩
  simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial] at hf ⊢
  push_cast
  exact hf

theorem isPBasis_coordInRing (hS : ChartCoordsSpanPBasis k Ω w) (C : ValuationChart w K) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis (ringExpChar Ω) (coordInRing C) := by
  intro f
  obtain ⟨a, ha⟩ := spansByPMonomials_coordInRing hS C f
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨c, -, hu⟩ := C.pb f (C.mem_of_mem_centerRing f.2)
  have key : ∀ b : (C.CoordinateIndex → Fin (ringExpChar Ω)) → C.R,
      f = ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial (ringExpChar Ω) (coordInRing C) I * b I ^ ringExpChar Ω → (fun I => (b I : Ω)) = c := fun b hb =>
    hu _ ⟨fun I => C.mem_of_mem_centerRing (b I).2, by
      have h := congrArg Subtype.val hb
      simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial] at h
      push_cast at h
      exact h⟩
  funext I
  exact Subtype.ext ((congrFun (key b hb) I).trans (congrFun (key a ha) I).symm)

theorem charP_centerRing (C : ValuationChart w K) (p : ℕ) [CharP Ω p] : CharP C.R p :=
  (RingHom.charP_iff_charP (algebraMap k C.R) p).1 ((RingHom.charP_iff_charP (algebraMap k Ω) p).2 inferInstance)

theorem charP_field_of_charP (Ω : Type u) [Field Ω] [Algebra k Ω] (F : Type u) [Field F] [Algebra k F] (p : ℕ) [CharP Ω p] : CharP F p :=
  (RingHom.charP_iff_charP (algebraMap k F) p).1 ((RingHom.charP_iff_charP (algebraMap k Ω) p).2 inferInstance)

variable {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

theorem valuation_le_one_of_isUniformlyClose {C : ValuationChart w K} {P Q : C.R →ₐ[k] F} (hP : ∀ f, v (P f) ≤ 1) (h : IsUniformlyClose v C P Q) (f : C.R) :
    v (Q f) ≤ 1 := by
  obtain ⟨θ, hθ, h⟩ := h
  have e : Q f = P f + (Q f - P f) := by ring
  rw [e]
  exact (v.map_add _ _).trans (max_le (hP f) ((h f).trans hθ.le))

theorem valuation_sub_le_of_coordInRing_sub_le [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (hS : ChartCoordsSpanPBasis k Ω w) {C : ValuationChart w K}
    {P Q : C.R →ₐ[k] F} (hP : ∀ f, v (P f) ≤ 1) (hU : IsUniformlyClose v C P Q) (δ : ℝ≥0)
    (ht : ∀ i, v (Q (coordInRing C i) - P (coordInRing C i)) ≤ δ) (f : C.R) : v (Q f - P f) ≤ δ := by
  letI := toNormedField v
  haveI := isUltrametricDist_toNormedField v
  haveI := charP_centerRing C (ringExpChar Ω)
  haveI := charP_field_of_charP (k := k) Ω F (ringExpChar Ω)
  have hQ := valuation_le_one_of_isUniformlyClose v hP hU
  obtain ⟨θ, hθ, h⟩ := hU
  have := DualDerivations.normSubLeOfCoordinates (ringExpChar Ω) C.R F (coordInRing C) (spansByPMonomials_coordInRing hS C) (P : C.R →+* F) (Q : C.R →+* F)
    (fun f => by exact_mod_cast (show v (P f) ≤ 1 from hP f)) (fun f => by exact_mod_cast (show v (Q f) ≤ 1 from hQ f))
    θ δ (by exact_mod_cast hθ) δ.2 (fun f => by exact_mod_cast (show v (Q f - P f) ≤ θ from h f))
    (fun i => by exact_mod_cast (show v (Q (coordInRing C i) - P (coordInRing C i)) ≤ δ from ht i)) f
  exact_mod_cast (show ((v (Q f - P f) : ℝ≥0) : ℝ) ≤ δ from this)

theorem valuation_map_eq_one_of_valuation_eq_one {C : ValuationChart w K} (P : C.R →ₐ[k] F) (hP : ∀ f, v (P f) ≤ 1) (e : C.R) (he : w e = 1) : v (P e) = 1 := by
  have he0 : (e : Ω) ≠ 0 := by intro h0; rw [h0] at he; simp at he
  have h1 : e * ⟨(e : Ω)⁻¹, C.inv_mem e.2 he⟩ = 1 := Subtype.ext (mul_inv_cancel₀ he0)
  have h2 : v (P e) * v (P ⟨(e : Ω)⁻¹, C.inv_mem e.2 he⟩) = 1 := by rw [← map_mul, ← map_mul, h1, map_one, map_one]
  refine le_antisymm (hP e) ?_
  calc (1 : ℝ≥0) = _ := h2.symm
    _ ≤ v (P e) * 1 := mul_le_mul' le_rfl (hP _)
    _ = _ := mul_one _

section
variable {C : ValuationChart w K} (P Q : C.R →ₐ[k] F)
theorem valuation_le_of_sub_le_mul {δ : ℝ≥0} (hδ : δ ≤ 1) {a : C.R} (ha : v (Q a - P a) ≤ δ * v (P a)) :
    v (Q a) ≤ v (P a) := by
  have e : Q a = P a + (Q a - P a) := by ring
  rw [e]
  refine (v.map_add _ _).trans (max_le le_rfl (ha.trans ?_))
  calc δ * v (P a) ≤ 1 * v (P a) := mul_le_mul' hδ le_rfl
    _ = v (P a) := one_mul _

theorem valuation_sub_le_mul_apply_mul {δ : ℝ≥0} (hδ : δ ≤ 1) {a b : C.R} (ha : v (Q a - P a) ≤ δ * v (P a))
    (hb : v (Q b - P b) ≤ δ * v (P b)) : v (Q (a * b) - P (a * b)) ≤ δ * v (P (a * b)) := by
  have e : Q (a * b) - P (a * b) = (Q a - P a) * Q b + P a * (Q b - P b) := by
    simp only [map_mul]; ring
  rw [e, map_mul P, map_mul v (P a)]
  refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · calc _ ≤ (δ * v (P a)) * v (P b) := mul_le_mul' ha (valuation_le_of_sub_le_mul v P Q hδ hb)
      _ = _ := by ring
  · calc _ ≤ v (P a) * (δ * v (P b)) := mul_le_mul' le_rfl hb
      _ = _ := by ring

theorem valuation_sub_le_mul_apply_pow {δ : ℝ≥0} (hδ : δ ≤ 1) {a : C.R} (ha : v (Q a - P a) ≤ δ * v (P a)) (n : ℕ) :
    v (Q (a ^ n) - P (a ^ n)) ≤ δ * v (P (a ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact valuation_sub_le_mul_apply_mul v P Q hδ ih ha
end

theorem exists_eq_mul_prod_pow_of_isMonomial (hM : MonomialProperties k Ω w) (C : ValuationChart w K) (f : C.R) (hf : C.IsMonomial f) :
    ∃ (e : C.R) (a : Fin C.r → ℕ), w e = 1 ∧ f = e * ∏ i, coordInRing C (Sum.inl i) ^ a i := by
  obtain ⟨e, he, he1, a, hfa⟩ := hf
  have he0 : e ≠ 0 := by intro h0; rw [h0] at he1; simp at he1
  have hxa : (∏ i, C.x i ^ a i) ∈ C.R := by
    have : (∏ i, C.x i ^ a i) = e⁻¹ * f := by rw [hfa, ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
    rw [this]; exact C.R.mul_mem (C.inv_mem he he1) f.2
  have ha := (hM K C).1 a hxa
  refine ⟨⟨e, he⟩, fun i => (a i).toNat, he1, Subtype.ext ?_⟩
  rw [hfa, Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [SubmonoidClass.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg (ha i)]
  rfl

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ValuationNorm

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ValuationNorm
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem nearPointLipschitz_of_chartCoordsSpanPBasis (p : ℕ) [Fact p.Prime] [CharP Ω p] (hS : ChartCoordsSpanPBasis k Ω w) (hM : MonomialProperties k Ω w) : NearPointLipschitz k Ω w := by
  obtain rfl := eq_ringExpChar_of_charP (Ω := Ω) p
  intro K C F _ _ v P Q δ hP hN hδ
  have hP1 : ∀ f, v (P f) ≤ 1 := fun f => (hP f).1
  have ht : ∀ i, v (Q (coordInRing C i) - P (coordInRing C i)) ≤ δ := fun i => by
    calc _ ≤ δ * v (P (nuInRing C i)) := hN.2 i (coordInRing C i) (nuInRing C i) rfl rfl
      _ ≤ δ * 1 := mul_le_mul' le_rfl (hP1 _)
      _ = δ := mul_one _
  refine ⟨valuation_sub_le_of_coordInRing_sub_le v hS hP1 hN.1 δ ht, fun f hf => ?_⟩
  obtain ⟨e, a, he1, hfe⟩ := exists_eq_mul_prod_pow_of_isMonomial hM C f hf
  have hgx : ∀ i, v (Q (coordInRing C (Sum.inl i)) - P (coordInRing C (Sum.inl i))) ≤ δ * v (P (coordInRing C (Sum.inl i))) := fun i =>
    hN.2 (Sum.inl i) _ _ rfl rfl
  have hge : v (Q e - P e) ≤ δ * v (P e) := by
    rw [valuation_map_eq_one_of_valuation_eq_one v P hP1 _ he1, mul_one]; exact valuation_sub_le_of_coordInRing_sub_le v hS hP1 hN.1 δ ht _
  have hgp : v (Q (∏ i, coordInRing C (Sum.inl i) ^ a i) - P (∏ i, coordInRing C (Sum.inl i) ^ a i)) ≤
      δ * v (P (∏ i, coordInRing C (Sum.inl i) ^ a i)) :=
    Finset.prod_induction _ (fun g => v (Q g - P g) ≤ δ * v (P g))
      (fun _ _ h1 h2 => valuation_sub_le_mul_apply_mul v P Q hδ h1 h2) (by simp)
      (fun i _ => valuation_sub_le_mul_apply_pow v P Q hδ (hgx i) _)
  rw [hfe]; exact valuation_sub_le_mul_apply_mul v P Q hδ hge hgp

theorem nearRestrictOfLE_of_nearPointLipschitz (hL : NearPointLipschitz k Ω w) : NearRestrictOfLE k Ω w := by
  intro K C C' hle hCC' F _ _ v P Q δ hP hN hδ
  obtain ⟨h1, h2⟩ := hL K C' F v P Q δ hP hN hδ
  obtain ⟨θ, hθ, hU⟩ := hN.1
  refine ⟨⟨θ, hθ, fun f => hU _⟩, ?_⟩
  intro i f n hf hn
  simp only [AlgHom.comp_apply]
  rcases i with i | i
  · have hfn : f = n := Subtype.ext (hf.trans hn.symm)
    subst hfn
    apply h2
    show C'.IsMonomial (f : Ω)
    rw [hf]
    exact hCC'.2 i
  · have hn1 : n = 1 := Subtype.ext hn
    subst hn1
    simp only [map_one, mul_one]
    exact h1 _

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
