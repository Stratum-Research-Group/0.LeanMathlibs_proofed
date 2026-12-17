import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.LaurentMonomialFractions
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

namespace IntegralFractions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have e : b = a + (b - a) := by ring
  have h' : ‖b - a‖ < ‖a‖ := by rw [norm_sub_rev]; exact h
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h').symm]
  exact max_eq_left h'.le

theorem norm_lt_of_norm_sub_lt {a b : Ω} {c : ℝ} (ha : ‖a‖ < c) (h : ‖a - b‖ < c) : ‖b‖ < c := by
  have e : b = a + -(a - b) := by ring
  rw [e]; exact norm_add_lt_of_lt ha (by rw [norm_neg]; exact h)

variable {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {π : C.R →ₐ[k] Ω}

theorem norm_coe_le_one (r : C.R) : ‖(r : Ω)‖ ≤ 1 := normValuation_le_one_iff.1 (C.valuation_le_one r.2)

theorem norm_apply_eq_one_of_norm_eq_one (hπ : IsValuationPoint C.R C.x π) (r : C.R) (h : ‖(r : Ω)‖ = 1) : ‖π r‖ = 1 := by
  have hi : (r : Ω)⁻¹ ∈ C.R := by
    have := inv_mem_centerSubalgebra (w := normValuation Ω) (B := C.R) (by rw [C.centerSubalgebra_centerRing]; exact r.2) (normValuation_eq_one_iff.2 h)
    rwa [C.centerSubalgebra_centerRing] at this
  have hr0 : (r : Ω) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hm : r * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [hr0])
  have h1 := congrArg (fun z => ‖π z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at h1
  have a1 := (hπ.1 r).1
  have a2 := (hπ.1 ⟨_, hi⟩).1
  by_contra hne
  have hlt : ‖π r‖ < 1 := lt_of_le_of_ne a1 hne
  have : ‖π r‖ * ‖π ⟨_, hi⟩‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) a2) hlt
  rw [h1] at this; exact lt_irrefl _ this

variable (π) in
def IsIntegralFractionWithResidue (s : Ω) : Prop := IsFractionDefinedAt π s ∧ ‖s‖ ≤ 1 ∧ ‖evalFraction π s‖ ≤ 1 ∧ ∃ r : C.R, ‖s - r‖ < 1 ∧ ‖evalFraction π s - π r‖ < 1

theorem isIntegralFractionWithResidue_coe (hπ : IsValuationPoint C.R C.x π) (r : C.R) : IsIntegralFractionWithResidue π r :=
  ⟨isFractionDefinedAt_coe r, norm_coe_le_one r, by rw [evalFraction_coe]; exact (hπ.1 r).1, r, by simp, by rw [evalFraction_coe]; simp⟩

theorem isIntegralFractionWithResidue_add {s t : Ω} (hs : IsIntegralFractionWithResidue π s) (ht : IsIntegralFractionWithResidue π t) : IsIntegralFractionWithResidue π (s + t) := by
  obtain ⟨gs, ns, vs, r, hr, hvr⟩ := hs
  obtain ⟨gt, nt, vt, r', hr', hvr'⟩ := ht
  obtain ⟨g, hv⟩ := isFractionDefinedAt_add gs gt
  refine ⟨g, norm_add_le_of_le ns nt, by rw [hv]; exact norm_add_le_of_le vs vt, r + r', ?_, ?_⟩
  · have : s + t - ((r + r' : C.R) : Ω) = (s - r) + (t - r') := by push_cast; ring
    rw [this]; exact norm_add_lt_of_lt hr hr'
  · have : evalFraction π (s + t) - π (r + r') = (evalFraction π s - π r) + (evalFraction π t - π r') := by rw [hv, map_add]; ring
    rw [this]; exact norm_add_lt_of_lt hvr hvr'

theorem isIntegralFractionWithResidue_mul (hπ : IsValuationPoint C.R C.x π) {s t : Ω} (hs : IsIntegralFractionWithResidue π s) (ht : IsIntegralFractionWithResidue π t) : IsIntegralFractionWithResidue π (s * t) := by
  obtain ⟨gs, ns, vs, r, hr, hvr⟩ := hs
  obtain ⟨gt, nt, vt, r', hr', hvr'⟩ := ht
  obtain ⟨g, hv⟩ := isFractionDefinedAt_mul gs gt
  refine ⟨g, by rw [norm_mul]; exact mul_le_one₀ ns (norm_nonneg _) nt,
    by rw [hv, norm_mul]; exact mul_le_one₀ vs (norm_nonneg _) vt, r * r', ?_, ?_⟩
  · have : s * t - ((r * r' : C.R) : Ω) = s * (t - r') + (r' : Ω) * (s - r) := by push_cast; ring
    rw [this]
    refine norm_add_lt_of_lt ?_ ?_
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ns) hr'
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_le_one r')) hr
  · have : evalFraction π (s * t) - π (r * r') = evalFraction π s * (evalFraction π t - π r') + π r' * (evalFraction π s - π r) := by
      rw [hv, map_mul]; ring
    rw [this]
    refine norm_add_lt_of_lt ?_ ?_
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) vs) hvr'
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hπ.1 r').1) hvr

variable (π) in
def integralFractionSubalgebra (hπ : IsValuationPoint C.R C.x π) : Subalgebra k Ω where
  carrier := {s | IsIntegralFractionWithResidue π s}
  mul_mem' := fun hs ht => isIntegralFractionWithResidue_mul hπ hs ht
  add_mem' := fun hs ht => isIntegralFractionWithResidue_add hs ht
  algebraMap_mem' := fun c => isIntegralFractionWithResidue_coe hπ (algebraMap k C.R c)

end IntegralFractions

namespace IntegralFractions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {π : C.R →ₐ[k] Ω}

theorem sup_adjoin_le_integralFractionSubalgebra (hπ : IsValuationPoint C.R C.x π) (C' : ValuationChart (normValuation Ω) K) (hx : ∀ i, ∃ a, C'.x i = laurentMonomial C.x a) :
    C.R ⊔ Algebra.adjoin k (Set.range C'.x) ≤ integralFractionSubalgebra π hπ := by
  refine sup_le (fun r hr => isIntegralFractionWithResidue_coe hπ ⟨r, hr⟩) (Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_))
  obtain ⟨a, ha⟩ := hx i
  have h1 : ‖C'.x i‖ < 1 := normValuation_lt_one_iff.1 (C'.x_mem i).2
  show IsIntegralFractionWithResidue π (C'.x i)
  rw [ha] at h1 ⊢
  have hv := norm_evalFraction_laurentMonomial hπ a
  refine ⟨(evalFraction_laurentMonomial hπ a).1, h1.le, by rw [hv]; exact h1.le, 0, by simpa using h1, ?_⟩
  simp only [map_zero, sub_zero]; rw [hv]; exact h1

theorem isFractionDefinedAt_and_norm_evalFraction_le_one (hπ : IsValuationPoint C.R C.x π) {S : Subalgebra k Ω} (hS : S ≤ integralFractionSubalgebra π hπ) {f : Ω} (hf : f ∈ centerLocalization (normValuation Ω) S) :
    IsFractionDefinedAt π f ∧ ‖evalFraction π f‖ ≤ 1 ∧ (‖f‖ < 1 → ‖evalFraction π f‖ < 1) ∧
      ((∀ r : C.R, ‖π r - r‖ < 1) → ‖evalFraction π f - f‖ < 1) := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  obtain ⟨gg, ng, vg, rg, hrg, hvrg⟩ := hS hg
  obtain ⟨gh, nh, vh, rh, hrh, hvrh⟩ := hS hh
  have hh1' : ‖h‖ = 1 := normValuation_eq_one_iff.1 hh1
  have hrh1 : ‖(rh : Ω)‖ = 1 := by rw [norm_eq_of_norm_sub_lt (by rw [hh1']; exact hrh), hh1']
  have hprh := norm_apply_eq_one_of_norm_eq_one hπ rh hrh1
  have hvh1 : ‖evalFraction π h‖ = 1 := by
    rw [norm_eq_of_norm_sub_lt (a := π rh) (by rw [norm_sub_rev, hprh]; exact hvrh), hprh]
  have hvh0 : evalFraction π h ≠ 0 := by intro h0; rw [h0, norm_zero] at hvh1; exact zero_ne_one hvh1
  obtain ⟨gf, hvf⟩ := isFractionDefinedAt_div gg gh hvh0
  refine ⟨gf, by rw [hvf, norm_div, hvh1, div_one]; exact vg, fun hlt => ?_, fun hB => ?_⟩
  · rw [norm_div, hh1', div_one] at hlt
    have hrg1 : ‖(rg : Ω)‖ < 1 := norm_lt_of_norm_sub_lt hlt hrg
    have hp : ‖π rg‖ < 1 := (hπ.1 rg).2 hrg1
    rw [hvf, norm_div, hvh1, div_one]
    have e : evalFraction π g = (evalFraction π g - π rg) + π rg := by ring
    rw [e]; exact norm_add_lt_of_lt hvrg hp
  · have near : ∀ (s : Ω) (r : C.R), ‖s - r‖ < 1 → ‖evalFraction π s - π r‖ < 1 → ‖evalFraction π s - s‖ < 1 := by
      intro s r h1 h2
      have e : evalFraction π s - s = (evalFraction π s - π r) + ((π r - r) + -(s - r)) := by ring
      rw [e]; exact norm_add_lt_of_lt h2 (norm_add_lt_of_lt (hB r) (by rw [norm_neg]; exact h1))
    have hg' := near g rg hrg hvrg
    have hh' := near h rh hrh hvrh
    have hh0 : h ≠ 0 := by intro h0; rw [h0, norm_zero] at hh1'; exact zero_ne_one hh1'
    have e : evalFraction π (g / h) - g / h = ((evalFraction π g - g) * h + -(g * (evalFraction π h - h))) / (evalFraction π h * h) := by
      rw [hvf]; field_simp; ring
    rw [e, norm_div, norm_mul, hvh1, hh1', mul_one, div_one]
    refine norm_add_lt_of_lt ?_ ?_
    · rw [norm_mul, hh1', mul_one]; exact hg'
    · rw [norm_neg, norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ng) hh'

end IntegralFractions

open Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IntegralFractions

theorem pointsLiftAlongToricRefinement_of_uniformlyClose {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (hD : ChartGroundedOfDenOverOrLE k Ω (normValuation Ω)) (hU : UniformlyCloseOfGroundClose k Ω (normValuation Ω)) : PointsLiftAlongToricRefinement k Ω := by
  intro K C C' hle hT π hπ
  obtain ⟨hLE, hx, -, -, hR⟩ := hT
  have hST := sup_adjoin_le_integralFractionSubalgebra hπ C' hx
  have hq : ∀ f : C'.R, _ := fun f =>
    isFractionDefinedAt_and_norm_evalFraction_le_one hπ hST (show (f : Ω) ∈ centerLocalization (normValuation Ω) _ from (SetLike.ext_iff.1 hR (f : Ω)).1 f.2)
  let π' : C'.R →ₐ[k] Ω :=
    { toFun := fun f => evalFraction π f
      map_one' := by
        have := evalFraction_coe (π := π) 1
        simp only [OneMemClass.coe_one, map_one] at this; exact this
      map_mul' := fun f g => (isFractionDefinedAt_mul (hq f).1 (hq g).1).2
      map_zero' := by
        have := evalFraction_coe (π := π) 0
        simp only [ZeroMemClass.coe_zero, map_zero] at this; exact this
      map_add' := fun f g => (isFractionDefinedAt_add (hq f).1 (hq g).1).2
      commutes' := fun c => by
        have := evalFraction_coe (π := π) (algebraMap k C.R c)
        rw [AlgHom.commutes] at this; exact this }
  have hπ'f : ∀ f : C'.R, π' f = evalFraction π f := fun _ => rfl
  have hxv : ∀ i, ‖evalFraction π (C'.x i)‖ = ‖C'.x i‖ := fun i => by
    obtain ⟨a, ha⟩ := hx i; rw [ha]; exact norm_evalFraction_laurentMonomial hπ a
  refine ⟨π', ⟨fun f => ⟨(hq f).2.1, (hq f).2.2.1⟩, fun i f hf => by rw [hπ'f, hf]; exact hxv i⟩,
    AlgHom.ext fun r => ?_, fun hB => ⟨?_, fun i f hf => ?_⟩⟩
  · show evalFraction π (r : Ω) = π r
    exact evalFraction_coe r
  · obtain ⟨θ, hθ, hB1⟩ := hB.1
    obtain ⟨κ, B, hB'⟩ := C.aff
    have hG : C.IsCenterOfFiniteType κ := ⟨B, hB'⟩
    have H : IsBoundedAlgebraOverGround p κ C.R := isBoundedAlgebraOverGround_centerRing hG
    have h0 : 0 ≤ θ := (norm_nonneg _).trans (hB1 0)
    obtain ⟨θ', h1, h2⟩ := hU κ K C' ((hD κ K C').2 C hG hLE) Ω (normValuation Ω) C'.R.val π'
      (fun f => ⟨C'.valuation_le_one f.2, fun h => h⟩) (fun f => normValuation_lt_one_iff.2 ((hq f).2.2.2 fun r => (hB1 r).trans_lt hθ))
      ⟨⟨θ, h0⟩, hθ, fun f hf => by
        have := hB1 ⟨f, H.gr _ hf⟩
        rw [← evalFraction_coe (π := π)] at this; exact this⟩
    exact ⟨θ', h1, fun f => h2 f⟩
  · obtain ⟨a, ha⟩ := hx i
    have hB2 : ∀ j, ‖π (monomialCoord C j) - C.x j‖ < ‖C.x j‖ := fun j => hB.2 j (monomialCoord C j) rfl
    rw [hπ'f, hf, ha]
    exact norm_evalFraction_laurentMonomial_sub_lt hπ hB2 a

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
