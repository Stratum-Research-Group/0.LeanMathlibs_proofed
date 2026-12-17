import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CenterRingClosure
import Desingularization.LogResolution.ThickLocalUniformization.UniqueSolutions
import Desingularization.LogResolution.ThickLocalUniformization.LiftInBall
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {p : ℕ} [Fact p.Prime] [CharP Ω p] {κ : Subfield Ω} {K : IntermediateField k Ω}

theorem isMonomial_prod_pow (C : ValuationChart (normValuation Ω) K) (α : Fin C.r → ℕ) : C.IsMonomial (∏ i, C.x i ^ α i) := by
  have h := C.isMonomial_laurentMonomial fun i => (α i : ℤ)
  simpa only [laurentMonomial, zpow_natCast] using h

theorem exists_monomial_refinement_div_mem (hT : ExistsToricRefinement k Ω (normValuation Ω)) (C : ValuationChart (normValuation Ω) K) {ι : Type u} [Fintype ι] (E : ι → Finset (Fin C.r → ℕ))
    (μ : ι → Ω) (hμ : ∀ i, C.IsMonomial (μ i)) (hle : ∀ i, ∀ α ∈ E i, ‖∏ j, C.x j ^ α j‖ ≤ ‖μ i‖) :
    ∃ C' : ValuationChart (normValuation Ω) K, IsToricRefinement C C' ∧ (∀ i, C'.IsAdaptedMonomial (μ i)) ∧ ∀ i, ∀ α ∈ E i, (∏ j, C.x j ^ α j) / μ i ∈ C'.R := by
  classical
  let Ψ : Finset Ω := Finset.univ.image μ ∪ Finset.univ.biUnion fun i => (E i).image fun α => ∏ j, C.x j ^ α j
  have h1 : ∀ i, μ i ∈ Ψ := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h2 : ∀ i, ∀ α ∈ E i, (∏ j, C.x j ^ α j) ∈ Ψ := fun i α hα =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hα⟩)
  obtain ⟨C', hLE, hsee, hdiv, -, hx, hxy, hW, hR⟩ := hT K C Ψ (fun ψ hψ => by
    rcases Finset.mem_union.1 hψ with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact hμ i
    · obtain ⟨i, -, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 h
      exact isMonomial_prod_pow C α)
  exact ⟨C', ⟨hLE, hx, hxy, hW, hR⟩, fun i => hsee _ (h1 i),
    fun i α hα => hdiv _ (h2 i α hα) _ (h1 i) (normValuation_le_iff.2 (hle i α hα))⟩

theorem exists_common_monomial_refinement (hT : ExistsToricRefinement k Ω (normValuation Ω)) (C : ValuationChart (normValuation Ω) K) {ι : Type*} [Fintype ι] (Cs : ι → ValuationChart (normValuation Ω) K)
    (h : ∀ i, IsToricRefinement C (Cs i)) : ∃ C' : ValuationChart (normValuation Ω) K, IsToricRefinement C C' ∧ ∀ i, (Cs i).R ≤ C'.R := by
  classical
  let Ψ : Finset Ω := Finset.univ.biUnion fun i => Finset.univ.image (Cs i).x
  have hΨ : ∀ ψ ∈ Ψ, C.IsMonomial ψ := by
    intro ψ hψ
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hψ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b, hb⟩ := (h i).2.1 j
    rw [hb]
    exact C.isMonomial_laurentMonomial b
  obtain ⟨C', hLE, hsees, -, -, hx, hxy, hW, hR⟩ := hT K C Ψ hΨ
  refine ⟨C', ⟨hLE, hx, hxy, hW, hR⟩, fun i => ?_⟩
  rw [(h i).2.2.2.2, ← C'.centerSubalgebra_centerRing]
  refine centerSubalgebra_mono (sup_le hLE.centerRing_le (Algebra.adjoin_le ?_))
  rintro _ ⟨j, rfl⟩
  have hm : (Cs i).x j ∈ Ψ :=
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩
  exact (hsees _ hm).2.1 ((Cs i).x_mem j).2.le

variable [CompleteSpace Ω]

theorem exists_monomial_hull_centerRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p] (ho : IsNormSurjective Ω)
    (C : ValuationChart (normValuation Ω) K) (z : C.R) :
    ∃ E : Finset (Fin C.r → ℕ), ((z : Ω) ≠ 0 → E.Nonempty) ∧
      (∀ b : ℝ, (∀ π, IsInUnitBall C.R C.x π → ‖π z‖ ≤ b) → ∀ α ∈ E, ‖∏ i, C.x i ^ α i‖ ≤ b) ∧
      ∀ (μ : Ω) (T' : Subring Ω), C.R.toSubring ≤ T' → (∀ α ∈ E, (∏ i, C.x i ^ α i) / μ ∈ T') → (z : Ω) / μ ∈ T' := by
  letI := isLocalRing_chartRing C
  refine exists_monomial_hull_of_subring (p := p) hk C C.R.toSubring (C.isNoetherianRing_centerRing hk) (isValuationLocal_centerRing C) (RingHom.id C.R) (fun _ => rfl)
    (adaptedCoordinatePoint_of_isPBasis ho C _ (isValuationLocal_centerRing C) (RingHom.id C.R) (fun _ => rfl) (isPBasis_coordInRing C hk) fun s hs => ?_) C.R le_rfl z
  have hm := (mem_maximalIdeal_chartRing_iff C s).2 (normValuation_lt_one_iff.2 hs)
  rw [← span_paramInRing C] at hm
  exact hm

theorem toricMonomializationOnBall (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (ho : IsNormSurjective Ω) (hT : ExistsToricRefinement k Ω (normValuation Ω)) : ToricMonomializationOnBall k Ω := by
  classical
  intro K C s₁ s₂ h₁ h₂
  choose E hne hb hd using exists_monomial_hull_centerRing hk p ho C
  have hmax : ∀ g : s₁, ∃ α ∈ E g, ∀ β ∈ E g, ‖∏ i, C.x i ^ β i‖ ≤ ‖∏ i, C.x i ^ α i‖ := fun g =>
    Finset.exists_max_image _ (fun α : Fin C.r → ℕ => ‖∏ i, C.x i ^ α i‖) (hne g (h₁ g g.2).1)
  choose α hα hα' using hmax
  obtain ⟨C', hR, hs, hq⟩ := exists_monomial_refinement_div_mem hT C (ι := s₁ ⊕ s₂) (Sum.elim (fun g => E g) fun q => E q.1.1)
    (Sum.elim (fun g => ∏ i, C.x i ^ α g i) fun q => laurentMonomial C.x q.1.2)
    (by rintro (g | q); exacts [isMonomial_prod_pow C _, C.isMonomial_laurentMonomial _])
    (by rintro (g | q); exacts [hα' g, hb _ _ (h₂ q q.2)])
  refine ⟨C', hR, fun g hg => ?_, fun q hq' => hd _ _ C'.R.toSubring hR.1.centerRing_le (hq (.inr ⟨q, hq'⟩))⟩
  set m := ∏ i, C.x i ^ α ⟨g, hg⟩ i
  have hm : C'.IsAdaptedMonomial m := hs (.inl ⟨g, hg⟩)
  have hu : (g : Ω) / m ∈ C'.R := hd _ _ C'.R.toSubring hR.1.centerRing_le (hq (.inl ⟨g, hg⟩))
  have m0 : m ≠ 0 := hm.1.ne_zero
  have hge : ‖m‖ ≤ ‖(g : Ω)‖ := hb _ _ (fun π hπ => ((h₁ g hg).2 π hπ).le) _ (hα ⟨g, hg⟩)
  have hu1 : ‖(g : Ω) / m‖ = 1 := le_antisymm (normValuation_le_one_iff.1 (C'.valuation_le_one hu)) (by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 m0), one_mul]
    exact hge)
  have e : (g : Ω) = g / m * m := by field_simp
  refine ⟨e ▸ (C'.isMonomial_of_valuation_eq_one hu (normValuation_eq_one_iff.2 hu1)).mul hm.1, fun _ => hR.1.centerRing_le g.2, fun h => ?_⟩
  rw [e]
  exact ValuationChart.IsMultipleOfFullMonomial.mul_left hu (hm.2.2 (normValuation_lt_one_iff.2 (hge.trans_lt (normValuation_lt_one_iff.1 h))))

theorem exists_monomial_hull_of_numParamCoords_eq_zero (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p] (ho : IsNormSurjective Ω)
    (hT : ExistsToricRefinement k Ω (normValuation Ω)) (C : ValuationChart (normValuation Ω) K) (hc : C.c = 0) (g : C.R) (hg : (g : Ω) ≠ 0) :
    ∃ E : Finset (Fin C.r → ℕ), E.Nonempty ∧ (∀ α ∈ E, ‖∏ i, C.x i ^ α i‖ ≤ ‖(g : Ω)‖) ∧
      ∀ (μ : Ω) (T' : Subring Ω), C.R.toSubring ≤ T' → (∀ α ∈ E, (∏ i, C.x i ^ α i) / μ ∈ T') → (g : Ω) / μ ∈ T' := by
  letI := isLocalRing_chartRing C
  haveI := C.isNoetherianRing_centerRing hk
  have hd := adaptedCoordinatePoint_of_isPBasis (p := p) ho C _ (isValuationLocal_centerRing C) (RingHom.id C.R) (fun _ => rfl) (isPBasis_coordInRing C hk) fun s hs => by
    have hm := (mem_maximalIdeal_chartRing_iff C s).2 (normValuation_lt_one_iff.2 hs)
    rw [← span_paramInRing C] at hm
    exact hm
  have hx : ∀ α, ((MonomialBoundsOnBall.xMonomial (coordInRing C) α : C.R) : Ω) = ∏ i, C.x i ^ α i := fun α => by
    simp only [MonomialBoundsOnBall.xMonomial]; push_cast; rfl
  obtain ⟨E, h2, h3, -⟩ := MonomialBoundsOnBall.monomialNormsBoundedOnBall p C.R Ω _ _ hd g
  have hspan : ∀ (μ : Ω) (T' : Subring Ω), C.R.toSubring ≤ T' → (∀ α ∈ E, (∏ i, C.x i ^ α i) / μ ∈ T') →
      ∀ f ∈ Ideal.span (MonomialBoundsOnBall.xMonomial (coordInRing C) '' (E : Set (Fin C.r → ℕ))), (f : Ω) / μ ∈ T' := by
    intro μ T' hle hE f hf
    induction hf using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨α, hα, rfl⟩ := hx'
      rw [hx]
      exact hE α hα
    | zero => simpa using T'.zero_mem
    | add x y _ _ ix iy =>
      rw [Subalgebra.coe_add, add_div]
      exact add_mem ix iy
    | smul a x _ ix =>
      rw [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc]
      exact mul_mem (hle a.2) ix
  refine ⟨E, ?_, fun α hα => ?_, fun μ T' h1 h => hspan μ T' h1 h _ h2⟩
  · by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    subst he
    simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at h2
    exact hg (congrArg Subtype.val h2)
  · rw [← hx]
    refine h3 _ (fun σ hσ => ?_) α hα
    obtain ⟨h1, ⟨δ, hδ, hc'⟩, hfx, hfW⟩ := hσ
    have hpt := DualDerivations.eq_of_coordinates_eq (p := p) (t := coordInRing C) (fun f => (isPBasis_coordInRing C hk f).exists) hd.le h1 hδ hc' (by
      rintro (i | j | l)
      exacts [hfx i, (Fin.cast hc j).elim0, hfW l])
    rw [hpt]
    rfl

theorem exists_monomial_refinement_mem_of_numParamCoords_eq_zero (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p] (ho : IsNormSurjective Ω)
    (hT : ExistsToricRefinement k Ω (normValuation Ω)) (C : ValuationChart (normValuation Ω) K) (hc : C.c = 0) {f : Ω} (hf : f ∈ K) (h1 : ‖f‖ ≤ 1) :
    ∃ C', IsToricRefinement C C' ∧ f ∈ C'.R := by
  classical
  obtain ⟨g, hg, h, hh, h0, rfl⟩ := C.exists_eq_div hf
  obtain ⟨Eh, hne, hb, hd⟩ := exists_monomial_hull_of_numParamCoords_eq_zero hk p ho hT C hc ⟨h, hh⟩ h0
  obtain ⟨α, hα, hα'⟩ := Finset.exists_max_image _ (fun α : Fin C.r → ℕ => ‖∏ i, C.x i ^ α i‖) hne
  set m := ∏ i, C.x i ^ α i
  have m0 : m ≠ 0 := (isMonomial_prod_pow C α).ne_zero
  have hmh : ‖h‖ ≤ ‖m‖ := by
    let V : Subring Ω := (normValuation Ω).integer
    have hV := hd m V (fun x hx => C.valuation_le_one hx) fun β hβ => normValuation_le_one_iff.2 (by
      rw [norm_div]
      exact div_le_one_of_le₀ (hα' β hβ) (norm_nonneg _))
    have hV' := normValuation_le_one_iff.1 hV
    rwa [norm_div, div_le_one (norm_pos_iff.2 m0)] at hV'
  obtain ⟨Eg, hbg, hdg⟩ : ∃ E : Finset (Fin C.r → ℕ), (∀ α ∈ E, ‖∏ i, C.x i ^ α i‖ ≤ ‖g‖) ∧
      ∀ (μ : Ω) (T' : Subring Ω), C.R.toSubring ≤ T' → (∀ α ∈ E, (∏ i, C.x i ^ α i) / μ ∈ T') → g / μ ∈ T' := by
    by_cases g0 : g = 0
    · exact ⟨∅, by simp, fun μ T' _ _ => by rw [g0, zero_div]; exact T'.zero_mem⟩
    · obtain ⟨E, -, h1, h2⟩ := exists_monomial_hull_of_numParamCoords_eq_zero hk p ho hT C hc ⟨g, hg⟩ g0
      exact ⟨E, h1, h2⟩
  have hgh : ‖g‖ ≤ ‖h‖ := by rwa [norm_div, div_le_one (norm_pos_iff.2 h0)] at h1
  obtain ⟨C', hR, -, hq⟩ := exists_monomial_refinement_div_mem hT C (ι := PUnit) (fun _ => Eg ∪ Eh) (fun _ => m) (fun _ => isMonomial_prod_pow C α)
    (fun _ β hβ => (Finset.mem_union.1 hβ).elim (fun h => (hbg β h).trans (hgh.trans hmh)) (hα' β))
  have hu : h / m ∈ C'.R := hd m C'.R.toSubring hR.1.centerRing_le fun β hβ => hq ⟨⟩ β (Finset.mem_union_right _ hβ)
  have hv : g / m ∈ C'.R := hdg m C'.R.toSubring hR.1.centerRing_le fun β hβ => hq ⟨⟩ β (Finset.mem_union_left _ hβ)
  have hu1 : ‖h / m‖ = 1 := by
    rw [norm_div, le_antisymm hmh (hb α hα), div_self (norm_ne_zero_iff.2 m0)]
  refine ⟨C', hR, ?_⟩
  rw [show g / h = g / m * (h / m)⁻¹ by field_simp]
  exact mul_mem hv (C'.inv_mem hu (normValuation_eq_one_iff.2 hu1))

variable [IsAlgClosed Ω]

theorem exists_finset_mem_localHenselization_adjoin (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hκK : ∀ c ∈ κ, c ∈ K) (hκ1 : ∀ c ∈ κ, ‖c‖ ≤ 1)
    (hnt : ∃ x ∈ K, x ≠ 0 ∧ ‖x‖ < 1) {N : ℕ} {b : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) K.val b 1) {z : Ω}
    (hz : z ∈ henselizationOver κ (normValuation Ω) (adjoinTuple K b)) (h1 : ‖z‖ ≤ 1) :
    ∃ S : Finset Ω, (∀ x ∈ S, x ∈ K ∧ ‖x‖ ≤ 1) ∧ ∀ R : Subalgebra k Ω, (↑S : Set Ω) ⊆ R → (∀ x ∈ R, ‖x‖ ≤ 1) →
      (∀ c ∈ κ, c ∈ R) → z ∈ localHenselization κ (R ⊔ Algebra.adjoin k (Set.range b)) := by
  have e1 : κ ⊓ (adjoinTuple K b).toSubfield = κ := inf_eq_left.2 fun c hc => (le_sup_left : K ≤ adjoinTuple K b) (hκK c hc)
  have e2 : (adjoinTuple K b).toSubfield = Subfield.closure ((K.toSubfield : Set Ω) ∪ Set.range b) := by
    apply le_antisymm
    · let L : IntermediateField k Ω := (Subfield.closure ((K.toSubfield : Set Ω) ∪ Set.range b)).toIntermediateField
        fun c => Subfield.subset_closure (Or.inl (K.algebraMap_mem c))
      have hL : adjoinTuple K b ≤ L := sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
        (adjoin_le_iff.2 fun x hx => Subfield.subset_closure (Or.inr hx))
      exact fun x hx => hL hx
    · refine Subfield.closure_le.2 ?_
      rintro x (hx | hx)
      exacts [(le_sup_left : K ≤ adjoinTuple K b) hx, (le_sup_right : adjoin k _ ≤ adjoinTuple K b) (subset_adjoin k _ hx)]
  rw [henselizationOver, e1, e2] at hz
  obtain ⟨S, hS, h⟩ := sharpClosureValueGaussTuple Ω κ K.toSubfield hκK (hasUniqueSolutions κ) (fun c => hκ1 c c.2) hnt N b
    (fun i => le_of_eq (normValuation_eq_one_iff.1 (hG.1 i))) (fun P d => normValuation_le_iff.1 (by
      have hP := hG.2 P d
      simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at hP
      exact hP)) z hz h1
  refine ⟨S, hS, fun R hSR hR hκ => ?_⟩
  have e3 : localizationAtNormOne R.toSubring b = (centerSubalgebra (normValuation Ω) (R ⊔ Algebra.adjoin k (Set.range b))).toSubring := by
    have hiff : ∀ x, x ∈ Subring.closure ((R.toSubring : Set Ω) ∪ Set.range b) ↔
        x ∈ R ⊔ Algebra.adjoin k (Set.range b) := by
      intro x
      constructor
      · intro hx
        refine (Subring.closure_le (t := (R ⊔ Algebra.adjoin k (Set.range b)).toSubring)).2 ?_ hx
        rintro y (hy | hy)
        exacts [(le_sup_left : R ≤ _) hy, (le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin hy)]
      · let T : Subalgebra k Ω := { Subring.closure ((R.toSubring : Set Ω) ∪ Set.range b) with
          algebraMap_mem' := fun c => Subring.subset_closure (Or.inl (R.algebraMap_mem c)) }
        have hT : R ⊔ Algebra.adjoin k (Set.range b) ≤ T := sup_le (fun x hx => Subring.subset_closure (Or.inl hx))
          (Algebra.adjoin_le fun x hx => Subring.subset_closure (Or.inr hx))
        exact fun hx => hT hx
    ext x
    exact ⟨fun ⟨g, hg, d, hd, h1, e⟩ => ⟨g, (hiff g).1 hg, d, (hiff d).1 hd, normValuation_eq_one_iff.2 h1, e⟩,
      fun ⟨g, hg, d, hd, h1, e⟩ => ⟨g, (hiff g).2 hg, d, (hiff d).2 hd, normValuation_eq_one_iff.1 h1, e⟩⟩
  rw [localHenselization_eq_henselValues, ← e3]
  have hκ' : κ.toSubring ≤ localizationAtNormOne R.toSubring b := fun c hc =>
    ⟨c, Subring.subset_closure (Or.inl (hκ c hc)), 1, one_mem _, norm_one, by simp⟩
  letI := algebraOfLE hκ'
  obtain ⟨F, z₀, hF, hz', -⟩ := h R.toSubring hSR hR (fun _ => rfl)
  exact ⟨hκ', F, z₀, hF, hz'.symm⟩

theorem henselizationEventuallyInChart (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (hO : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LocalUniformizationIffMonomialCharts k Ω (normValuation Ω)) : HenselizationEventuallyInChart k Ω := by
  classical
  intro κ K hnt hE N b hG z hz h1 C hC
  have H : IsBoundedAlgebraOverGround p κ C.R := isBoundedAlgebraOverGround_centerRing hC
  obtain ⟨S, hS, h⟩ := exists_finset_mem_localHenselization_adjoin hk (fun c hc => C.mem_of_mem_centerRing (H.gr c hc)) (fun c hc => H.le c (H.gr c hc)) hnt hG hz h1
  obtain ⟨A, hA, -⟩ := id hC
  obtain ⟨C₁, hG₁, -, hs⟩ := hE A hA (S.filter (· ≠ 0)) fun ψ hψ =>
    ⟨(hS ψ (Finset.mem_filter.1 hψ).1).1, (Finset.mem_filter.1 hψ).2⟩
  obtain ⟨C₀, -, h0, h1'⟩ := (hO κ K).2 hE C C₁ hC hG₁
  refine ⟨C₀, h0, fun C' hle => ?_⟩
  rw [localHenselization_centerSubalgebra]
  refine h C'.R (fun x hx => ?_) (fun x hx => normValuation_le_one_iff.1 (C'.valuation_le_one hx)) fun c hc => hle.centerRing_le (h0.centerRing_le (H.gr c hc))
  by_cases x0 : x = 0
  · rw [x0]
    exact C'.R.zero_mem
  · exact hle.centerRing_le (h1'.centerRing_le ((hs x (Finset.mem_filter.2 ⟨hx, x0⟩)).2.1 (normValuation_le_one_iff.2 (hS x hx).2)))

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
