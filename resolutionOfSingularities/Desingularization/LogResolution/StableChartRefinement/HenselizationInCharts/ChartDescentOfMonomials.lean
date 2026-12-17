import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ValuationChartHenselization
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators

omit [IsUltrametricDist Ω] in
theorem eq_of_hasPDegree_fieldRange (p : ℕ) [Fact p.Prime] [CharP Ω p] {K : IntermediateField k Ω} (ϑ : K →ₐ[k] Ω) {m n : ℕ}
    (h1 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K m) (h2 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p ϑ.fieldRange n) : m = n := by
  haveI : CharP K p := RingHom.charP K.val.toRingHom Subtype.val_injective p
  haveI : CharP ϑ.fieldRange p := RingHom.charP ϑ.fieldRange.val.toRingHom Subtype.val_injective p
  obtain ⟨t, ht⟩ := h1
  exact (PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p) _ (PBasisComponents.frobeniusFiniteOfHasPDegree (p := p) _ n h2)).2 m n
    ⟨_, ValuationClosure.isPBasis_map_ringEquiv ht ϑ.equivFieldRange.toRingEquiv⟩ h2

theorem existsChartDescent_of_monomialProperties [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hM : MonomialProperties k Ω (normValuation Ω)) : ExistsChartDescent k Ω := by
  classical
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  intro κ K A₁ A₂ C₂ ϑ hκ κ' C' hκ' hlk hT hT' hr hA₁ hA₂ hR₂ hG' hϑ hA₂l hm hDen hx₂
  have hG₂ : C₂.IsCenterOfFiniteType κ := ⟨A₂, hA₂, hR₂⟩
  have H' : IsBoundedAlgebraOverGround (ringExpChar Ω) κ' C'.R := isBoundedAlgebraOverGround_centerRing hG'
  have H₂ : IsBoundedAlgebraOverGround (ringExpChar Ω) κ C₂.R := isBoundedAlgebraOverGround_centerRing hG₂
  have hd' := isNoetherianLocalClosure_centerRing hk (ringExpChar Ω) C' hT'
  have hd₂ := isNoetherianLocalClosure_centerRing hk (ringExpChar Ω) C₂ hT
  have hR₂' : C₂.R = centerSubalgebra (normValuation Ω) A₂ := SetLike.ext' hR₂
  have lh' : ∀ {z}, z ∈ localHenselization κ' C'.R → z ∈ centerRingClosure C' := mem_centerRingClosure_of_mem_localHenselization C' (isNoetherianRing_centerRing_and_small_mem_pow hk _ C' hT').1
  have lh₂ : ∀ {z}, z ∈ localHenselization κ C₂.R → z ∈ centerRingClosure C₂ := mem_centerRingClosure_of_mem_localHenselization C₂ (isNoetherianRing_centerRing_and_small_mem_pow hk _ C₂ hT).1
  have h2l : C₂.R ≤ H'.henselizationSubalgebra := hR₂' ▸ H'.centerSubalgebra_le_of_le fun f hf => H'.mem_henselizationSubalgebra_iff.2 (hA₂l f hf)
  have h2H : ∀ f ∈ C₂.R, f ∈ centerRingClosure C' := fun f hf => lh' (H'.mem_henselizationSubalgebra_iff.1 (h2l hf))
  have hHH : centerRingClosure C₂ ≤ centerRingClosure C' := Subring.topologicalClosure_minimal _ h2H (Subring.isClosed_topologicalClosure _)
  have hC'H : ∀ f ∈ C'.R, f ∈ centerRingClosure C' := fun f hf => C'.R.toSubring.le_topologicalClosure hf
  let S : Subalgebra κ Ω := { centerRingClosure C' with algebraMap_mem' := fun c => h2H _ (H₂.gr _ c.2) }
  set μ := ∏ i, C'.x i with hμ
  have μ0 : μ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C'.monomialCoords_ne_zero i
  have μH : μ ∈ centerRingClosure C' := hC'H _ (prod_mem fun i _ => (C'.x_mem i).1)
  have μ1 : ‖μ‖ < 1 := by
    rw [hμ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hr⟩), norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (H'.le _ (prod_mem fun i _ => (C'.x_mem i).1))).trans_lt
      (normValuation_lt_one_iff.1 (C'.x_mem _).2)
  have hp0 : ringExpChar Ω ≠ 0 := (Fact.out : (ringExpChar Ω).Prime).ne_zero
  have small : ∀ z ∈ centerRingClosure C', ‖μ ^ ringExpChar Ω * z‖ < 1 := fun z hz => by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (hd'.loc.le z hz)).trans_lt (pow_lt_one₀ (norm_nonneg _) μ1 hp0)
  have appr := fun N {z} (hz : z ∈ localHenselization κ C₂.R) => exists_eq_add_pow_mul_of_mem_centerRingClosure C₂ hd₂ (centerRingClosure C') hHH (μ := μ)
    (fun f hf h1 => ⟨f / μ, lh' (hm f hf h1), by field_simp⟩) N (lh₂ hz)
  obtain ⟨S₂, hS₂⟩ := hA₂.exists_finset_eq_adjoin_union
  let T₂ : Finset Ω := S₂ ∪ Finset.univ.image C₂.coords
  have hA2R : ∀ f ∈ A₂, f ∈ C₂.R := fun f hf => hR₂' ▸ le_centerSubalgebra A₂ hf
  have h22 : ∀ f ∈ A₂, f ∈ Algebra.adjoin κ (T₂ : Set Ω) := fun f hf =>
    Algebra.adjoin_mono (Finset.coe_subset.2 Finset.subset_union_left) ((mem_adjoin_union_iff_mem_adjoin hk κ _).1 (hS₂ ▸ hf))
  have h2R : ∀ f ∈ Algebra.adjoin κ (T₂ : Set Ω), f ∈ C₂.R := fun f hf => by
    have : Algebra.adjoin k ((κ : Set Ω) ∪ T₂) ≤ C₂.R := Algebra.adjoin_le (by
      rintro x (hx | hx)
      · exact H₂.gr x hx
      · rcases Finset.mem_union.1 hx with hx | hx
        · exact hA2R x (hS₂ ▸ Algebra.subset_adjoin (Or.inr hx))
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact C₂.coords_mem i)
    exact this ((mem_adjoin_union_iff_mem_adjoin hk κ _).2 hf)
  have hcen : centerLocalizationSet (normValuation Ω) (Algebra.adjoin κ (T₂ : Set Ω) : Set Ω) = C₂.R := by
    ext x
    constructor
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      rw [div_eq_mul_inv]; exact mul_mem (h2R g hg) (C₂.inv_mem (h2R h hh) h1)
    · rw [hR₂]; rintro ⟨g, hg, h, hh, h1, rfl⟩; exact ⟨g, h22 g hg, h, h22 h hh, h1, rfl⟩
  have monoS : ∀ b, C'.IsMonomial b → IsUnitTimesMonomial (normValuation Ω) S C'.x b := fun b ⟨e, he, h1, α, hb⟩ => ⟨e, hC'H e he, h1, α, hb⟩
  have happ : ∀ f ∈ C'.R, ∃ q, (∃ z ∈ centerRingClosure C', f = q + μ ^ ringExpChar Ω * z) ∧ ∃ b ∈ Algebra.adjoin κ (T₂ : Set Ω),
      IsUnitTimesMonomial (normValuation Ω) S C'.x b ∧ q * b ∈ Algebra.adjoin κ (T₂ : Set Ω) := fun f hf => by
    obtain ⟨_, ⟨b, hb, rfl⟩, mb, a, ha, hab⟩ := hDen.2 f hf
    have hbR : ϑ b ∈ C'.R := hDen.1 ⟨b, hb, rfl⟩
    obtain ⟨N, hN⟩ := (hM _ C').2.2.1 _ hbR mb
    obtain ⟨a₀, ha₀, s, hs, ea⟩ := appr (N + ringExpChar Ω) (hϑ a ha)
    obtain ⟨b₀, hb₀, s', hs', eb⟩ := appr (N + ringExpChar Ω) (hϑ b hb)
    have b0 : ϑ b ≠ 0 := mb.ne_zero
    have hab' : ϑ a = f * ϑ b := hab
    set n := μ ^ N / ϑ b
    have hn : n ∈ centerRingClosure C' := hC'H _ hN
    let u := 1 - μ ^ ringExpChar Ω * (n * s')
    have huH : u ∈ centerRingClosure C' := sub_mem (one_mem _) (mul_mem (pow_mem μH _) (mul_mem hn hs'))
    have hu1 : normValuation Ω u = 1 := Valuation.map_one_sub_of_lt _ (normValuation_lt_one_iff.2 (small _ (mul_mem hn hs')))
    have u0 : u ≠ 0 := ne_zero_of_valuation_eq_one hu1
    have eb' : b₀ = ϑ b * u := by
      rw [eq_sub_of_add_eq eb.symm]; simp only [u, n]; field_simp; ring
    obtain ⟨g, hg, h, hh, h1, rfl⟩ : a₀ ∈ centerLocalizationSet (normValuation Ω) (Algebra.adjoin κ (T₂ : Set Ω) : Set Ω) := hcen ▸ ha₀
    obtain ⟨g', hg', h', hh', h1', e'⟩ : b₀ ∈ centerLocalizationSet (normValuation Ω) (Algebra.adjoin κ (T₂ : Set Ω) : Set Ω) := hcen ▸ hb₀
    have h0 := ne_zero_of_valuation_eq_one h1
    have h0' := ne_zero_of_valuation_eq_one h1'
    have eg : g' = ϑ b * u * h' := by rw [← eb', e']; field_simp
    refine ⟨g / h / (ϑ b * u), ⟨(n * s - f * (n * s')) * u⁻¹, mul_mem (sub_mem (mul_mem hn hs) (mul_mem (hC'H f hf)
      (mul_mem hn hs'))) (hd'.loc.inv u huH (normValuation_eq_one_iff.1 hu1)), ?_⟩, g' * h, mul_mem hg' hh, ?_, ?_⟩
    · have e1 : g / h = f * ϑ b - μ ^ (N + ringExpChar Ω) * s := by rw [← hab', ea]; ring
      rw [e1]; simp only [n]
      have : u = 1 - μ ^ ringExpChar Ω * (μ ^ N / ϑ b * s') := rfl
      field_simp
      rw [this]; field_simp; ring
    · rw [eg]
      have X := C'.monomialCoords_ne_zero
      exact isUnitTimesMonomial_mul X (isUnitTimesMonomial_mul X (isUnitTimesMonomial_mul X (monoS _ mb) (isUnitTimesMonomial_of_valuation_eq_one huH hu1)) (isUnitTimesMonomial_of_valuation_eq_one (h2H _ (h2R _ hh')) h1'))
        (isUnitTimesMonomial_of_valuation_eq_one (h2H _ (h2R _ hh)) h1)
    · rw [eg, show g / h / (ϑ b * u) * (ϑ b * u * h' * h) = g * h' by field_simp]; exact mul_mem hg hh'
  choose! q hq hqd using happ
  obtain ⟨A', hA', hR'⟩ := id hG'
  obtain ⟨S', hS'⟩ := hA'.exists_finset_eq_adjoin_union
  have hR'' : C'.R = centerSubalgebra (normValuation Ω) A' := SetLike.ext' hR'
  let Tg : Finset Ω := S' ∪ Finset.univ.image C'.coords
  have hTg : ∀ f ∈ Tg, f ∈ C'.R := fun f hf => by
    rcases Finset.mem_union.1 hf with hf | hf
    · exact hR'' ▸ le_centerSubalgebra A' (hS' ▸ Algebra.subset_adjoin (Or.inr hf))
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf; exact C'.coords_mem i
  have hqH : ∀ f ∈ C'.R, q f ∈ centerRingClosure C' := fun f hf => by
    obtain ⟨z, hz, e⟩ := hq f hf
    rw [eq_sub_of_add_eq e.symm]; exact sub_mem (hC'H f hf) (mul_mem (pow_mem μH _) hz)
  obtain ⟨e⟩ : Nonempty (C'.CoordinateIndex ≃ C₂.CoordinateIndex) := Fintype.card_eq.1 (by
    rw [← Fintype.card_congr (finIdxEquiv C'), ← Fintype.card_congr (finIdxEquiv C₂), Fintype.card_fin, Fintype.card_fin]
    exact (eq_of_hasPDegree_fieldRange _ ϑ (chartCoordsSpanPBasis_of_charP _ hk K C₂).2 (chartCoordsSpanPBasis_of_charP _ hk _ C').2).symm)
  obtain ⟨T', R, t, hRc, hGeneratorsMem, hRS, hT'K, htR, htt, hun, hsp, hpb, hmax, hmono, hden⟩ :=
    exists_finiteType_center_with_pBasis (ringExpChar Ω) κ ϑ.fieldRange.toSubfield.topologicalClosure K.toSubfield H₂.ff C'.coords (C₂.coords ∘ e) C'.r Sum.inl
      (regularParamIndices _ _ _) S T₂ (T₂ ∪ Tg.image q) hr (fun x hx => closure_mono (fun y hy => C'.mem_of_mem_centerRing hy) hx) (fun c hc => hκ ⟨c, hc⟩)
      (fun f hf => normValuation_le_one_iff.2 (hd'.loc.le f hf)) (fun f hf h => hd'.loc.inv f hf (normValuation_eq_one_iff.1 h))
      (eq_zero_of_sum_pMonomial_eq_zero_of_mem_closure hk _ C' hT') (fun i => hC'H _ (C'.coords_mem i))
      (fun f hf => by
        obtain ⟨a, ha⟩ := (hd'.pb ⟨f, hf⟩).exists
        exact ⟨fun I => a I, fun I => (a I).2, by
          have := congrArg Subtype.val ha
          simp only [pMonomial] at this ⊢
          push_cast at this
          exact this⟩)
      (fun i => by simp [regularParamIndices]) (by
        rintro (i | j | l) h
        exacts [(C'.x_mem i).2, (C'.y_mem j).2, absurd rfl ((Finset.mem_filter.1 h).2 l)])
      (fun a ha h I hI => by
        rw [sum_pMonomial_filter_eq_sum_extendByZero] at h
        have := normValuation_lt_one_of_sum_residueCoords_lt_one C' hd' C'.W (fun l => hC'H _ (C'.W_mem l)) (by simp) _ (fun J => ha _) h fun l => I (.inr (.inr l))
        convert this using 3
        funext i
        rcases i with i | j | l
        exacts [Fin.ext (hI _ (by simp [regularParamIndices])), Fin.ext (hI _ (by simp [regularParamIndices])), rfl])
      (monomialCoords_dvd_or_dvd_of_dvd_mul _ C' hd') Finset.subset_union_left
      (Algebra.adjoin_le fun x hx => (Finset.mem_union.1 hx).elim (fun h => h2H _ (h2R _ (Algebra.subset_adjoin h))) fun h => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h; exact hqH f (hTg f hf))
      (fun f => ⟨fun hf => by
        obtain ⟨g, hg, h, hh, e⟩ := (hA₂.2.2 f).1 hf; exact ⟨g, h22 g hg, h, h22 h hh, e⟩,
        fun ⟨g, hg, h, hh, e⟩ => e ▸ K.div_mem (C₂.mem_of_mem_centerRing (h2R g hg)) (C₂.mem_of_mem_centerRing (h2R h hh))⟩)
      (fun i => Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      (by
        rw [hcen]; intro f hf
        obtain ⟨a, ha⟩ := (isPBasis_comp_equiv e (isPBasis_coordInRing C₂ hk) ⟨f, hf⟩).exists
        exact ⟨fun I => a I, fun I => (a I).2, by have := congrArg Subtype.val ha; rw [Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coe_sum_pMonomial_mul_pow] at this; exact this⟩)
      (fun f hf => (Finset.mem_union.1 hf).elim
        (fun h => ⟨1, one_mem _, isUnitTimesMonomial_one, by rw [mul_one]; exact Algebra.subset_adjoin h⟩) fun h => by
          obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 h; exact hqd f' (hTg f' hf'))
      (fun i => ⟨q (C'.coords i), Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))), hq _ (C'.coords_mem i)⟩)
  have hAR : ∀ f ∈ Algebra.adjoin κ (T' : Set Ω), f ∈ R := fun f hf => by
    have : f ∈ (R : Set Ω) := hRc ▸ le_centerLocalization (v := normValuation Ω) _ hf
    exact this
  have h2T : Algebra.adjoin κ (T₂ : Set Ω) ≤ Algebra.adjoin κ (T' : Set Ω) :=
    Algebra.adjoin_le fun x hx => hGeneratorsMem x (Finset.mem_union_left _ hx)
  let A₀ := Algebra.adjoin k ((κ : Set Ω) ∪ T')
  have m0 : ∀ f, f ∈ A₀ ↔ f ∈ Algebra.adjoin κ (T' : Set Ω) := fun f => mem_adjoin_union_iff_mem_adjoin hk κ _
  have hA₀K : A₀ ≤ K.toSubalgebra := Algebra.adjoin_le (by rintro x (hx | hx); exacts [hκ ⟨x, hx⟩, hT'K x hx])
  have hA₀ : IsAffineModel κ (normValuation Ω) K A₀ := ⟨⟨fun c hc => Algebra.subset_adjoin (Or.inl hc), hA₂.1.2.1, T', rfl⟩,
    fun f hf => normValuation_le_one_iff.2 (hd'.loc.le f (hRS (hAR f ((m0 f).1 hf)))), fun f => ⟨fun hf => by
      obtain ⟨g, hg, h, hh, e⟩ := (hA₂.2.2 f).1 hf
      exact ⟨g, (m0 g).2 (h2T (h22 g hg)), h, (m0 h).2 (h2T (h22 h hh)), e⟩,
      fun ⟨g, hg, h, hh, e⟩ => e ▸ K.div_mem (hA₀K hg) (hA₀K hh)⟩⟩
  have mR : ∀ f, f ∈ centerSubalgebra (normValuation Ω) A₀ ↔ f ∈ R := fun f => by
    change _ ↔ f ∈ (R : Set Ω)
    rw [hRc]
    exact ⟨fun ⟨g, hg, h, hh, e⟩ => ⟨g, (m0 g).1 hg, h, (m0 h).1 hh, e⟩, fun ⟨g, hg, h, hh, e⟩ => ⟨g, (m0 g).2 hg, h, (m0 h).2 hh, e⟩⟩
  have h2R₀ : C₂.R ≤ centerSubalgebra (normValuation Ω) A₀ := fun f hf => by
    obtain ⟨g, hg, h, hh, e⟩ : f ∈ centerLocalizationSet (normValuation Ω) (Algebra.adjoin κ (T₂ : Set Ω) : Set Ω) := hcen ▸ hf
    exact ⟨g, (m0 g).2 (h2T hg), h, (m0 h).2 (h2T hh), e⟩
  have tt : ∀ i, ‖t i - C'.coords i‖ < 1 := fun i => by
    obtain ⟨z, hz, e⟩ := htt i; rw [e, add_sub_cancel_left]; exact small z hz
  have tlt : ∀ i ∈ regularParamIndices C'.r C'.c C'.s, normValuation Ω (t i) < 1 := fun i hi => by
    rw [show t i = (t i - C'.coords i) + C'.coords i by ring]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (normValuation_lt_one_iff.2 (tt i)) ?_)
    rcases i with i | j | l
    exacts [(C'.x_mem i).2, (C'.y_mem j).2, absurd rfl ((Finset.mem_filter.1 hi).2 l)]
  have wx : ∀ i, normValuation Ω (t (.inl i)) = normValuation Ω (C'.x i) := fun i => by
    obtain ⟨e, -, h1, h⟩ := hun i; rw [h, map_mul, h1, mul_one]; rfl
  have hvi : Desingularization.MultiplicativelyIndependentValues (normValuation Ω) fun i => t (.inl i) := ⟨fun i h => C'.monomialCoords_ne_zero i (by
    have := wx i; rw [show t (.inl i) = 0 from h, map_zero] at this; exact (Valuation.zero_iff _).1 this.symm), fun a h => C'.valIndep.2 a (by simpa only [wx] using h)⟩
  let C₀ : ValuationChart (normValuation Ω) K :=
    { r := C'.r, c := C'.c, s := C'.s, x := fun i => t (.inl i), y := fun j => t (.inr (.inl j)), W := fun l => t (.inr (.inr l))
      R := centerSubalgebra (normValuation Ω) A₀, aff := ⟨κ, A₀, hA₀, rfl⟩
      x_mem := fun i => ⟨(mR _).2 (htR _), tlt _ (by simp [regularParamIndices])⟩
      y_mem := fun i => ⟨(mR _).2 (htR _), tlt _ (by simp [regularParamIndices])⟩
      W_mem := fun i => (mR _).2 (htR _)
      max_eq := fun f hf h1 => by
        obtain ⟨a, ha, e⟩ := hmax f ((mR f).1 hf) h1
        exact ⟨fun i => a (.inl i), fun j => a (.inr (.inl j)), fun _ => (mR _).2 (ha _), fun _ => (mR _).2 (ha _), by rw [e, sum_regularParamIndices]⟩
      valIndep := hvi
      r_eq := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.eq_rationalRank_restrict (fun i => centerSubalgebra_le_toSubalgebra hA₀K ((mR _).2 (htR _))) hvi fun f hf f0 => by
        have hcl : f ∈ closure (ϑ.fieldRange : Set Ω) := by
          obtain ⟨g, hg, h, hh, -, rfl⟩ := C₂.exists_eq_div hf
          exact ϑ.fieldRange.toSubfield.topologicalClosure.div_mem (closure_mono (fun y hy => C'.mem_of_mem_centerRing hy) (h2H g hg))
            (closure_mono (fun y hy => C'.mem_of_mem_centerRing hy) (h2H h hh))
        obtain ⟨f', hf', hd⟩ := Metric.mem_closure_iff.1 hcl _ (norm_pos_iff.2 f0)
        have e : normValuation Ω f' = normValuation Ω f := Valuation.map_eq_of_sub_lt _ (by
          rw [dist_comm, dist_eq_norm] at hd; exact_mod_cast hd)
        obtain ⟨n, hn, α, h⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C' f' hf' (by rintro rfl; rw [map_zero] at e; exact f0 ((Valuation.zero_iff _).1 e.symm))
        exact ⟨n, hn, α, by rw [← e, h]; simp only [laurentMonomial, map_prod, map_zpow₀, wx]⟩
      res_pb := fun f hf => by
        obtain ⟨a, ha, e⟩ := hsp f ((mR f).1 hf)
        refine ⟨fun J => a (extendByZero J), fun J => (mR _).2 (ha _), ?_⟩
        rw [← sum_pMonomial_filter_eq_sum_extendByZero, e, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun I : C'.CoordinateIndex → Fin (ringExpChar Ω) => ∀ i ∈ regularParamIndices C'.r C'.c C'.s, (I i : ℕ) = 0), add_sub_cancel_left]
        refine Valuation.map_sum_lt _ one_ne_zero fun I hI => ?_
        have := (Finset.mem_filter.1 hI).2
        simp only [not_forall] at this
        obtain ⟨i, hi, h0⟩ := this
        rw [pMonomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc, map_mul, map_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (normValuation_le_one_iff.2 (hd'.loc.le _ (hRS (mul_mem
          (prod_mem fun _ _ => pow_mem (htR _) _) (pow_mem (ha I) _)))))) (pow_lt_one₀ zero_le (tlt i hi) h0)
      res_pind := fun g hg h => normValuation_lt_one_of_sum_residueCoords_lt_one C' hd' _ (fun l => hRS (htR _)) (fun l => tt (.inr (.inr l))) g
        (fun J => hRS ((mR _).1 (hg J))) h
      res_int := fun f hf h1 => (C₂.res_int f hf h1).imp fun G hG => ⟨hG.1, fun i => h2R₀ (hG.2.1 i), hG.2.2⟩
      pb := fun f hf => by
        have e : Sum.elim (fun i => t (.inl i)) (Sum.elim (fun j => t (.inr (.inl j))) fun l => t (.inr (.inr l))) = t := by
          funext i; rcases i with i | j | l <;> rfl
        rw [e]; exact hpb f hf }
  exact exists_valuationChart_localHenselization_eq hk hκ' hlk hT hT' hr hA₂ hR₂' hG' (C₀ := C₀) ⟨A₀, hA₀, rfl⟩ h2R₀ rfl hϑ h2l hDen hS' hR''
    (fun f hf => hRS ((mR f).1 hf))
    (fun b hb hm => by obtain ⟨e, he, h⟩ := hmono b ((mR b).1 hb) hm; exact ⟨e, (mR e).2 he, h⟩)
    (fun f hf => by obtain ⟨b, hb, h1, h2⟩ := hden f ((mR f).1 hf); exact ⟨b, h2R b hb, h1, h2R _ h2⟩)
    (fun i => by obtain ⟨a, h1, h2⟩ := hx₂ i; exact ⟨_, lh' h1, normValuation_eq_one_iff.2 h2, a, (div_mul_cancel₀ _
      (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (C'.monomialCoords_ne_zero l))).symm⟩)
    (fun f hf => by
      obtain ⟨z, hz, e⟩ := hq f (hTg f (Finset.mem_union_left _ hf))
      exact ⟨q f, (mR _).2 (hAR _ (hGeneratorsMem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hf))))),
        by rw [sub_eq_of_eq_add' e]; exact small z hz⟩)
    (fun c => hϑ _ (hA₁.ground_subset _ c.2))
    (fun i => by obtain ⟨z, hz, e⟩ := htt i; exact ⟨t i, (mR _).2 (htR i), z, hz, e⟩) hun

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
