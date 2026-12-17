import Mathlib
import Foliation.AllRanks.Global.Stages.ChartIntegralClosureGalois

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem ChartLocalization.basicOpenPiecesCoverIntegralClosure {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : BasicOpenPiecesCoverIntegralClosure Good := by
  intro hk hk0 hE K hKE F X π V Y CS hCP ρ n P hP Yi sys hs hmod v hmax hnf j e hJ hJZ L hL A hA hAY m hm
  classical
  haveI := hk; haveI := hk0; haveI := hE
  haveI : IsFractionRing A K := isFractionRing_of_isChart K A hA
  haveI : IsIntegrallyClosed A := isIntegrallyClosed_of_isChart K A hA
  haveI : FiniteDimensional K L := hL.1
  haveI : IsGalois K L := isGalois_of_autStable K L hL.2.1
  haveI : IsAlgClosure K E := ⟨hE, hKE⟩
  haveI : Normal K E := IsAlgClosure.normal K E
  haveI : m.IsPrime := hm.isPrime
  have hKL : ∀ x : K, (x : E) ∈ L := fun x => L.algebraMap_mem x
  have hAAt : ∀ a : A, ((a : K) : E) ∈ (integralClosureIn K A (L.restrictScalars k)) := fun a =>
    ⟨isIntegral_algebraMap (x := (⟨K.val a, ⟨a, a.2, rfl⟩⟩ : Statement.mapToExtension K A)), hKL (a : K)⟩
  let ιA : A →+* (integralClosureIn K A (L.restrictScalars k)) :=
    { toFun := fun a => ⟨((a : K) : E), hAAt a⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  set p : Ideal A := m.comap ιA with hpdef
  haveI hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hRY : Desingularization.LogRegularModels.localizationAt A p ∈ Yi := hAY ⟨p, hp, rfl⟩
  obtain ⟨a, Q, hQ, hlies⟩ := hs.2.1.2 _ hRY
  obtain ⟨M, hM, hloc⟩ := hs.2.2.2.2.2.1 a Q hQ _ hRY hlies
  have hBet := CoarseIdeal.isEtaleChart_constructedChart K hk hCP hP hs a
  have hBfg : (sys.chart K a).FG := hBet.1.1
  have hKB : ∀ x : K, (x : E) ∈ IntermediateField.adjoin k (sys.chart K a : Set E) := by
    intro x
    obtain ⟨u, hu, w, hw, hw0, hx⟩ := hBet.2.1 x
    rw [hx]
    exact (IntermediateField.adjoin k _).div_mem (IntermediateField.subset_adjoin k _ hu)
      (IntermediateField.subset_adjoin k _ hw)
  obtain ⟨H0, hH0A, hH00, hH0inv, hBle⟩ := chartLeIntegralClosureBasicOpen K A p hp (sys.chart K a) hBfg hKB Q hQ M hM hloc

  let I0 : Ideal (locE ((sys.charts K).chart a) Q).toSubring :=
    Ideal.span (Set.range fun q : Q => (⟨((q : (sys.charts K).chart a) : E), subalgebra_le_locE _ Q (q : (sys.charts K).chart a).2⟩ :
      (locE ((sys.charts K).chart a) Q).toSubring))
  have hI0frac : ∀ z ∈ I0, ∃ b t : (sys.charts K).chart a, b ∈ Q ∧ t ∉ Q ∧ (z : E) = (b : E) / (t : E) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨b, hb⟩, rfl⟩ := hx
      exact ⟨b, 1, hb, fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    | zero => exact ⟨0, 1, Q.zero_mem, fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, t, hb, ht, hx⟩ := hx
      obtain ⟨b', t', hb', ht', hy⟩ := hy
      have ht0 : (t : E) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h]; exact Q.zero_mem)
      have ht0' : (t' : E) ≠ 0 := fun h => ht' (by rw [show t' = 0 from Subtype.ext h]; exact Q.zero_mem)
      refine ⟨b * t' + b' * t, t * t', Q.add_mem (Q.mul_mem_right _ hb) (Q.mul_mem_right _ hb'),
        fun h => (hQ.mem_or_mem h).elim ht ht', ?_⟩
      show (x : E) + (y : E) = _
      rw [hx, hy]; push_cast; field_simp
    | smul r x _ hx =>
      obtain ⟨b, t, hb, ht, hx⟩ := hx
      obtain ⟨c, w, hw, hr⟩ := exists_eq_div_of_mem_locE _ Q hQ (r.2 : (r : E) ∈ locE ((sys.charts K).chart a) Q)
      have ht0 : (t : E) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h]; exact Q.zero_mem)
      have hw0 : (w : E) ≠ 0 := fun h => hw (by rw [show w = 0 from Subtype.ext h]; exact Q.zero_mem)
      refine ⟨c * b, w * t, Q.mul_mem_left _ hb, fun h => (hQ.mem_or_mem h).elim hw ht, ?_⟩
      show (r : E) * (x : E) = _
      rw [hr, hx]; push_cast; field_simp
  have hI0 : I0 ≠ ⊤ := by
    intro h
    obtain ⟨b, t, hb, ht, h1⟩ := hI0frac 1 (h ▸ Submodule.mem_top)
    have ht0 : (t : E) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h]; exact Q.zero_mem)
    apply ht
    have : (t : E) = (b : E) := by field_simp at h1; simpa using h1
    rw [show t = b from Subtype.ext this]; exact hb
  obtain ⟨W0, hLW0, hIW0⟩ := Ideal.image_subset_nonunits_valuationSubring I0 hI0
  have hlocW0 : ∀ x ∈ locE ((sys.charts K).chart a) Q, x ∈ W0 := fun x hx => hLW0 hx
  have hQW0 : ∀ b : (sys.charts K).chart a, b ∈ Q → (b : E) ∈ W0.nonunits := fun b hb =>
    hIW0 ⟨_, Ideal.subset_span ⟨⟨b, hb⟩, rfl⟩, rfl⟩
  have hinvQ : ∀ b : (sys.charts K).chart a, b ∉ Q → (b : E)⁻¹ ∈ locE ((sys.charts K).chart a) Q := fun b hb =>
    Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

  have hRloc : ∀ x ∈ Desingularization.LogRegularModels.localizationAt A p, ((x : K) : E) ∈ locE ((sys.charts K).chart a) Q := fun x hx =>
    hlies.1 ⟨x, hx, rfl⟩
  have hAW0 : ∀ r : A, algebraMap A E r ∈ W0 := fun r =>
    hlocW0 _ (hRloc _ (Algebra.subset_adjoin (Or.inl r.2)))
  have hRE : ∀ r : A, algebraMap A E r = ((r : K) : E) := fun _ => rfl
  have hAtW0 : ∀ x : (integralClosureIn K A (L.restrictScalars k)), (x : E) ∈ W0 := fun x =>
    mem_valuationSubring_of_isIntegral W0 hAW0 (isIntegral_of_isIntegral_toE K A hRE x.2.1)
  let P1 := centre (integralClosureIn K A (L.restrictScalars k)) W0 hAtW0

  have hunder : ∀ a' : A, ιA a' ∈ P1 ↔ ιA a' ∈ m := by
    intro a'
    show ιA a' ∈ P1 ↔ a' ∈ p
    rw [mem_centre_iff_nonunits]
    show ((a' : K) : E) ∈ W0.nonunits ↔ a' ∈ p
    constructor
    · intro h
      by_contra hap
      have hi : (a' : K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A p := Algebra.subset_adjoin (Or.inr ⟨a', hap, rfl⟩)
      have h2 := hlocW0 _ (hRloc _ hi)
      rw [ValuationSubring.mem_nonunits_iff_or] at h
      rcases h with h0 | hinv
      · apply hap; rw [show a' = 0 from Subtype.ext (by simpa using h0)]; exact p.zero_mem
      · exact hinv (by simpa using h2)
    · intro hap
      have hnu : ((a' : K) : E) ∈ nonUnits (locE ((sys.charts K).chart a) Q) := by
        apply hlies.2
        refine ⟨⟨(a' : K), Algebra.subset_adjoin (Or.inl a'.2), rfl⟩, fun hU => ?_⟩
        obtain ⟨y, hy, hye⟩ := hU.2.2
        obtain ⟨c, d, hd, hcd⟩ := exists_eq_div_of_mem_locE A p hp hy
        apply hd
        have hd0 : (d : K) ≠ 0 := fun h0 => hd (by rw [show d = 0 from Subtype.ext h0]; exact p.zero_mem)
        have hye' : ((y : K) : E) = (((a' : K) : E))⁻¹ := hye
        have hyK : y = (a' : K)⁻¹ := by
          apply (algebraMap K E).injective; simpa using hye'
        have ha0 : (a' : K) ≠ 0 := by
          intro h0; apply hU.2.1; simp [h0]
        rw [hyK] at hcd
        have : (d : K) = (a' : K) * (c : K) := by field_simp at hcd; linear_combination hcd
        rw [show d = a' * c from Subtype.ext this]; exact p.mul_mem_right c hap
      obtain ⟨hx, hnU⟩ := hnu
      obtain ⟨b, t, ht, hbt⟩ := exists_eq_div_of_mem_locE _ Q hQ hx
      have hbQ : b ∈ Q := by
        by_contra hb
        apply hnU
        have hb0 : (b : E) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact Q.zero_mem)
        have ht0 : (t : E) ≠ 0 := fun h0 => ht (by rw [show t = 0 from Subtype.ext h0]; exact Q.zero_mem)
        refine ⟨hx, by rw [hbt]; exact div_ne_zero hb0 ht0, ?_⟩
        rw [hbt, inv_div, div_eq_mul_inv]
        exact (locE _ Q).mul_mem (subalgebra_le_locE _ Q t.2) (hinvQ b hb)
      have htW := inv_mem_of_not_mem_nonunits (hlocW0 _ (subalgebra_le_locE _ Q t.2))
        (fun h => ht (by
          by_contra ht'
          have h3 := hlocW0 _ (hinvQ t ht')
          rw [ValuationSubring.mem_nonunits_iff_or] at h
          rcases h with h0 | hinv
          · exact ht' (by rw [show t = 0 from Subtype.ext h0]; exact Q.zero_mem)
          · exact hinv h3))
      obtain ⟨hbW, hbmax⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 (hQW0 b hbQ)
      rw [hbt, ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal, div_eq_mul_inv]
      exact ⟨W0.mul_mem _ _ hbW htW.2, (IsLocalRing.maximalIdeal W0).mul_mem_right (⟨_, htW.2⟩ : W0) hbmax⟩
  obtain ⟨σ, hσ⟩ := exists_aut_map_eq_of_liesOver_integralClosureIn K A L P1 m (fun a' => hunder a')
  have hBL : IntermediateField.adjoin k ((sys.charts K).chart a : Set E) ≤ L.restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 (fun x hx => hL.2.2 a x hx)
  have hAaAt : ∀ x ∈ integralClosureIn K A (IntermediateField.adjoin k ((sys.charts K).chart a : Set E)),
      x ∈ integralClosureIn K A (L.restrictScalars k) := fun x hx => ⟨hx.1, hBL hx.2⟩
  have hH0At := hAaAt H0 hH0A
  have hσAt : ∀ x ∈ integralClosureIn K A (L.restrictScalars k), σ x ∈ integralClosureIn K A (L.restrictScalars k) := by
    intro x hx
    refine ⟨?_, hL.2.1 σ x hx.2⟩
    have h1 : IsIntegral A (σ x) := (isIntegral_of_isIntegral_toE K A hRE hx.1).map (σ.toAlgHom.restrictScalars A)
    letI : Algebra A (Statement.mapToExtension K A) :=
      ({ toFun := fun r => ⟨K.val r, ⟨r, r.2, rfl⟩⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
         map_zero' := rfl, map_add' := fun _ _ => rfl } : A →+* Statement.mapToExtension K A).toAlgebra
    haveI : IsScalarTower A (Statement.mapToExtension K A) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact h1.tower_top
  have hH0P1 : (⟨H0, hH0At⟩ : integralClosureIn K A (L.restrictScalars k)) ∉ P1 := by
    intro h
    have h1 := (mem_centre_iff_nonunits _ W0 hAtW0 _).1 h
    rw [ValuationSubring.mem_nonunits_iff_or] at h1
    rcases h1 with h0 | hinv
    · exact hH00 h0
    · exact hinv (hlocW0 _ hH0inv)
  refine ⟨a, σ, σ H0, hσAt H0 hH0At, fun h => hH0P1 ((hσ ⟨H0, hH0At⟩).2 h),
    (map_ne_zero_iff _ σ.injective).2 hH00, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have hb' := hBle hb
  obtain ⟨a'', ha'', n', hab⟩ := ChartLocalization.exists_eq_div_pow_of_mem_awayE _ hH0A hH00 hb'
  show σ b ∈ awayE _ (σ H0)
  rw [hab, map_div₀, map_pow, div_eq_mul_inv, ← inv_pow]
  exact (awayE _ _).mul_mem (le_awayE _ _ (hσAt _ (hAaAt _ ha''))) ((awayE _ _).pow_mem (inv_mem_awayE _ _) _)

end Foliation.AllRanks.Global.Stages
