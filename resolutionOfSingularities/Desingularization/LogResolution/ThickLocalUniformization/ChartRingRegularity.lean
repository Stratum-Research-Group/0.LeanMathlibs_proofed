import Desingularization.LogResolution.ThickLocalUniformization.ChartRingCoordinates
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
open Desingularization.LogResolution.ValuationCenters

section
open IsLocalRing MvPowerSeries Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
namespace ChP

private theorem krull {S : Type u} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (I : Ideal S) (g : S)
    (h : ∀ N, ∃ a ∈ I, g - a ∈ maximalIdeal S ^ N) : g ∈ I := by
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := S ⧸ I) (maximalIdeal S) Ideal.IsPrime.ne_top'
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot S, ← hb, Submodule.mem_iInf]
  intro N
  obtain ⟨a, ha, hg⟩ := h N
  have e : Ideal.Quotient.mk I g = (g - a) • (1 : S ⧸ I) := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 ha, sub_zero]
  rw [e]
  exact Submodule.smul_mem_smul hg Submodule.mem_top

private theorem coeff_mono {κ ι : Type*} [CommRing κ] [DecidableEq ι] (f : MvPowerSeries ι κ) (a b : ι →₀ ℕ)
    (hd : b.degree = a.degree) : coeff a (f * monomial b 1) = if b = a then constantCoeff f else 0 := by
  rw [coeff_mul_monomial]
  by_cases hab : b = a
  · subst hab; simp
  · rw [if_neg hab]
    split_ifs with hle
    · exfalso
      apply hab
      have h1 : a = b + (a - b) := (add_tsub_cancel_of_le hle).symm
      have h2 : (a - b).degree = 0 := by
        have := congrArg Finsupp.degree h1
        rw [map_add] at this; omega
      rw [Finsupp.degree_eq_zero_iff] at h2
      rw [h1, h2, add_zero]
    · rfl

private theorem core {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] [IsNoetherianRing R] [IsLocalRing R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) (ht : IsPBasis p t) {d : ℕ} (e : Fin d → ι)
    (he : Function.Injective e) (hm : Ideal.span (Set.range (t ∘ e)) = maximalIdeal R) (J : Fin d → Prop) :
    (Ideal.span ((t ∘ e) '' {j | J j})).IsPrime ∧ ∀ i, ¬ J i → t (e i) ∉ Ideal.span ((t ∘ e) '' {j | J j}) := by
  classical
  obtain ⟨T, ⟨hT, hT0⟩, -⟩ := PBasisComponents.existsUniqueTaylorMap (p := p) R t ht
  let a : ι → ResidueField R := fun i => if ∃ j, J j ∧ e j = i then 0 else 1
  let φ : R →+* MvPowerSeries ι (ResidueField R) :=
    (rescale a).comp ((MvPowerSeries.map (residue R)).comp T)
  have hφ0 : ∀ g, constantCoeff (φ g) = residue R g := fun g => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff 0 (rescale a (MvPowerSeries.map (residue R) (T g))) = _
    rw [coeff_rescale, coeff_map, coeff_zero_eq_constantCoeff_apply, hT0]; simp
  have hum : ∀ j, t (e j) ∈ maximalIdeal R := fun j => hm ▸ Ideal.subset_span ⟨j, rfl⟩
  have hφu : ∀ j, φ (t (e j)) = if J j then 0 else X (e j) := fun j => by
    have h1 : MvPowerSeries.map (residue R) (T (t (e j))) = X (e j) := by
      rw [hT, map_add, map_X]
      have : MvPowerSeries.map (σ := ι) (residue R) (algebraMap R (MvPowerSeries ι R) (t (e j))) = 0 := by
        show MvPowerSeries.map (residue R) (C (t (e j))) = 0
        rw [map_C, (residue_eq_zero_iff _).2 (hum j), map_zero]
      rw [this, zero_add]
    show rescale a (MvPowerSeries.map (residue R) (T (t (e j)))) = _
    rw [h1]
    ext n
    rw [coeff_rescale, coeff_X]
    by_cases hn : n = Finsupp.single (e j) 1
    · subst hn
      by_cases hj : J j
      · have : a (e j) = 0 := if_pos ⟨j, hj, rfl⟩
        simp [hj, this]
      · have : a (e j) = 1 := if_neg (by rintro ⟨j', hj', h⟩; exact hj (he h ▸ hj'))
        simp [hj, this, coeff_X]
    · by_cases hj : J j <;> simp [hn, hj, coeff_X]
  set I := Ideal.span ((t ∘ e) '' {j | J j}) with hI
  have hIφ : ∀ f ∈ I, φ f = 0 := fun f hf => by
    have : I ≤ RingHom.ker φ := Ideal.span_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      show φ (t (e j)) = 0
      rw [hφu, if_pos (show J j from hj)])
    exact this hf
  have hker : ∀ f, φ f = 0 → f ∈ I := fun f hf => by
    refine krull I f fun N => ?_
    induction N with
    | zero => exact ⟨0, I.zero_mem, by simp⟩
    | succ N ih =>
      obtain ⟨b, hb, hfb⟩ := ih
      rw [← hm] at hfb
      obtain ⟨G, hG, hev⟩ := PBasisComponents.exists_isHomogeneous_eval_eq_of_mem_span_pow (t ∘ e) N _ hfb
      have hdeg : ∀ α ∈ G.support, α.degree = N := fun α hα => by
        have := hG (MvPolynomial.mem_support_iff.1 hα)
        rw [← this, Finsupp.degree_eq_weight_one]; rfl
      let mo : (Fin d →₀ ℕ) → R := fun α => ∏ j, t (e j) ^ α j
      have hsum : f - b = ∑ α ∈ G.support, G.coeff α * mo α := by
        rw [← hev, MvPolynomial.eval_eq']; rfl
      let good : (Fin d →₀ ℕ) → Prop := fun α => ∀ j, J j → α j = 0
      have hmoI : ∀ α, ¬ good α → mo α ∈ I := fun α hα => by
        simp only [good, not_forall] at hα
        obtain ⟨j, hj, h0⟩ := hα
        show ∏ j, t (e j) ^ α j ∈ I
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (show t (e j) ∈ (t ∘ e) '' {j | J j} from ⟨j, hj, rfl⟩)) _ (Nat.pos_of_ne_zero h0))
      have hφmo : ∀ α, good α → φ (mo α) = monomial (α.mapDomain e) 1 := fun α hα => by
        have h1 : φ (mo α) = ∏ j, (monomial (Finsupp.single (e j) (α j)) 1 : MvPowerSeries ι (ResidueField R)) := by
          simp only [mo, map_prod, map_pow, hφu]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : J j
          · simp [hj, hα j hj]
          · rw [if_neg hj, X_pow_eq]
        have h2 : ∀ s : Finset (Fin d), ∏ j ∈ s, (monomial (Finsupp.single (e j) (α j)) 1 : MvPowerSeries ι (ResidueField R)) =
            monomial (∑ j ∈ s, Finsupp.single (e j) (α j)) 1 := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, monomial_mul_monomial, one_mul]
        rw [h1, h2, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp)]
      have hdm : ∀ α : Fin d →₀ ℕ, (α.mapDomain e).degree = α.degree := fun α => by
        rw [Finsupp.mapDomain, Finsupp.sum, map_sum]
        simp only [Finsupp.degree_single]
        rfl
      have hcoef : ∀ α ∈ G.support, good α → G.coeff α ∈ maximalIdeal R := fun α hα hg => by
        have h0 : φ (f - b) = 0 := by rw [map_sub, hf, hIφ b hb, sub_zero]
        have h1 := congrArg (coeff (α.mapDomain e)) h0
        rw [hsum, map_sum, map_sum, map_zero, Finset.sum_eq_single α] at h1
        · rw [map_mul, hφmo α hg, coeff_mono _ _ _ rfl, if_pos rfl, hφ0] at h1
          exact (residue_eq_zero_iff _).1 h1
        · intro β hβ hne
          by_cases hgβ : good β
          · rw [map_mul, hφmo β hgβ, coeff_mono _ _ _ (by rw [hdm, hdm, hdeg β hβ, hdeg α hα]), if_neg]
            exact fun h => hne (Finsupp.mapDomain_injective he h)
          · rw [hIφ _ (I.mul_mem_left _ (hmoI β hgβ)), map_zero]
        · intro h; exact absurd hα h
      refine ⟨b + ∑ α ∈ G.support.filter (fun α => ¬ good α), G.coeff α * mo α,
        I.add_mem hb (I.sum_mem fun α hα => I.mul_mem_left _ (hmoI α (Finset.mem_filter.1 hα).2)), ?_⟩
      have hsplit : f - (b + ∑ α ∈ G.support.filter (fun α => ¬ good α), G.coeff α * mo α) =
          ∑ α ∈ G.support.filter good, G.coeff α * mo α := by
        rw [← sub_sub, hsum, ← Finset.sum_filter_add_sum_filter_not G.support good, add_sub_cancel_right]
      rw [hsplit, pow_succ']
      refine Ideal.sum_mem _ fun α hα => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hα
      refine Ideal.mul_mem_mul (hcoef α h1 h2) ?_
      rw [← hdeg α h1, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (hum j) _
  have : IsDomain (MvPowerSeries ι (ResidueField R)) := NoZeroDivisors.to_isDomain _
  have hIk : I = RingHom.ker φ := le_antisymm hIφ hker
  refine ⟨hIk ▸ RingHom.ker_isPrime φ, fun i hi h => ?_⟩
  have := hIφ _ h
  rw [hφu, if_neg hi] at this
  have h1 := congrArg (coeff (Finsupp.single (e i) 1)) this
  simp [coeff_X] at h1

end ChP
end

theorem le_height_of_strictChain {R : Type*} [CommRing R] (N : ℕ) (I : Fin (N + 1) → Ideal R)
    (hp : ∀ j, (I j).IsPrime) (hs : ∀ j : Fin N, I j.castSucc < I j.succ) (Q : Ideal R) [Q.IsPrime]
    (hQ : I (Fin.last N) ≤ Q) : (N : ℕ∞) ≤ Q.height := by
  let l : LTSeries (PrimeSpectrum R) :=
    { length := N, toFun := fun j => ⟨I j, hp j⟩, step := fun j => hs j }
  have h := Order.length_le_height (p := l) (x := (⟨Q, inferInstance⟩ : PrimeSpectrum R)) hQ
  rw [show Q.height = _ from PrimeSpectrum.height_eq_orderHeight ⟨Q, inferInstance⟩]
  exact h

theorem coordinateIdealsPrime_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : CoordinateIdealsPrime k Ω w := by
  classical
  intro K C J
  have := isLocalRing_chart_ring C
  have := C.isNoetherianRing hk
  let e : Fin (C.r + C.c) → C.CoordinateIndex := paramIndex C ∘ finSumFinEquiv.symm
  have he : Function.Injective e := (paramIndex_injective C).comp finSumFinEquiv.symm.injective
  have hu : coordInRing C ∘ e = paramInRing C := by
    funext j; apply Subtype.ext; exact (params_eq_coordinates_paramIndex C _).symm
  obtain ⟨hP, hN⟩ := ChP.core (coordInRing C) (isPBasis_coordInRing (p := p) C hk) e he (by rw [hu]; exact span_paramInRing C)
    (fun j => finSumFinEquiv.symm j ∈ J)
  have hz : ∀ j : J, C.params j ∈ C.R := fun j => (C.params_mem_and_valuation_lt_one _).1
  have hset : (coordInRing C ∘ e) '' {j | finSumFinEquiv.symm j ∈ J} = Set.range fun j : J => (⟨C.params j, hz j⟩ : C.R) := by
    rw [hu]
    ext z
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨_, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨finSumFinEquiv j.1, by simpa using j.2, Subtype.ext (by simp [paramInRing])⟩
  rw [hset] at hP hN
  have hm : ∀ f : C.R, MemIdealSpan C.R (fun j : J => C.params j) f ↔ f ∈ Ideal.span (Set.range fun j : J => (⟨C.params j, hz j⟩ : C.R)) :=
    fun f => memIdealSpan_iff_mem_span (R := C.R) (z := fun j : J => C.params j) hz f
  refine ⟨fun f hf g hg h => ?_, fun i hi h => ?_⟩
  · exact (hP.mem_or_mem ((hm (⟨f, hf⟩ * ⟨g, hg⟩)).1 h)).imp (hm ⟨f, hf⟩).2 (hm ⟨g, hg⟩).2
  · refine hN (finSumFinEquiv i) (by simpa using hi) ?_
    have h' : coordInRing C (e (finSumFinEquiv i)) = ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩ := Subtype.ext (by simp [e, coordInRing, params_eq_coordinates_paramIndex])
    rw [h']
    exact (hm _).1 h

theorem chartRingIsRegularLocal_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartRingIsRegularLocal k Ω w := by
  have hC : CoordinateIdealsPrime k Ω w := coordinateIdealsPrime_of_charP p hk
  classical
  intro K C
  have h1 : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have h2 : ∀ f ∈ C.R, w f = 1 → f⁻¹ ∈ C.R := fun f hf h => C.inv_mem hf h
  have : IsLocalRing C.R := isLocalRing_of_valuation_le_one C.R h1 h2
  have : IsNoetherianRing C.R := C.isNoetherianRing hk
  have hmem := mem_maximalIdeal_iff_valuation_lt_one C.R h1 h2
  have hz : ∀ i, C.params i ∈ C.R := fun i => (C.params_mem_and_valuation_lt_one i).1
  have hzw : ∀ i, w (C.params i) < 1 := fun i => (C.params_mem_and_valuation_lt_one i).2
  let g : Fin C.r ⊕ Fin C.c → C.R := fun i => ⟨C.params i, hz i⟩
  have hspan : IsLocalRing.maximalIdeal C.R = Ideal.span (Set.range g) := by
    ext f
    rw [hmem]
    constructor
    · intro h
      exact (memIdealSpan_iff_mem_span hz f).1 (C.memIdealSpan_params f.2 h)
    · intro h
      exact ((memIdealSpan_iff_mem_span hz f).2 h).valuation_lt_one h1 hzw
  have hle : ((IsLocalRing.maximalIdeal C.R).spanFinrank : WithBot ℕ∞) ≤ ((C.r + C.c : ℕ) : WithBot ℕ∞) := by
    have a := Submodule.spanFinrank_span_le_ncard_of_finite (R := C.R) (Set.finite_range g)
    have b : (Set.range g).ncard ≤ C.r + C.c := by
      rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
    rw [hspan]
    exact_mod_cast a.trans b
  have hge : ((C.r + C.c : ℕ) : WithBot ℕ∞) ≤ ringKrullDim C.R := by
    set n := C.r + C.c with hn
    let e : Fin n ≃ Fin C.r ⊕ Fin C.c := finSumFinEquiv.symm
    let J : Fin (n + 1) → Finset (Fin C.r ⊕ Fin C.c) := fun j =>
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).map e.toEmbedding
    have hJ : ∀ j a, a ∈ J j ↔ (e.symm a).val < j.val := by
      intro j a
      simp only [J, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    let I : Fin (n + 1) → Ideal C.R := fun j =>
      Ideal.span (Set.range fun i : J j => (⟨C.params i, hz i⟩ : C.R))
    have hIm : ∀ j (f : C.R), f ∈ I j ↔ MemIdealSpan C.R (fun i : J j => C.params i) f := fun j f =>
      (memIdealSpan_iff_mem_span (R := C.R) (z := fun i : J j => C.params i) (fun i => hz i) f).symm
    have hI : ∀ j, (I j).IsPrime := by
      intro j
      refine { ne_top' := ?_, mem_or_mem' := ?_ }
      · intro htop
        have h1' : (1 : C.R) ∈ I j := htop ▸ Submodule.mem_top
        have h3 := MemIdealSpan.valuation_lt_one (z := fun i : J j => C.params i) h1 (fun i => hzw i) ((hIm j 1).1 h1')
        simp at h3
      · intro a b hab
        rw [hIm, hIm]
        exact (hC K C (J j)).1 a a.2 b b.2 ((hIm j _).1 hab)
    have hs : ∀ j : Fin n, I j.castSucc < I j.succ := by
      intro j
      rw [SetLike.lt_iff_le_and_exists]
      refine ⟨?_, ⟨C.params (e j), hz _⟩, ?_, ?_⟩
      · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨⟨i, ?_⟩, rfl⟩)
        have h4 := (hJ _ _).1 i.2
        rw [hJ]
        simp only [Fin.val_castSucc, Fin.val_succ] at h4 ⊢
        omega
      · exact Ideal.subset_span ⟨⟨e j, by rw [hJ]; simp⟩, rfl⟩
      · rw [hIm]
        refine (hC K C (J j.castSucc)).2 (e j) ?_
        rw [hJ]; simp
    have h5 := le_height_of_strictChain n I hI hs (I (Fin.last n)) le_rfl
    have h3 := Ideal.height_le_ringKrullDim_of_isPrime (I := I (Fin.last n))
    exact (WithBot.coe_le_coe.2 h5).trans h3
  have hdim : ringKrullDim C.R = ((C.r + C.c : ℕ) : WithBot ℕ∞) :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal (R := C.R)).trans hle) hge
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hle.trans hge), hdim, hmem⟩

theorem chartRingIsIntegrallyClosed_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartRingIsIntegrallyClosed k Ω w := by
  intro K C f hf hint
  obtain ⟨hreg, -⟩ := chartRingIsRegularLocal_of_charP p hk K C
  have hN : IsIntegrallyClosed C.R := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing C.R
  obtain ⟨g, hg, h, hh, h0, rfl⟩ := C.exists_eq_div hf
  let φ : FractionRing C.R →ₐ[C.R] Ω := IsFractionRing.liftAlgHom (g := Algebra.ofId C.R Ω) Subtype.val_injective
  have hφ : ∀ a : C.R, φ (algebraMap C.R _ a) = a := fun a => φ.commutes a
  let y : FractionRing C.R := algebraMap C.R _ ⟨g, hg⟩ / algebraMap C.R _ ⟨h, hh⟩
  have hy : φ y = g / h := by rw [map_div₀, hφ, hφ]
  have hyi : IsIntegral C.R y := (isIntegral_algHom_iff φ φ.toRingHom.injective).1 (hy ▸ hint)
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (FractionRing C.R)).1 hN hyi
  rw [← hy, ← ha, hφ]
  exact a.2

end Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
