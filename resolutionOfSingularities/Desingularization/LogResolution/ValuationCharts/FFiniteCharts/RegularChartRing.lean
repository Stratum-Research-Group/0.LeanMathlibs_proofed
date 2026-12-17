import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

theorem le_height_of_chain {R : Type*} [CommRing R] (N : ℕ) (I : Fin (N + 1) → Ideal R)
    (hp : ∀ j, (I j).IsPrime) (hs : ∀ j : Fin N, I j.castSucc < I j.succ) (Q : Ideal R) [Q.IsPrime]
    (hQ : I (Fin.last N) ≤ Q) : (N : ℕ∞) ≤ Q.height := by
  let l : LTSeries (PrimeSpectrum R) :=
    { length := N, toFun := fun j => ⟨I j, hp j⟩, step := fun j => hs j }
  have := Order.length_le_height (p := l) (x := (⟨Q, inferInstance⟩ : PrimeSpectrum R)) hQ
  rw [show Q.height = _ from PrimeSpectrum.height_eq_orderHeight ⟨Q, inferInstance⟩]
  exact this

theorem coordIdealIsPrime_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : CoordIdealIsPrime k Ω w := by
  classical
  intro K C J
  have := isLocalRing_chartRing C
  have := C.isNoetherianRing_centerRing hk
  let e : Fin (C.r + C.c) → C.CoordinateIndex := paramToIdx C ∘ finSumFinEquiv.symm
  have he : Function.Injective e := (paramToIdx_injective C).comp finSumFinEquiv.symm.injective
  have hu : coordInRing C ∘ e = paramInRing C := by
    funext j; apply Subtype.ext; exact (params_eq_coords_paramToIdx C _).symm
  obtain ⟨hP, hN⟩ := ChartPrimeIdeals.isPrime_span_image_and_not_mem (coordInRing C) (isPBasis_coordInRing (p := p) C hk) e he (by rw [hu]; exact span_paramInRing C)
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
    have : coordInRing C (e (finSumFinEquiv i)) = ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩ := Subtype.ext (by simp [e, coordInRing, params_eq_coords_paramToIdx])
    rw [this]
    exact (hm _).1 h

theorem chartIsRegularLocal_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartIsRegularLocal k Ω w := by
  have hC : CoordIdealIsPrime k Ω w := coordIdealIsPrime_of_charP p hk
  classical
  intro K C
  have h1 : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have h2 : ∀ f ∈ C.R, w f = 1 → f⁻¹ ∈ C.R := fun f hf h => C.inv_mem hf h
  have : IsLocalRing C.R := isLocalRing_of_valuation_le_one C.R h1 h2
  have : IsNoetherianRing C.R := C.isNoetherianRing_centerRing hk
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
        have := MemIdealSpan.valuation_lt_one (z := fun i : J j => C.params i) h1 (fun i => hzw i) ((hIm j 1).1 h1')
        simp at this
      · intro a b hab
        rw [hIm, hIm]
        exact (hC K C (J j)).1 a a.2 b b.2 ((hIm j _).1 hab)
    have hs : ∀ j : Fin n, I j.castSucc < I j.succ := by
      intro j
      rw [SetLike.lt_iff_le_and_exists]
      refine ⟨?_, ⟨C.params (e j), hz _⟩, ?_, ?_⟩
      · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨⟨i, ?_⟩, rfl⟩)
        have := (hJ _ _).1 i.2
        rw [hJ]
        simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢
        omega
      · exact Ideal.subset_span ⟨⟨e j, by rw [hJ]; simp⟩, rfl⟩
      · rw [hIm]
        refine (hC K C (J j.castSucc)).2 (e j) ?_
        rw [hJ]; simp
    have := le_height_of_chain n I hI hs (I (Fin.last n)) le_rfl
    have h3 := Ideal.height_le_ringKrullDim_of_isPrime (I := I (Fin.last n))
    exact (WithBot.coe_le_coe.2 this).trans h3
  have hdim : ringKrullDim C.R = ((C.r + C.c : ℕ) : WithBot ℕ∞) :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal (R := C.R)).trans hle) hge
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hle.trans hge), hdim, hmem⟩

theorem chartIntegrallyClosed_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartIntegrallyClosed k Ω w := by
  intro K C f hf hint
  obtain ⟨hreg, -⟩ := chartIsRegularLocal_of_charP p hk K C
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

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
