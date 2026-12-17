import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentOnGeneratorCharts
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.PointExtension
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.OverlapsOfAttainedBounds
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealOverlaps

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

section

variable {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
  {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
  (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)

lemma mul_mem_boundedValuationSet {R : Subalgebra A K} {r f : K} (hr : r ∈ R) (hf : f ∈ valuationBoundedSet S Ach J d R) :
    r * f ∈ valuationBoundedSet S Ach J d R := by
  obtain ⟨hfR, hb⟩ := hf
  refine ⟨R.mul_mem hr hfR, ?_⟩
  intro κ _ _ hκ P t P₀ hG hO i₀ y hy
  have hsplit : P₀ ⟨r * f, R.mul_mem hr hfR⟩ = P₀ ⟨r, hr⟩ * P₀ ⟨f, hfR⟩ := by
    rw [← map_mul]; rfl
  rw [hsplit, hahnNorm_mul]
  calc hahnNorm (P₀ ⟨r, hr⟩) * hahnNorm (P₀ ⟨f, hfR⟩) ≤ 1 * hahnNorm (P₀ ⟨f, hfR⟩) :=
        mul_le_mul_of_nonneg_right (hahnNorm_le_one _) (hahnNorm_nonneg _)
    _ = hahnNorm (P₀ ⟨f, hfR⟩) := one_mul _
    _ ≤ _ := hb κ hκ P t P₀ hG hO i₀ y hy

lemma mem_boundedValuationSet_of_mem_span {R : Subalgebra A K} {z : K} (hz : z ∈ Submodule.span R (valuationBoundedSet S Ach J d R)) :
    z ∈ valuationBoundedSet S Ach J d R := by
  induction hz using Submodule.span_induction with
  | mem w hw => exact hw
  | zero =>
    refine ⟨R.zero_mem, ?_⟩
    intro κ _ _ hκ P t P₀ hG hO i₀ y hy
    have h0 : P₀ ⟨0, R.zero_mem⟩ = 0 := map_zero P₀
    rw [h0, hahnNorm_zero]
    exact pow_nonneg (normOnSet_nonneg _ _) _
  | add u v _ _ hu hv =>
    obtain ⟨hu1, bu⟩ := hu
    obtain ⟨hv1, bv⟩ := hv
    refine ⟨R.add_mem hu1 hv1, ?_⟩
    intro κ _ _ hκ P t P₀ hG hO i₀ y hy
    have hsplit : P₀ ⟨u + v, R.add_mem hu1 hv1⟩ = P₀ ⟨u, hu1⟩ + P₀ ⟨v, hv1⟩ := by
      rw [← map_add]; rfl
    rw [hsplit]
    exact (hahnNorm_add_le_max _ _).trans
      (max_le (bu κ hκ P t P₀ hG hO i₀ y hy) (bv κ hκ P t P₀ hG hO i₀ y hy))
  | smul a w _ hw =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem_boundedValuationSet S Ach J d a.2 hw

end

theorem point_extends_to_localization : PointExtendsToLocalization.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hFT hRed 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hRees hDim hArcs
    hJet mc cc hspan hnzd mn nnG hSGC hSCL i l κ _ _ hκ P t P₀ hG hO x hx hxK hPx
  obtain ⟨P₁, h1, h2⟩ :=
    exists_point_extension_to_localization P P₀ hO hx (isUnit_of_mem_nonZeroDivisors (A := A) hxK) hPx
  exact ⟨P₁, h1, h2⟩

theorem boundedSetLocalizes_of_regularDescent (hD : RegularityDescends.{u}) : ValuativeIdealBounds.BoundedSetLocalizes.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hFT hRed 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hRees hDim hArcs
    hJet mc cc hspan hnzd mn nnG hSGC hSCL i l x hx hxK f hf
  set Y := secondChart (K := K) cc nnG i l with hYdef
  have hxu : IsUnit x := isUnit_of_mem_nonZeroDivisors (A := A) hxK
  
  let C : Set Y := {w | (w : K) ∈ nonZeroDivisors K ∧
    ∃ n : ℕ, x ^ n * f ∈ valuationBoundedSet S Ach J d (adjoinInverse Y w)}
  
  have hcover : ∀ 𝔓 : Ideal Y, 𝔓.IsPrime → IS.map (algebraMap A Y) ≤ 𝔓 → ∃ w ∈ C, w ∉ 𝔓 := by
    intro 𝔓 h𝔓 hle
    obtain ⟨c, c', hc, hc', hcm, hc'm, hnz, ρ, hρi, g, hg, hgnz, t, ht, t', htP, htK, ht'K, hrest⟩ :=
      hSCL i l 𝔓 h𝔓 hle
    obtain ⟨ht'N, heqN⟩ := hrest
    set N := normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g with hNdef
    have ht'N' : t' ∈ N := ht'N
    have heq : adjoinInverse Y t = adjoinInverse N t' := heqN
    have ht'u : IsUnit t' := isUnit_of_mem_nonZeroDivisors (A := A) ht'K
    have hxN : x ∈ adjoinInverse N t' := heq ▸ mem_localization_of_mem hx
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_localization ht'N' ht'u hxN
    set z := t' ^ (n + 1) * x with hzdef
    have hzN : z ∈ N := by
      have h := N.mul_mem ht'N' hn
      convert h using 1
      rw [hzdef, pow_succ]; ring
    have hzu : IsUnit z := (ht'u.pow _).mul hxu
    have hzK : z ∈ nonZeroDivisors K := hzu.mem_nonZeroDivisors
    have hDz := (hD k p A K hFT hRed 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRees hDim hArcs hJet mc cc
      hspan hnzd c c' hc hc' hcm hc'm hnz ρ hρi g hg hgnz z hzN hzK).1
    have hinvt' : Ring.inverse t' ∈ adjoinInverse N z := by
      have he : Ring.inverse t' = (t' ^ n * x) * Ring.inverse z := by
        calc Ring.inverse t' = Ring.inverse t' * (z * Ring.inverse z) := by
              rw [Ring.mul_inverse_cancel z hzu, mul_one]
          _ = (Ring.inverse t' * t') * (t' ^ n * x) * Ring.inverse z := by rw [hzdef, pow_succ]; ring
          _ = (t' ^ n * x) * Ring.inverse z := by rw [Ring.inverse_mul_cancel t' ht'u, one_mul]
      rw [he]
      exact (adjoinInverse N z).mul_mem (mem_localization_of_mem hn) (inverse_mem_localization N z)
    have hinvx : Ring.inverse x ∈ adjoinInverse N z := by
      have he : Ring.inverse x = t' ^ (n + 1) * Ring.inverse z := by
        calc Ring.inverse x = Ring.inverse x * (z * Ring.inverse z) := by
              rw [Ring.mul_inverse_cancel z hzu, mul_one]
          _ = (Ring.inverse x * x) * t' ^ (n + 1) * Ring.inverse z := by rw [hzdef]; ring
          _ = t' ^ (n + 1) * Ring.inverse z := by rw [Ring.inverse_mul_cancel x hxu, one_mul]
      rw [he]
      exact (adjoinInverse N z).mul_mem (mem_localization_of_mem (N.pow_mem ht'N' _))
        (inverse_mem_localization N z)
    have hYle : Y ≤ adjoinInverse N z := by
      have h1 := le_localization Y t
      rw [heq] at h1
      exact h1.trans (localization_le (le_localization N z) hinvt')
    have hfz : f ∈ valuationBoundedSet S Ach J d (adjoinInverse N z) :=
      boundedValuationSet_mono S Ach J d (localization_le hYle hinvx) hf
    rw [hDz] at hfz
    obtain ⟨p', hp'⟩ := exists_pow_mul_mem_span N hzN hzu (valuationBoundedSet S Ach J d N) hfz
    have hzf : z ^ p' * f ∈ valuationBoundedSet S Ach J d N :=
      mem_boundedValuationSet_of_mem_span S Ach J d hp'
    have hzf' : z ^ p' * f ∈ valuationBoundedSet S Ach J d (adjoinInverse Y t) := by
      rw [heq]; exact boundedValuationSet_mono S Ach J d (le_localization N t') hzf
    have hinv : Ring.inverse t' ∈ adjoinInverse Y t := heq ▸ inverse_mem_localization N t'
    have hmul := mul_mem_boundedValuationSet S Ach J d
      ((adjoinInverse Y t).pow_mem ((adjoinInverse Y t).pow_mem hinv (n + 1)) p') hzf'
    have hid : (Ring.inverse t' ^ (n + 1)) ^ p' * (z ^ p' * f) = x ^ p' * f := by
      calc (Ring.inverse t' ^ (n + 1)) ^ p' * (z ^ p' * f)
            = ((Ring.inverse t' * t') ^ (n + 1)) ^ p' * (x ^ p' * f) := by rw [hzdef]; ring
        _ = x ^ p' * f := by rw [Ring.inverse_mul_cancel t' ht'u, one_pow, one_pow, one_mul]
    rw [hid] at hmul
    exact ⟨⟨t, ht⟩, ⟨htK, p', hmul⟩, htP⟩
  
  have hone : (1 : Y) ∈ Ideal.span C ⊔ IS.map (algebraMap A Y) := by
    by_contra hno
    have hne : Ideal.span C ⊔ IS.map (algebraMap A Y) ≠ ⊤ := fun htop => hno (htop ▸ Submodule.mem_top)
    obtain ⟨M, hM, hleM⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨w, hwC, hwM⟩ := hcover M hM.isPrime (le_sup_right.trans hleM)
    exact hwM (hleM (le_sup_left (a := Ideal.span C) (Ideal.subset_span hwC)))
  obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := Submodule.mem_sup.mp hone
  obtain ⟨T, hTC, hy₁T⟩ := Submodule.mem_span_finite_of_mem_span hy₁
  have hTn : ∀ w ∈ T, ∃ n : ℕ, x ^ n * f ∈ valuationBoundedSet S Ach J d (adjoinInverse Y w) :=
    fun w hw => (hTC hw).2
  choose! mw hmw using hTn
  obtain ⟨hfx, -⟩ := id hf
  obtain ⟨m₀, hm₀⟩ := exists_pow_mul_mem_of_mem_localization hx hxu hfx
  set M := m₀ + ∑ w ∈ T, mw w with hMdef
  have hpow : ∀ a : ℕ, a ≤ M → ∀ R : Subalgebra A K, x ∈ R → x ^ a * f ∈ R → x ^ M * f ∈ R := by
    intro a ha R hxR hR
    have : x ^ M * f = x ^ (M - a) * (x ^ a * f) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
    rw [this]; exact R.mul_mem (R.pow_mem hxR _) hR
  have hMY : x ^ M * f ∈ Y := hpow m₀ (Nat.le_add_right _ _) Y hx hm₀
  have hMw : ∀ w ∈ T, x ^ M * f ∈ valuationBoundedSet S Ach J d (adjoinInverse Y w) := by
    intro w hw
    have ha : mw w ≤ M := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw).trans (Nat.le_add_left _ _)
    have : x ^ M * f = x ^ (M - mw w) * (x ^ mw w * f) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
    rw [this]
    exact mul_mem_boundedValuationSet S Ach J d ((adjoinInverse Y w).pow_mem (mem_localization_of_mem hx) _)
      (hmw w hw)
  
  have hbd : (⟨x ^ M * f, hMY⟩ : Y) ∈ boundedValuationIdeal S Ach J d Y := by
    rw [mem_boundedValuationIdeal]
    intro κ _ _ hκ P t₀ P₀ hG hO i₀ yv hyv
    let 𝔫 : Ideal Y :=
      { carrier := {w | hahnNorm (P₀ w) < 1}
        add_mem' := fun {a b} ha hb => by
          show hahnNorm (P₀ (a + b)) < 1
          rw [map_add]
          exact lt_of_le_of_lt (hahnNorm_add_le_max _ _) (max_lt ha hb)
        zero_mem' := by
          show hahnNorm (P₀ 0) < 1
          rw [map_zero, hahnNorm_zero]; exact zero_lt_one
        smul_mem' := fun c a ha => by
          show hahnNorm (P₀ (c * a)) < 1
          rw [map_mul, hahnNorm_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)) ha }
    have hIS : IS.map (algebraMap A Y) ≤ 𝔫 := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact valuation_lt_one_of_mem_centre hRees hG hO ha
    have hunit : ∃ w ∈ T, IsUnit (P₀ w) := by
      by_contra hall'
      have hall : ∀ w ∈ T, ¬IsUnit (P₀ w) := fun w hw h => hall' ⟨w, hw, h⟩
      have hT : Submodule.span Y (T : Set Y) ≤ 𝔫 := by
        rw [Submodule.span_le]
        intro w hw
        have h1 := hahnNorm_le_one (P₀ w)
        have h2 : hahnNorm (P₀ w) ≠ 1 := fun h => hall w hw (isUnit_iff_hahnNorm_eq_one.mpr h)
        exact lt_of_le_of_ne h1 h2
      have h1 : (1 : Y) ∈ 𝔫 := hy₁₂ ▸ 𝔫.add_mem (hT hy₁T) (hIS hy₂)
      have h2 : hahnNorm (P₀ 1) < 1 := h1
      rw [map_one, hahnNorm_one] at h2
      exact lt_irrefl _ h2
    obtain ⟨w, hwT, hPw⟩ := hunit
    have hwu : IsUnit (w : K) := isUnit_of_mem_nonZeroDivisors (A := A) (hTC hwT).1
    obtain ⟨P₁, hP₁, hO₁⟩ := exists_point_extension_to_localization P P₀ hO w.2 hwu hPw
    obtain ⟨hmem, hb⟩ := hMw w hwT
    have := hb κ hκ P t₀ P₁ hG hO₁ i₀ yv hyv
    rwa [hP₁ ⟨x ^ M * f, hMY⟩] at this
  have hfe : f = Ring.inverse x ^ M * (x ^ M * f) := by
    rw [← mul_assoc, ← mul_pow, Ring.inverse_mul_cancel x hxu, one_pow, one_mul]
  rw [hfe]
  have hsm := Submodule.smul_mem (Submodule.span (adjoinInverse Y x)
      (Subtype.val '' (boundedValuationIdeal S Ach J d Y : Set Y)))
    (⟨Ring.inverse x ^ M, (adjoinInverse Y x).pow_mem (inverse_mem_localization Y x) M⟩ : adjoinInverse Y x)
    (Submodule.subset_span ⟨⟨x ^ M * f, hMY⟩, hbd, rfl⟩)
  exact hsm

theorem spansAgreeOnOverlaps_of_regularDescent (hD : RegularityDescends.{u}) : SpansAgreeOnOverlaps.{u} := by
  exact spansAgreeOnOverlaps_of_localizes (boundedSetLocalizes_of_regularDescent hD)

end

end Desingularization.FunctorialResolution.ValuativeIdealOverlaps
