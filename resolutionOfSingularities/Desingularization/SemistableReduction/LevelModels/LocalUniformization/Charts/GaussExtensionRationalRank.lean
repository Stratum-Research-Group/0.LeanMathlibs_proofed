import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.AlgebraicClosureAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuesMulIndependent_cons {K : IntermediateField k Ω} {a : Ω} (ha : a ≠ 0) {r : ℕ} {x0 : Fin r → Ω}
    (hx0K : ∀ i, x0 i ∈ K) (hx0 : ValuesMulIndependent k w x0) (h1 : ∀ n : ℕ, 0 < n → ∀ h ∈ K, w a ^ n ≠ w h) :
    ValuesMulIndependent k w (Fin.cons a x0 : Fin (r + 1) → Ω) := by
  obtain ⟨hx00, hx02⟩ := hx0
  refine ⟨fun i => Fin.cases ha (fun j => hx00 j) i, fun c γ hγ hc => ?_⟩
  rw [Fin.prod_univ_succ, Valuation.comap_apply] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  set h : Ω := ∏ i, x0 i ^ c i.succ with hh
  have hhK : h ∈ K := prod_mem fun i _ => zpow_mem (hx0K i) _
  have hh0 : h ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx00 i)
  have hwh : ∏ i, w (x0 i) ^ c i.succ = w h := by simp [hh, map_prod, map_zpow₀]
  rw [hwh] at hc
  have hγ' : algebraMap k Ω γ ≠ 0 := (_root_.map_ne_zero _).2 hγ
  have hwγ : w (algebraMap k Ω γ) ≠ 0 := (Valuation.ne_zero_iff w).2 hγ'
  set h2 : Ω := h / algebraMap k Ω γ with hh2
  have hh2K : h2 ∈ K := div_mem hhK (K.algebraMap_mem γ)
  have hh20 : h2 ≠ 0 := div_ne_zero hh0 hγ'
  have hc2 : w a ^ c 0 * w h2 = 1 := by
    rw [hh2, map_div₀, ← mul_div_assoc, hc, div_self hwγ]
  have hc0 : c 0 = 0 := by
    rcases lt_trichotomy (c 0) 0 with hn | hn | hn
    · exfalso
      refine h1 (-c 0).toNat (by omega) h2 hh2K ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
      have hwh0 : w h2 ≠ 0 := (Valuation.ne_zero_iff w).2 hh20
      rw [(mul_eq_one_iff_eq_inv₀ hwh0).1 hc2, inv_inv]
    · exact hn
    · exfalso
      refine h1 (c 0).toNat (by omega) h2⁻¹ (inv_mem hh2K) ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg hn.le, map_inv₀]
      have hwh0 : w h2 ≠ 0 := (Valuation.ne_zero_iff w).2 hh20
      exact (mul_eq_one_iff_eq_inv₀ hwh0).1 hc2
  rw [hc0, zpow_zero, one_mul, ← hwh] at hc
  have := hx02 (fun i => c i.succ) γ hγ (by rw [Valuation.comap_apply]; exact hc)
  funext i
  refine Fin.cases hc0 (fun j => ?_) i
  exact congrFun this j

section
variable {κ : Type u} [Field κ] [Algebra (groundValuationRing k w) κ]
  {ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ} {K : IntermediateField k Ω}

theorem exists_residue_eq_of_mem_adjoin_baseResidueField (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1) {s : ℕ}
    (W0v : Fin s → (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) (hW0K : ∀ i, (W0v i : Ω) ∈ K) {c : κ}
    (hc : c ∈ Algebra.adjoin (baseResidueField ρ hρ) (Set.range fun i => ρ (W0v i))) :
    ∃ x : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), (x : Ω) ∈ K ∧ ρ x = c := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨W0v i, hW0K i, rfl⟩
  | algebraMap r =>
    obtain ⟨c0, hc0⟩ := r.2
    refine ⟨algebraMap (groundValuationRing k w) _ c0, ?_, ?_⟩
    · show algebraMap k Ω (c0 : k) ∈ K
      exact K.algebraMap_mem _
    · rw [ρ.commutes]; exact hc0
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, mul_mem ha hb, map_mul _ _ _⟩
end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues

theorem ratRankResTrdegOfGaussExtension_of_abhyankarInequality {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) : RatRankResTrdegOfGaussExtension k Ω w := by
  intro K a hK hG
  have hL := essFiniteType_sup hK a
  have ha : a ≠ 0 := hG.1
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hKL : K ≤ K ⊔ k⟮a⟯ := le_sup_left
  have haL : a ∈ K ⊔ k⟮a⟯ := (le_sup_right : k⟮a⟯ ≤ _) (mem_adjoin_simple_self k a)
  have hmono := rationalRank_le_and_residueTrdeg_le_of_le hw hA hL hKL
  obtain ⟨x0, hx0, hx0i⟩ := exists_valuesMulIndependent hw hA hK
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_residue_algHom (k := k) (w := w)
  obtain ⟨W0, hW0K, hW0⟩ := exists_residuesAlgebraicIndependent hw hA hK
  set W0v : Fin _ → (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := fun i => ⟨W0 i, (ResidueIndependence.valuation_eq_one hW0 i).le⟩ with hW0v
  have hW0a : AlgebraicIndependent (baseResidueField ρ hρ) (fun i => ρ (W0v i)) := (residuesAlgebraicIndependent_iff ρ hρ W0v).1 hW0
  have hW0vK : ∀ i, (W0v i : Ω) ∈ K := hW0K
  have hunit : ∀ u ∈ K, ∀ h1 : w u ≤ 1, w u = 1 →
      IsAlgebraic (Algebra.adjoin (baseResidueField ρ hρ) (Set.range fun i => ρ (W0v i))) (ρ ⟨u, h1⟩) :=
    fun u hu h1 _ => isAlgebraic_residue_of_mem_of_valuation_le_one hρ hw hA hK W0v hW0vK hW0a hu h1
  refine ⟨transcendental_of_isGaussVariable hG, fun h1 => ⟨le_antisymm ?_ ?_, le_antisymm ?_ hmono.2⟩,
    fun h2 => ?_⟩
  · obtain ⟨y, hyL, hy⟩ := exists_valuesMulIndependent hw hA hL
    refine le_of_valuesMulIndependent_of_logValue_mem_span (Fin.cons a x0) hy fun j => ?_
    obtain ⟨h, hK', h0, n, hv⟩ := exists_valuation_eq_mul_zpow_of_mem_sup hG (hyL j).1 (hy.1 j)
    rw [logValue_eq_add_mul_of_valuation_eq h0 ha hv]
    refine add_mem ((sup_le_sup_right (Submodule.span_mono ?_) (logValueSpan k w)) (logValue_mem_span_sup_logValueSpan hw hA hK (fun i => (hx0 i).1) hx0i hK' h0)) ?_
    · rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp⟩
    · have hmem : logValue w a ∈ Submodule.span ℚ
          (Set.range fun i => logValue w ((Fin.cons a x0 : Fin (rationalRank k (restrictValuation w K) + 1) → Ω) i)) :=
        Submodule.subset_span ⟨0, by simp⟩
      rw [← zsmul_eq_mul]; exact Submodule.mem_sup_left (zsmul_mem hmem n)
  · exact le_rationalRank hw hA hL (x := Fin.cons a x0)
      (fun i => Fin.cases (by simpa using haL) (fun j => by simpa using hKL (hx0 j).1) i)
      (valuesMulIndependent_cons ha (fun i => (hx0 i).1) hx0i h1)
  · refine residueTrdeg_le_of_hasResidueIn_algebraicClosureAdjoin hρ hw hA hL (fun i => ρ (W0v i)) fun f hf hf1 => hasResidueIn_of_mem_sup_of_valuation_eq_one hρ hG ?_ hf hf1
    intro n h hK' h0 hv
    have hn : n = 0 := by
      rcases lt_trichotomy n 0 with hn | hn | hn
      · exfalso
        refine h1 (-n).toNat (by omega) h⁻¹ (inv_mem hK') ?_
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, hv, map_inv₀]
      · exact hn
      · exfalso
        refine h1 n.toNat (by omega) h hK' ?_
        rw [← zpow_natCast, Int.toNat_of_nonneg hn.le, hv]
    subst hn
    have hh1 : w h = 1 := by rw [← hv, zpow_zero]
    have hmem : a ^ (0:ℤ) / h ∈ K := by rw [zpow_zero, one_div]; exact inv_mem hK'
    have hv1 : w (a ^ (0:ℤ) / h) = 1 := by rw [zpow_zero, one_div, map_inv₀, hh1, inv_one]
    exact ⟨hv1.le, (mem_algebraicClosureAdjoin_iff hρ _).2 (hunit _ hmem hv1.le hv1)⟩
  · classical
    obtain ⟨he, h0, h0K, hwe⟩ := Nat.find_spec h2
    set e := Nat.find h2 with he_def
    have hmin : ∀ m, 0 < m → m < e → ∀ h ∈ K, w a ^ m ≠ w h :=
      fun m hm hme h hK' heq => Nat.find_min h2 hme ⟨hm, h, hK', heq⟩
    have hh0 : h0 ≠ 0 := by
      intro h; rw [h, map_zero] at hwe; exact pow_ne_zero _ hwa hwe
    have hla : logValue w a ∈ Submodule.span ℚ (Set.range fun i => logValue w (x0 i)) ⊔ logValueSpan k w := by
      have e1 : logValue w (a ^ (e : ℤ)) = logValue w h0 := by unfold logValue; rw [zpow_natCast, map_pow, hwe]
      rw [logValue_zpow] at e1
      have hne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
      have e2 : logValue w a = ((e : ℚ)⁻¹) • logValue w h0 := by
        rw [← e1, Rat.smul_def]; push_cast; field_simp
      rw [e2]; exact Submodule.smul_mem _ _ (logValue_mem_span_sup_logValueSpan hw hA hK (fun i => (hx0 i).1) hx0i h0K hh0)
    have hz1 : w (a ^ e / h0) = 1 := by
      rw [map_div₀, map_pow, hwe, div_self ((Valuation.ne_zero_iff w).2 hh0)]
    have hζL : a ^ e / h0 ∈ K ⊔ k⟮a⟯ := div_mem (pow_mem haL e) (hKL h0K)
    set z : Fin (residueTrdeg k (restrictValuation w K) + 1) → κ := Fin.cons (ρ ⟨a ^ e / h0, hz1.le⟩) (fun i => ρ (W0v i))
      with hz
    refine ⟨le_antisymm ?_ hmono.1, le_antisymm ?_ ?_⟩
    · obtain ⟨y, hyL, hy⟩ := exists_valuesMulIndependent hw hA hL
      refine le_of_valuesMulIndependent_of_logValue_mem_span x0 hy fun j => ?_
      obtain ⟨h, hK', h0', n, hv⟩ := exists_valuation_eq_mul_zpow_of_mem_sup hG (hyL j).1 (hy.1 j)
      rw [logValue_eq_add_mul_of_valuation_eq h0' ha hv]
      refine add_mem (logValue_mem_span_sup_logValueSpan hw hA hK (fun i => (hx0 i).1) hx0i hK' h0') ?_
      rw [← zsmul_eq_mul]; exact zsmul_mem hla n
    · have hsub : Set.range (fun i => ρ (W0v i)) ⊆ Set.range z := by
        rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp [hz]⟩
      have hζg : HasResidueIn ρ (algebraicClosureAdjoin ρ hρ z) (a ^ e / h0) := ⟨hz1.le, (mem_algebraicClosureAdjoin_iff hρ z).2
        (isAlgebraic_algebraMap (⟨ρ ⟨a ^ e / h0, hz1.le⟩, Algebra.subset_adjoin ⟨0, by simp [hz]⟩⟩ :
          Algebra.adjoin (baseResidueField ρ hρ) (Set.range z)))⟩
      refine residueTrdeg_le_of_hasResidueIn_algebraicClosureAdjoin hρ hw hA hL z fun f hf hf1 => hasResidueIn_of_mem_sup_of_valuation_eq_one hρ hG ?_ hf hf1
      intro n h hK' h0' hv
      have hepos : (0:ℤ) < e := by exact_mod_cast he
      have hnr : n = e * (n / e) + n % e := by rw [Int.emod_def]; ring
      have hr0 : 0 ≤ n % e := Int.emod_nonneg n hepos.ne'
      have hre : n % e < e := Int.emod_lt_of_pos n hepos
      have hval : w a ^ (n % e) = w (h / h0 ^ (n / e)) := by
        have : w a ^ n = (w a ^ e) ^ (n / e) * w a ^ (n % e) := by
          conv_lhs => rw [hnr]
          rw [zpow_add₀ hwa, zpow_mul, zpow_natCast]
        rw [map_div₀, map_zpow₀, ← hwe, ← hv, this]
        field_simp
      have hr : n % e = 0 := by
        by_contra hne
        exact hmin (n % e).toNat (by omega) (by omega) (h / h0 ^ (n / e))
          (div_mem hK' (zpow_mem h0K _)) (by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]; exact hval)
      have hq1 : w (h0 ^ (n / e) / h) = 1 := by
        rw [hr, zpow_zero] at hval
        rw [← inv_div, map_inv₀, ← hval, inv_one]
      have hkey : a ^ n / h = (a ^ e / h0) ^ (n / e) * (h0 ^ (n / e) / h) := by
        conv_lhs => rw [hnr, hr, add_zero, zpow_mul, zpow_natCast]
        rw [div_zpow]
        field_simp
      rw [hkey]
      have hmemq : h0 ^ (n / e) / h ∈ K := div_mem (zpow_mem h0K _) hK'
      exact hasResidueIn_mul (hasResidueIn_zpow hζg hz1 _) ⟨hq1.le, (mem_algebraicClosureAdjoin_iff hρ z).2
        (IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono hsub) (hunit _ hmemq hq1.le hq1))⟩
    · have hT := transcendental_residue_pow_div hρ hG he h0K hwe (Algebra.adjoin (baseResidueField ρ hρ) (Set.range fun i => ρ (W0v i)))
        (fun c hc => exists_residue_eq_of_mem_adjoin_baseResidueField hρ W0v hW0vK hc) hz1.le
      have hind := AlgebraicIndependent.option_iff.2 ⟨hW0a, hT⟩
      set V : Fin (residueTrdeg k (restrictValuation w K) + 1) → (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := Fin.cons ⟨a ^ e / h0, hz1.le⟩ W0v with hV
      have hVa : AlgebraicIndependent (baseResidueField ρ hρ) (fun l => ρ (V l)) := by
        have := hind.comp (finSuccEquiv _) (finSuccEquiv _).injective
        convert this using 1
        funext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp [V]
      have hr := (residuesAlgebraicIndependent_iff ρ hρ V).2 hVa
      exact le_residueTrdeg hw hA hL (W := fun l => (V l : Ω))
        (fun l => Fin.cases (by simpa [V] using hζL) (fun i => by simpa [V, hW0v] using hKL (hW0K i)) l) hr

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
