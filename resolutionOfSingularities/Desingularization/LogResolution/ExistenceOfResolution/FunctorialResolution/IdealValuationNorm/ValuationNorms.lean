import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.IntegralityOverIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.ChartValuativeCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IntegralEquations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosureSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.ValuationNorms
open NNReal

universe u

section

section
variable {A : Type u} [CommRing A]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm (w : Valuation A ℝ≥0) (I : Ideal A) : ℝ := sSup ((fun a => (w a : ℝ)) '' (I : Set A))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.le_valuationNorm {w : Valuation A ℝ≥0} (hw : ∀ a, w a ≤ 1) {I : Ideal A} {a : A} (ha : a ∈ I) : (w a : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w I :=
  le_csSup ⟨1, by rintro _ ⟨b, -, rfl⟩; exact_mod_cast hw b⟩ ⟨a, ha, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm_le {w : Valuation A ℝ≥0} {I : Ideal A} {c : ℝ≥0} (h : ∀ a ∈ I, w a ≤ c) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w I ≤ c :=
  csSup_le ⟨_, 0, I.zero_mem, rfl⟩ (by rintro _ ⟨b, hb, rfl⟩; exact_mod_cast h b hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuation_eq_one_of_isUnit {S : Type*} [CommRing S] {w : Valuation S ℝ≥0} (hw : ∀ a, w a ≤ 1) {u : S}
    (hu : IsUnit u) : w u = 1 := by
  obtain ⟨v, rfl⟩ := hu
  have h : w (v : S) * w ((v⁻¹ : Sˣ) : S) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  refine le_antisymm (hw _) ?_
  calc (1 : ℝ≥0) = w (v : S) * w ((v⁻¹ : Sˣ) : S) := h.symm
    _ ≤ w (v : S) * 1 := mul_le_mul_of_nonneg_left (hw _) zero_le'
    _ = w (v : S) := mul_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.map_eq_map_of_valuationNorm_eq [IsNoetherianRing A] (𝔭 : Ideal A) [h𝔭 : 𝔭.IsPrime] (π I K : Ideal A) (hπ : π ≤ 𝔭)
    (hK : ∀ P : Ideal A, P.IsPrime → K ≤ P → π ≤ P)
    (hZ : ∀ w : Valuation A ℝ≥0, (∀ a, w a ≤ 1) → w.supp ∈ minimalPrimes A → (∀ a ∈ π, w a < 1) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w I = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w K)
    {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] (ψ : A →+* R) (hψ : ∀ s ∉ 𝔭, IsUnit (ψ s)) :
    I.map ψ = K.map ψ := by
  let B := Localization.AtPrime 𝔭
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing 𝔭.primeCompl B inferInstance
  let f := algebraMap A B
  let ψB : B →+* R := IsLocalization.lift (M := 𝔭.primeCompl) (S := B) (g := ψ) (fun y => hψ y.1 y.2)
  have hψB : ψB.comp f = ψ := IsLocalization.lift_comp _
  have pull : ∀ w : Valuation B ℝ≥0, (∀ b, w b ≤ 1) → w.supp ∈ minimalPrimes B →
      (∀ a, w.comap f a ≤ 1) ∧ (w.comap f).supp ∈ minimalPrimes A ∧ (∀ s ∉ 𝔭, w.comap f s = 1) := by
    intro w hw hs
    refine ⟨fun a => hw _, ?_, fun s hs' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuation_eq_one_of_isUnit hw (IsLocalization.map_units B (⟨s, hs'⟩ : 𝔭.primeCompl))⟩
    rw [Valuation.comap_supp]
    have h := (IsLocalization.minimalPrimes_map 𝔭.primeCompl B (⊥ : Ideal A)).le
    rw [Ideal.map_bot] at h
    exact h hs
  have cen : ∀ w : Valuation A ℝ≥0, (∀ s ∉ 𝔭, w s = 1) → ∀ x, w x < 1 → x ∈ 𝔭 := by
    intro w hw x hx
    by_contra h
    rw [hw x h] at hx
    exact lt_irrefl _ hx
  have dirB : ∀ a ∈ I, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal (K.map f) (f a) := by
    intro a ha
    by_contra h
    obtain ⟨w, hw1, hws, c, hc, hKc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_valuation_of_not_integralOver _ _ h
    obtain ⟨h1, hs, hu⟩ := pull w hw1 hws
    by_cases hZc : ∀ x ∈ π, w.comap f x < 1
    · have e := hZ _ h1 hs hZc
      have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm (w.comap f) K ≤ c := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm_le fun k hk => hKc _ (Ideal.mem_map_of_mem f hk)
      have h3 : ((w.comap f) a : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm (w.comap f) I := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.le_valuationNorm h1 ha
      have : (w (f a) : ℝ) ≤ c := by
        have := h3.trans (e.trans_le h2); simpa using this
      exact absurd hc (not_lt.2 (by exact_mod_cast this))
    · have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal_isPrime _ h1
      have hnot : ¬ π ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal _ h1 := fun hle => hZc fun x hx => hle hx
      have : ¬ K ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal _ h1 := fun hle => hnot (hK _ hP hle)
      obtain ⟨k, hk, hkP⟩ := SetLike.not_le_iff_exists.1 this
      have hk1 : (w.comap f) k = 1 := le_antisymm (h1 k) (not_lt.1 hkP)
      have := hKc _ (Ideal.mem_map_of_mem f hk)
      rw [← Valuation.comap_apply, hk1] at this
      exact absurd (lt_of_lt_of_le hc (hw1 _)) (not_lt.2 this)
  have dirA : ∀ k ∈ K, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal (I.map f) (f k) := by
    intro k hk
    by_contra h
    obtain ⟨w, hw1, hws, c, hc, hIc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_valuation_of_not_integralOver _ _ h
    obtain ⟨h1, hs, hu⟩ := pull w hw1 hws
    by_cases hZc : ∀ x ∈ π, w.comap f x < 1
    · have e := hZ _ h1 hs hZc
      have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm (w.comap f) I ≤ c := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm_le fun a ha => hIc _ (Ideal.mem_map_of_mem f ha)
      have h3 : ((w.comap f) k : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm (w.comap f) K := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.le_valuationNorm h1 hk
      have : (w (f k) : ℝ) ≤ c := by
        have := h3.trans (e.symm.trans_le h2); simpa using this
      exact absurd hc (not_lt.2 (by exact_mod_cast this))
    · have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal_isPrime _ h1
      have hnot : ¬ π ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal _ h1 := fun hle => hZc fun x hx => hle hx
      have : ¬ K ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal _ h1 := fun hle => hnot (hK _ hP hle)
      obtain ⟨k0, hk0, hk0P⟩ := SetLike.not_le_iff_exists.1 this
      by_cases hI : I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal _ h1
      · have hP𝔭 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal _ h1 ≤ 𝔭 := fun x hx => cen _ hu x hx
        have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.not_isIntegralOverIdeal_sup_span_mul (P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal _ h1) h𝔭.ne_top hP𝔭 hI hk0P
        obtain ⟨w2, hw2, hs2, c2, hc2, hI2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_valuation_of_not_integralOver _ _ hb
        have hZ2 : ∀ x ∈ π, w2 x < 1 := by
          intro x hx
          have hm : k0 * x ∈ I ⊔ Ideal.span {k0} * 𝔭 :=
            Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self k0) (hπ hx))
          have h4 := hI2 _ hm
          rw [map_mul] at h4
          by_contra hx1
          have : w2 k0 ≤ w2 k0 * w2 x := by
            calc w2 k0 = w2 k0 * 1 := (mul_one _).symm
              _ ≤ w2 k0 * w2 x := mul_le_mul_of_nonneg_left (not_lt.1 hx1) zero_le'
          exact absurd (lt_of_le_of_lt (this.trans h4) hc2) (lt_irrefl _)
        have e := hZ _ hw2 hs2 hZ2
        have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w2 I ≤ c2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm_le fun a ha => hI2 _ (Ideal.mem_sup_left ha)
        have h3 : (w2 k0 : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w2 K := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.le_valuationNorm hw2 hk0
        have : (w2 k0 : ℝ) ≤ c2 := h3.trans (e.symm.trans_le h2)
        exact absurd hc2 (not_lt.2 (by exact_mod_cast this))
      · obtain ⟨a, ha, haP⟩ := SetLike.not_le_iff_exists.1 hI
        have ha1 : (w.comap f) a = 1 := le_antisymm (h1 a) (not_lt.1 haP)
        have := hIc _ (Ideal.mem_map_of_mem f ha)
        rw [← Valuation.comap_apply, ha1] at this
        exact absurd (lt_of_lt_of_le hc (hw1 _)) (not_lt.2 this)
  have tr : ∀ J : Ideal A, (J.map f).map ψB = J.map ψ := fun J => by rw [Ideal.map_map, hψB]
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha => ?_) (Ideal.map_le_iff_le_comap.2 fun k hk => ?_)
  · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.mem_of_isIntegralOverIdeal_of_valuationRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.isIntegralOverIdeal_map ψB (dirB a ha))
    rw [tr, show ψB (f a) = ψ a by rw [← RingHom.comp_apply, hψB]] at this
    exact this
  · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.mem_of_isIntegralOverIdeal_of_valuationRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.isIntegralOverIdeal_map ψB (dirA k hk))
    rw [tr, show ψB (f k) = ψ k by rw [← RingHom.comp_apply, hψB]] at this
    exact this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.ValuationNorms
