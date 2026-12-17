import Foliation.Curves.GaloisCharts.CoarseModelSeparated
import Foliation.Curves.GlobalStep.KrullAtPoints
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

namespace Foliation.Curves.GaloisCharts

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section Val
variable {K : Type u} [Field K]

theorem nsmul_ne_top_of_ne_top (m : ℕ) {a : WithTop ℤ} (ha : a ≠ ⊤) : m • a ≠ ⊤ := by
  induction m with
  | zero => rw [zero_nsmul]; exact WithTop.zero_ne_top
  | succ n ih => rw [succ_nsmul]; exact WithTop.add_ne_top.2 ⟨ih, ha⟩

theorem orderOfDerivationEq_right_unique {ν : AddValuation K (WithTop ℤ)} {θ : K → K} {m : ℕ} {q₁ q₂ : WithTop ℤ}
    (h₁ : OrderOfDerivationEq ν θ m q₁) (h₂ : OrderOfDerivationEq ν θ m q₂) : q₁ = q₂ := by
  have key : ∀ {a b : WithTop ℤ}, OrderOfDerivationEq ν θ m a → OrderOfDerivationEq ν θ m b → a ≤ b := by
    intro a b ha hb
    obtain ⟨f, hf, hfe⟩ := hb.2
    have h := ha.1 f hf
    rw [hfe] at h
    have hne : m • ν f ≠ ⊤ := nsmul_ne_top_of_ne_top m (mt (AddValuation.top_iff ν).1 hf)
    exact (WithTop.add_le_add_iff_left hne).1 h
  exact le_antisymm (key h₁ h₂) (key h₂ h₁)

theorem addValuation_inv_eq_neg (ν : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, ν x = (n : WithTop ℤ) ∧ ν x⁻¹ = ((-n : ℤ) : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (mt (AddValuation.top_iff ν).1 hx)
  obtain ⟨n', hn'⟩ := WithTop.ne_top_iff_exists.1 (mt (AddValuation.top_iff ν).1 (inv_ne_zero hx))
  have h := ν.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, ν.map_one, ← hn, ← hn', ← WithTop.coe_add] at h
  have h' : n + n' = 0 := by exact_mod_cast h.symm
  refine ⟨n, hn.symm, ?_⟩
  rw [← hn']
  congr 1
  omega

theorem addValuation_div_nonneg_of_eq (ν : AddValuation K (WithTop ℤ)) {a b : K} (hb : b ≠ 0) (h : ν a = ν b) :
    0 ≤ ν (a / b) := by
  obtain ⟨n, hn, hn'⟩ := addValuation_inv_eq_neg ν hb
  rw [div_eq_mul_inv, ν.map_mul, h, hn, hn', ← WithTop.coe_add]
  simp

variable {k : Type u} [Field k] [Algebra k K]

theorem mem_or_inv_mem_of_isNormalizedValuationOf {ν : AddValuation K (WithTop ℤ)} {E : Subalgebra k K} (hν : IsNormalizedValuationOf ν (E : Set K)) :
    ∀ x : K, x ∈ E ∨ x⁻¹ ∈ E := by
  intro x
  have hmem : ∀ y : K, 0 ≤ ν y → y ∈ E := fun y hy => by
    have : y ∈ {f : K | 0 ≤ ν f} := hy
    rw [hν.1] at this; exact this
  by_cases h : 0 ≤ ν x
  · exact Or.inl (hmem x h)
  · right
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [ν.map_zero] at h; exact h le_top
    obtain ⟨n, hn, hn'⟩ := addValuation_inv_eq_neg ν hx0
    apply hmem
    rw [hn] at h
    rw [hn']
    have : ¬ (0 : ℤ) ≤ n := fun h' => h (by exact_mod_cast h')
    exact_mod_cast (by omega : (0 : ℤ) ≤ -n)

theorem valuationDominates_of_isNormalizedValuationOf {ν : AddValuation K (WithTop ℤ)} {E : Subalgebra k K} (hν : IsNormalizedValuationOf ν (E : Set K))
    {OX : Subalgebra k K} (hd : RingDominates (OX : Set K) (E : Set K)) : ValuationDominates ν (OX : Set K) := by
  have hmemiff : ∀ y : K, y ∈ E ↔ 0 ≤ ν y := fun y => by
    have : y ∈ (E : Set K) ↔ y ∈ {f : K | 0 ≤ ν f} := by rw [hν.1]
    exact this
  intro x hx
  have hxE : x ∈ E := hd.1 hx
  refine ⟨(hmemiff x).1 hxE, ?_⟩
  rw [hd.2 x hx]
  unfold IsNonunitIn
  by_cases hx0 : x = 0
  · subst hx0
    simp only [ν.map_zero, true_or, iff_true]
    exact WithTop.coe_lt_top 0
  · obtain ⟨n, hn, hn'⟩ := addValuation_inv_eq_neg ν hx0
    have hinv : x⁻¹ ∈ (E : Set K) ↔ (0 : ℤ) ≤ -n := by
      change x⁻¹ ∈ E ↔ _
      rw [hmemiff, hn']; exact_mod_cast Iff.rfl
    rw [hinv, hn]
    constructor
    · intro hpos
      have : (0 : ℤ) < n := by exact_mod_cast hpos
      exact Or.inr (by omega)
    · rintro (h | h)
      · exact absurd h hx0
      · have : (0 : ℤ) < n := by omega
        exact_mod_cast this

end Val

section Krull
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_of_forall_dimOne_localRing_val_nonneg {A R : Subalgebra k K} (hA : IsAffineChart A) (hRA : R ∈ spec A) (x : K)
    (hx : ∀ E : Subalgebra k K, E ∈ spec A → ringKrullDim E = 1 → R ≤ E →
      ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) → 0 ≤ ν x) : x ∈ R := by
  have hpt : IsPoint R := ⟨A, hA, hRA⟩
  obtain ⟨-, -, hfrac, hN, hFR, hIC, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint hpt
  have : IsNoetherianRing R.toSubring := hN
  have : IsIntegrallyClosed R.toSubring := hIC
  have hxf : x ∈ LocalToGlobal.fractionSet R.toSubring := by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hb0 (congrArg Subtype.val h), ?_⟩
    change a / b * b = a
    rw [div_mul_cancel₀ _ hb0]
  refine GlobalStep.mem_of_mem_localizationSet_height_one R.toSubring x hxf ?_
  intro P hP hht
  let P' : Ideal R := P
  have : P'.IsPrime := hP
  have hht' : P'.height = 1 := hht
  let E := localizationAt R P'
  have hEA : E ∈ spec A := Localizations.mem_spec_trans hRA ⟨P', hP, rfl⟩
  have hEpt : IsPoint E := ValuativeCriterion.isPoint_localization hpt P'
  obtain ⟨-, -, -, -, hEFR, -, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint hEpt
  have hP0 : P' ≠ ⊥ := by
    intro h; rw [← Ideal.height_eq_zero_iff_eq_bot, hht'] at h; simp at h
  have hdvr : IsDiscreteValuationRing E := ValuativeCriterion.isDiscreteValuationRing_localization_of_height_le_one hpt P' (le_of_eq hht') hP0
  have hdim : ringKrullDim E = 1 := by
    let _ : Algebra R E := (Subalgebra.inclusion (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt R P')).toRingHom.toAlgebra
    have : IsLocalization.AtPrime E P' := Localizations.isLocalizationAtPrime_localizationAt hP (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt R P')
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P' E, hht']; rfl
  have hval : ∀ y : K, y ∈ E ∨ y⁻¹ ∈ E := by
    intro y
    rcases ValuationRing.isInteger_or_isInteger E y with ⟨z, hz⟩ | ⟨z, hz⟩
    · left; rw [← hz]; exact z.2
    · right; rw [← hz]; exact z.2
  obtain ⟨ν, hν⟩ := GlobalStep.exists_isNormalizedValuationOf_of_dvr_valuationRing E hval
  have h0 := hx E hEA hdim (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt R P') ν hν
  have hxE : x ∈ E := by
    have : x ∈ {f : K | 0 ≤ ν f} := h0
    rw [hν.1] at this; exact this
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hP).1 hxE
  refine ⟨a, b, hb, ?_⟩
  have hb0 : (b : K) ≠ 0 := by
    intro h
    exact hb ((show b = 0 from Subtype.ext h) ▸ P'.zero_mem)
  change (a : K) / b * b = a
  rw [div_mul_cancel₀ _ hb0]

end Krull

theorem addValuation_eq_of_isLocalEquationOfDelta {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Derivation k K K}
    {sX sW : ℕ} {AX : Fin sX → Subalgebra k K} {AW : Fin sW → Subalgebra k K} {m : ℕ}
    (hW : IsPartialResolutionSetup k D AW AX m) {A₁ : Subalgebra k K} {G₁ l₁ : K} (h₁ : IsDeltaEquationPiece k D AW AX m A₁ G₁ l₁)
    {R₀ : Subalgebra k K} {G₂ : K} (hΔ₁ : IsLocalEquationOfDelta k D AW AX m R₀ G₁)
    (hΔ₂ : IsLocalEquationOfDelta k D AW AX m R₀ G₂)
    {E : Subalgebra k K} (hE : IsLocalRingOfPiece k A₁ E) (hdim : ringKrullDim E = 1) (hRE : R₀ ≤ E)
    {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K)) : ν G₁ = ν G₂ := by
  have hEW : IsLocalRingOfModel k AW E := h₁.2.2.2.1 E hE
  have hPD : IsPrimeDivisorOf k AW E := ⟨hEW, hdim⟩
  let V : ValuationSubring K := { E.toSubring with mem_or_inv_mem' := mem_or_inv_mem_of_isNormalizedValuationOf hν }
  have hV : IsValuationRingOver k V := fun c => E.algebraMap_mem c
  obtain ⟨OX, hOX, hdom⟩ := hW.1.2.2 V hV
  have hdom' : RingDominates (OX : Set K) (E : Set K) := hdom
  have hvd := valuationDominates_of_isNormalizedValuationOf hν hdom'
  have hgen : IsLocalGeneratorAt k D OX l₁ := h₁.2.2.2.2.2.2 E hE OX hOX hdom'
  have hRE' : (R₀ : Set K) ⊆ E := fun x hx => hRE hx
  have e1 := hΔ₁.2 E hPD hRE' ν hν OX hOX hvd
  have e2 := hΔ₂.2 E hPD hRE' ν hν OX hOX hvd
  by_cases hlc : InLogCanonicalLocus k D OX
  · rw [e1.1 hlc, e2.1 hlc]
  · exact orderOfDerivationEq_right_unique (e1.2 hlc l₁ hgen) (e2.2 hlc l₁ hgen)

theorem localEquationRatioIsUnit : LocalEquationRatioIsUnit.{u} := by
  intro k K _ _ _ _ D _ sX AX sW AW m hW A₁ G₁ l₁ h₁ A₂ G₂ l₂ h₂ R₀ hR₁ hR₂
  have hΔ₁ := h₁.2.2.2.2.1 R₀ hR₁
  have hΔ₂ := h₂.2.2.2.2.1 R₀ hR₂
  have hchart : IsAffineChart A₁ := by
    have : IsIntegrallyClosed A₁ := h₁.2.2.1
    have : IsFractionRing A₁ K := Localizations.isFractionRing_of_spansFractionField h₁.2.1
    refine ⟨h₁.1, h₁.2.1, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
    rw [← hy]; exact y.2
  obtain ⟨P, hP, hR⟩ := hR₁
  have hRA : R₀ ∈ spec A₁ := ⟨P, hP, SetLike.coe_injective (hR.trans (GlobalStep.localizationSet_eq_localizationAt hP))⟩
  have key : ∀ E : Subalgebra k K, E ∈ spec A₁ → ringKrullDim E = 1 → R₀ ≤ E →
      ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) → ν G₁ = ν G₂ := by
    rintro E ⟨Q, hQ, rfl⟩ hdim hRE ν hν
    exact addValuation_eq_of_isLocalEquationOfDelta hW h₁ hΔ₁ hΔ₂ ⟨Q, hQ, (GlobalStep.localizationSet_eq_localizationAt hQ).symm⟩ hdim hRE hν
  refine ⟨mem_of_forall_dimOne_localRing_val_nonneg hchart hRA _ fun E hE hd hRE ν hν => ?_,
    mem_of_forall_dimOne_localRing_val_nonneg hchart hRA _ fun E hE hd hRE ν hν => ?_⟩
  · exact addValuation_div_nonneg_of_eq ν hΔ₁.1 (key E hE hd hRE ν hν).symm
  · exact addValuation_div_nonneg_of_eq ν hΔ₂.1 (key E hE hd hRE ν hν)

end Foliation.Curves.GaloisCharts
