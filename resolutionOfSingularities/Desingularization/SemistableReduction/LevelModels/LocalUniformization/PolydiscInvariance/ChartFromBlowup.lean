import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormalizedBlowupChartExistsPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem chartFromBlowup_of_normalizedBlowupProperties (hB : SpecLocalizationProperties vk) (hPt : ValuationPointProperties vk) (hG : GaussNormProperties vk) (hK : CoeffPreservationProperties vk) (hSA : CoeffSpanProperties vk) (hN : NormalizedBlowupProperties vk)
    (hR : SemistableChartLogCoordinates vk) (hGD : GoodnessDescendsFromGenericTranslate vk) (hCF : ContractionFGOfConstantMem vk) : ChartFromBlowup vk := by
  intro K _ _ η η₁ R₀ P φ C p h1 h2 h3 _h4 h5 h6 h7 h8 h9 h10 h11 h12 hs
  obtain ⟨T, j, z, hTfin, hTR, hjT, hj0, hpT, hkeepT, hzs, hcz, hzpt, hkz, hCz, hgen, hR₀z, hzC, hpj, hden⟩ :=
    exists_point_in_normalizedBlowupChart_of_numFrame_eq_zero hB hPt hG hK hSA hN hR hCF C h1 h2 h3 h5 h6 h7 h8 h9 h10 h12 hs
  have hpz : p ∈ z := hR₀z h10
  have hp0 : p ≠ 0 := ((hR.mon C).2.2.2.1 p p h11 h11).2.2
  have hpC : p ∈ C.R := h9.1 h10
  have hq1 : algebraMap k K C.ϖ * ∏ j, C.x' j = algebraMap k K C.ϖ := by rw [prod_frameCoord_eq_one_of_numFrame_eq_zero C hs, mul_one]
  have hpq : p ∈ radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j} := by rw [hq1]; exact mem_radical_algebraMap_of_mem_span_valuation_lt_one C.ϖne h12
  have hqp : algebraMap k K C.ϖ * ∏ j, C.x' j ∈ radical C.R {p} :=
    (((hR.mon C).2.1 p hpC).1 h11).2.2 (mem_span_singleton_iff.2 ⟨1, C.R.one_mem, (one_mul _).symm⟩)
  have hradC := radical_span_singleton_eq_of_mem_radical hpq hqp
  obtain ⟨L, hr, -, -, hQ, hLe, -, -⟩ := hR.toLog C (principalIdeal p C.R) hs hradC
  have hpiz : principalIdeal p z ⊆ z := span_subset_of_subset (Set.singleton_subset_iff.2 hpz)
  have hne : ∃ f ∈ principalIdeal p z, f ≠ 0 := ⟨p, mem_span_singleton_iff.2 ⟨1, z.one_mem, (one_mul p).symm⟩, hp0⟩
  have hxi : principalIdeal p C.R = span C.R (principalIdeal p z) := by
    show span C.R {p} = span C.R (span z {p})
    apply Set.Subset.antisymm
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 (mem_span_singleton_iff.2 ⟨1, z.one_mem, (one_mul p).symm⟩))
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨r, hr', rfl⟩ := mem_span_singleton_iff.1 hx
      exact mem_span_singleton_iff.2 ⟨r, hzC hr', rfl⟩
  have hcoef : ∀ f ∈ principalIdeal p z, HasCoeffsIn (radical z (principalIdeal p z)) (φ.τ f) :=
    hasCoeffsIn_radical_of_mem_span_singleton hSA φ.τ hR₀z hpz (hkz φ h5) (h6 φ h5).2.1
  have hϖ₀ : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) < 1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt
  have hzv : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ nonunitsIn z :=
    ⟨algebraMap_mem_of_valuation_le_one z hϖ₀.le, fun hu => (algebraMap_mem_nonunitsIn_of_valuation_lt_one C _ hϖ₀).2 ⟨hzC hu.1, hu.2.1, hzC hu.2.2⟩⟩
  have hkπ : MapsCoeffsInto φ.τ (principalIdeal p z) := by
    intro f hf d
    obtain ⟨r, hr', rfl⟩ := mem_span_singleton_iff.1 hf
    obtain ⟨u, hu, -, hτp⟩ := (h6 φ h5).2.1
    have e : φ.τ (r * p) = MvPowerSeries.C p * (u * φ.τ r) := by rw [map_mul, hτp]; ring
    rw [e, MvPowerSeries.coeff_C_mul]
    exact mem_span_singleton_iff.2 ⟨_, hasCoeffsIn_mul (S := z) (fun d => hR₀z (hu d)) (hkz φ h5 r hr') d, mul_comm _ _⟩
  have hϖξ : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ radical C.R (principalIdeal p C.R) := by
    show _ ∈ radical C.R (span C.R {p})
    rw [hradC, hq1]
    exact mem_radical_algebraMap_of_mem_span_valuation_lt_one C.ϖne (subset_span ⟨_, hϖ₀, rfl⟩)
  obtain ⟨-, -, -, hGD4⟩ := hGD φ.τ z C.R (principalIdeal p) φ.id0 φ.lev hzpt (hkz φ h5) hgen hpiz hne hxi hcoef
    hzv ⟨p, rfl⟩ hkπ hϖξ
  obtain ⟨c', hc'r, hc'Q, hc'u⟩ := hGD4 L
  have hvert : ∀ R' : Subalgebra vk.integer K, R' ≤ C.R → ¬ ∀ a : k, algebraMap k K a ∈ R' := fun R' hle h =>
    (algebraMap_mem_nonunitsIn_of_valuation_lt_one C C.ϖ C.ϖlt).2 ⟨hle (h _), (map_ne_zero _).2 C.ϖne, by rw [← map_inv₀]; exact hle (h _)⟩
  have hc'm : c'.m ≠ 0 := fun h0 => hvert z hzC (c'.hor h0).2
  have hc'SS : c'.IsSemistable := by
    refine Or.inr ⟨C.ϖ, C.ϖne, C.ϖlt, fun q => ?_⟩
    refine (hc'Q q).trans ((hQ _).trans ?_)
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨ha, fun i => by have := hb (Fin.cast hc'r i); simpa using this⟩
    · rintro ⟨ha, hb⟩
      exact ⟨ha, fun i => hb _⟩
  obtain ⟨C'', hr'', -, -, hC''R, hrad'', hc'e, -, -, hs''⟩ := hR.ofLog c' hzpt hcz hc'SS hc'm
  have hmonz : ∀ m ∈ z, C''.IsMonomial m ↔ m ∈ monomials (principalIdeal p) z := by
    have := isMonomial_iff_mem_monomials_principalIdeal hR C'' (p := p) (by rw [hC''R]; exact hpz) (by rw [hC''R]; exact hrad'')
    rw [hC''R] at this; exact this
  have hx''z : ∀ l, C''.x l ∈ z := fun l => hC''R ▸ ((hR.mon C'').1 l).1
  have hnm : C''.r = C.r := hr''.symm.trans (hc'r.trans hr)
  have hunit : ∀ i, IsUnitIn C.R (C''.x i / C.x (Fin.cast hnm i)) := by
    intro i
    have h := hc'u (Fin.cast hr''.symm i)
    rw [hc'e, hLe] at h
    exact h
  have hKept : ∀ q ∈ P, C''.PreservesCoordinates q.τ := by
    intro q hq
    refine ⟨by rw [hC''R]; exact hkz q hq, fun i => ?_, fun j => absurd j.2 (by omega)⟩
    rw [hC''R]
    have hxi0 := C''.x_ne i
    have hPe0 : ∏ l ∈ Finset.univ.erase i, C''.x l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => C''.x_ne l
    have hm' : algebraMap k K C''.ϖ / C''.x i ∈ z := by
      have e : algebraMap k K C''.ϖ / C''.x i =
          algebraMap k K C''.ϖ / (∏ l, C''.x l) * ∏ l ∈ Finset.univ.erase i, C''.x l := by
        rw [← Finset.mul_prod_erase Finset.univ C''.x (Finset.mem_univ i), div_mul_eq_div_div, div_mul_cancel₀ _ hPe0]
      rw [e]
      exact z.mul_mem (hC''R ▸ C''.x0) (z.prod_mem fun l _ => hx''z l)
    have hmm : C''.x i * (algebraMap k K C''.ϖ / C''.x i) = algebraMap k K C''.ϖ := by field_simp
    refine hK.kmono q.τ q.id0 q.lev hzpt (hkz q hq) (hx''z i) hm' ?_ ?_
    · rw [hmm]; exact (map_ne_zero _).2 C''.ϖne
    · rw [hmm]
      refine ⟨1, fun d => ?_, by simp, by rw [mul_one, AlgHom.commutes, MvPowerSeries.algebraMap_apply]⟩
      classical
      rw [MvPowerSeries.coeff_one]
      split_ifs
      · exact z.one_mem
      · exact z.zero_mem
  have hDen : C''.HasMonomialDenominators R₀ := by
    refine ⟨by rw [hC''R]; exact hR₀z, fun f hf => ?_⟩
    rw [hC''R] at hf
    obtain ⟨b, hbR, hbm, hfb⟩ := hden f hf
    exact ⟨b, hbR, (hmonz b (hR₀z hbR)).2 hbm, hfb⟩
  have hcap : ∀ f ∈ C.R, ∀ n : ℕ, p ^ n * f ∈ z → f ∈ z := by
    intro f hf n hpf
    have hg0 : p ^ n ≠ 0 := pow_ne_zero n hp0
    have hgM : C.IsMonomial (p ^ n) := by
      simpa using isMonomial_prod hR C (Finset.range n) (fun _ => p) (fun _ _ => h11)
    have hpM'' : C''.IsMonomial p := (hmonz p hpz).2 ((mem_monomials_principalIdeal_iff hpz).2 ⟨hpz, hp0, mem_radical_singleton_self hpz⟩)
    have hgM'' : C''.IsMonomial (p ^ n) := by
      simpa using isMonomial_prod hR C'' (Finset.range n) (fun _ => p) (fun _ _ => hpM'')
    have hkI' : MapsCoeffsInto φ.τ {h | h ∈ z ∧ h / p ^ n ∈ C.R} :=
      mapsCoeffsInto_setOf_div_mem hR C hgM hg0 φ.τ φ.id0 (hkz φ h5) (h6 φ h5).2.2
    have hkI : MapsCoeffsInto φ.τ {h | h ∈ z ∧ h / p ^ n ∈ z} := by
      have := mapsCoeffsInto_setOf_div_mem hR C'' hgM'' hg0 φ.τ φ.id0 (hkz φ h5) (hKept φ h5)
      rw [hC''R] at this; exact this
    obtain ⟨S, hSfin, hS⟩ := exists_finite_span_eq_setOf_div_mem hR hCF C hs hzpt hzC hgM (C.R.pow_mem hpC n)
    have hgI : p ^ n ∈ {h | h ∈ z ∧ h / p ^ n ∈ z} := ⟨z.pow_mem hpz n, by rw [div_self hg0]; exact z.one_mem⟩
    have hsub : {h | h ∈ z ∧ h / p ^ n ∈ C.R} ⊆ {h | h ∈ z ∧ h / p ^ n ∈ z} :=
      hK.ff φ.τ φ.id0 hzpt (hkz φ h5) hgen φ.lev ⟨S, hSfin, hS⟩ (fun h hh => hh.1) (fun h hh => hh.1)
        (span_setOf_div_mem_eq le_rfl (p ^ n)) (span_setOf_div_mem_eq hzC (p ^ n)) hkI hkI' (Submodule.span_le.2 fun h hh => by
          have e : h = (⟨h / p ^ n, hh.2⟩ : C.R) • p ^ n := by
            show h = h / p ^ n * p ^ n
            rw [div_mul_cancel₀ _ hg0]
          rw [e]
          exact Submodule.smul_mem _ _ (Submodule.subset_span hgI))
    have := (hsub ⟨hpf, by rw [mul_div_cancel_left₀ _ hg0]; exact hf⟩).2
    rwa [mul_div_cancel_left₀ _ hg0] at this
  exact ⟨T, normalizedBlowupChart R₀ T j, z, j, C'', hTfin, hTR, hjT, hj0, hpT, hkeepT, rfl, hzs, hC''R, hCz, hgen,
    hKept, hDen, ⟨hnm, hunit⟩, hcap, fun m hm => (hmonz m hm).symm, hs''⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
