import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitFaceRankOne
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialContraction
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace EtaleInclusionFlatness
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r s : ℕ}
variable {Q : Set (k × (Fin r → ℤ))} {e : Fin r → Kˣ} {z : Fin s → K}

theorem chartHypotheses_of_isEtaleInclusion (hD : IsDiscreteBase vk) (hQ : IsValuedMonoid vk Q) {A' S : Subalgebra vk.integer K} (hch : IsAffineChart A')
    (hle : monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) ≤ A') (hEt : IsEtaleInclusion _ A' hle) (hli : LinearIndependent k (basisElem e z))
    (hS : S ∈ spec A') : ChartHypotheses vk Q e z S := by
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk := DiscreteBaseLocalization.specLocalization_of_isDiscreteBase hD
  have hAS : A' ≤ S := (hB.spec_iff.1 hS).2.1
  exact ⟨hQ, hli, hle.trans hAS, flatEquational_of_isEtaleInclusion hle hEt hS (hle.trans hAS), hB.nonU_add (hB.spec_iff.1 hS).1,
    hD.isNoetherianRing_of_isPoint S ⟨A', hch, hS⟩⟩

theorem isMonoidIdeal_setOf_exists_pairMul_mem (hQ : IsValuedMonoid vk Q) {𝔞 F : Set (k × (Fin r → ℤ))} (h𝔞 : IsMonoidIdeal Q 𝔞) :
    IsMonoidIdeal Q {q | q ∈ nonzeroPairs Q ∧ ∃ u ∈ F, pairMul q u ∈ 𝔞} := by
  refine ⟨fun _ h => h.1, fun q hq p hp => ⟨pairMul_mem_nonzeroPairs hQ hq.1 hp, ?_⟩⟩
  obtain ⟨u, hu, h⟩ := hq.2
  refine ⟨u, hu, ?_⟩
  rw [pairMul_assoc, pairMul_comm p, ← pairMul_assoc]
  exact h𝔞.2 _ h _ hp

theorem exists_isUnitIn_div_monomialTerm_of_pow_mem_span (hD : IsDiscreteBase vk) (hQ : IsValuedMonoid vk Q) {A' S : Subalgebra vk.integer K} (hch : IsAffineChart A')
    (hle : monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) ≤ A') (hEt : IsEtaleInclusion _ A' hle) (hli : LinearIndependent k (basisElem e z))
    (hPr : ∀ ξ ∈ spec A', FacePrimesArePrime Q e ξ) (hS : S ∈ spec A') {w : k × (Fin r → ℤ)} (hw : w ∈ nonzeroPairs Q) {x : K} (hx : x ∈ S) (hx0 : x ≠ 0)
    {n : ℕ} (hxn : monomialTerm e w ^ n ∈ span S {x}) : ∃ q ∈ nonzeroPairs Q, IsUnitIn S (x / monomialTerm e q) := by
  classical
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk := DiscreteBaseLocalization.specLocalization_of_isDiscreteBase hD
  have C := chartHypotheses_of_isEtaleInclusion hD hQ hch hle hEt hli hS
  have hPt : IsPoint S := ⟨A', hch, hS⟩
  have hN : IsNoetherianRing S := C.noeth
  have hwS : monomialTerm e w ∈ S := C.le (monomialTerm_mem_monoidTermAlgebra hw.1)
  let ϖ : S := ⟨monomialTerm e w, hwS⟩
  have hϖ0 : ϖ ≠ 0 := fun h => monomialTerm_ne_zero e hw.2 (congrArg Subtype.val h)
  have hstep : ∀ P ∈ (Ideal.span {ϖ}).minimalPrimes, ∃ 𝔞, IsMonoidIdeal Q 𝔞 ∧ x ∈ termIdealSpan e 𝔞 S ∧
      ∀ v ∈ termIdealSpan e 𝔞 S, v / x ∈ localizationAt S P := by
    intro P hP
    have hPp : P.IsPrime := hP.1.1
    have hϖP : ϖ ∈ P := hP.1.2 (Ideal.mem_span_singleton_self ϖ)
    have hξS : localizationAt S P ∈ spec S := ⟨P, hPp, rfl⟩
    have hξ : localizationAt S P ∈ spec A' := hB.trans hS hξS
    obtain ⟨hlocξ, hLocOf⟩ := hB.spec_iff.1 hξS
    have hSξ : S ≤ localizationAt S P := hLocOf.1
    have Cξ := chartHypotheses_of_isEtaleInclusion hD hQ hch hle hEt hli hξ
    have hP0 : P ≠ ⊥ := fun h => hϖ0 (by rw [h] at hϖP; exact hϖP)
    have hR : IsRankOneValuation (localizationAt S P) := DiscreteBaseLocalization.localizationHeightLeOneIsRankOne_of_isDiscreteBase hD hPt P (DiscreteBaseLocalization.principalIdealTheoremAtPoint_of_isDiscreteBase hD hPt ϖ hϖ0 P hP) hP0
    have hnu : ¬ IsUnitIn (localizationAt S P) (monomialTerm e w) := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hPp ϖ).1 hϖP
    obtain ⟨q, hq, hqU⟩ := exists_isUnitIn_div_monomialTerm_of_isRankOne hB Cξ (hPr _ hξ) hR hw hnu (hSξ hx) hx0
    have h𝔞 : IsMonoidIdeal Q {p | p ∈ nonzeroPairs Q ∧ ∃ p' ∈ nonzeroPairs Q, p = pairMul q p'} := by
      refine ⟨fun _ h => h.1, fun p hp p' hp' => ⟨pairMul_mem_nonzeroPairs hQ hp.1 hp', ?_⟩⟩
      obtain ⟨p'', hp'', he⟩ := hp.2
      exact ⟨pairMul p'' p', pairMul_mem_nonzeroPairs hQ hp'' hp', by rw [he, pairMul_assoc]⟩
    have hcon := inter_termIdealSpan_eq C (hPr S hS) hSξ (hB.nonU_add hlocξ) (fun hx => (hB.span_loc hLocOf).1 hx) h𝔞
    have hqx : (monomialTerm e q) / x ∈ localizationAt S P := by
      have := hqU.2.2
      rwa [inv_div] at this
    have hsub : ∀ v ∈ termIdealSpan e {p | p ∈ nonzeroPairs Q ∧ ∃ p' ∈ nonzeroPairs Q, p = pairMul q p'} (localizationAt S P), v / x ∈ localizationAt S P := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v h =>
        obtain ⟨p, ⟨-, p', hp', rfl⟩, rfl⟩ := h
        rw [monomialTerm_pairMul, mul_div_right_comm]
        exact (localizationAt S P).mul_mem hqx (Cξ.le (monomialTerm_mem_monoidTermAlgebra hp'.1))
      | zero => rw [zero_div]; exact (localizationAt S P).zero_mem
      | add a b _ _ ha hb => rw [add_div]; exact (localizationAt S P).add_mem ha hb
      | smul c a _ ha =>
        rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
        exact (localizationAt S P).mul_mem c.2 ha
    refine ⟨_, isMonoidIdeal_setOf_exists_pairMul_mem (F := unitFace Q e (localizationAt S P)) hQ h𝔞, ?_, fun v hv => ?_⟩
    · rw [← hcon]
      refine ⟨hx, ?_⟩
      have : x = (x / monomialTerm e q) * monomialTerm e q := by rw [div_mul_cancel₀ _ (monomialTerm_ne_zero e hq.2)]
      rw [this]
      exact mul_mem_termIdealSpan hqU.1 (monomialTerm_mem_termIdealSpan ⟨hq, (1, 0), one_mem_nonzeroPairs hQ, (pairMul_one q).symm⟩)
    · rw [← hcon] at hv
      exact hsub v hv.2
  have hall : ∀ T' : Finset (Ideal S), (∀ P ∈ T', P ∈ (Ideal.span {ϖ}).minimalPrimes) →
      ∃ 𝔠, IsMonoidIdeal Q 𝔠 ∧ x ∈ termIdealSpan e 𝔠 S ∧ ∀ v ∈ termIdealSpan e 𝔠 S, ∀ P ∈ T', v / x ∈ localizationAt S P := by
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨nonzeroPairs Q, isMonoidIdeal_nonzeroPairs hQ, ?_, fun _ _ P hP => absurd hP (Finset.notMem_empty P)⟩
      have : x = x * monomialTerm e ((1 : k), (0 : Fin r → ℤ)) := by rw [monomialTerm_one, mul_one]
      rw [this]
      exact mul_mem_termIdealSpan hx (monomialTerm_mem_termIdealSpan (one_mem_nonzeroPairs hQ))
    | insert P T' _ ih =>
      intro hT
      obtain ⟨𝔠, h𝔠, hx𝔠, hv𝔠⟩ := ih fun P' hP' => hT P' (Finset.mem_insert_of_mem hP')
      obtain ⟨𝔞, h𝔞, hx𝔞, hv𝔞⟩ := hstep P (hT P (Finset.mem_insert_self P T'))
      refine ⟨𝔠 ∩ 𝔞, isMonoidIdeal_inter h𝔠 h𝔞, mem_termIdealSpan_inter hQ C.ind h𝔠 h𝔞 C.le C.flat hx𝔠 hx𝔞, fun v hv P' hP' => ?_⟩
      rcases Finset.mem_insert.1 hP' with rfl | hP'
      · exact hv𝔞 v (termIdealSpan_mono Set.inter_subset_right hv)
      · exact hv𝔠 v (termIdealSpan_mono Set.inter_subset_left hv) P' hP'
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing S (Ideal.span {ϖ})
  obtain ⟨𝔠, h𝔠, hx𝔠, hv𝔠⟩ := hall hfin.toFinset fun P hP => hfin.mem_toFinset.1 hP
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxn
  have hax : (a : K) * x = monomialTerm e w ^ n := ha
  have hmul : ∀ q ∈ 𝔠, monomialTerm e q / x ∈ S := by
    intro q hq
    refine DiscreteBaseLocalization.pointEqInterHeightOneLocalizations_of_isDiscreteBase hD hPt fun P hPp hh => ?_
    by_cases hϖP : ϖ ∈ P
    · have hfh : P.FiniteHeight := ⟨Or.inr (by rw [hh]; exact ENat.one_ne_top)⟩
      have hmin : P ∈ (Ideal.span {ϖ}).minimalPrimes :=
        Ideal.mem_minimalPrimes_of_height_le (Ideal.span_le.2 (Set.singleton_subset_iff.2 hϖP))
          (by
            rw [hh]
            exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
              (mem_nonZeroDivisors_of_ne_zero hϖ0))
      exact hv𝔠 _ (monomialTerm_mem_termIdealSpan hq) P (hfin.mem_toFinset.2 hmin)
    · have hU : IsUnitIn (localizationAt S P) (monomialTerm e w) := by
        by_contra hc
        exact hϖP ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hPp ϖ).2 hc)
      have hle' : S ≤ localizationAt S P := fun _ hy => Algebra.subset_adjoin (Or.inl hy)
      have : monomialTerm e q / x = monomialTerm e q * (a : K) * ((monomialTerm e w)⁻¹) ^ n := by
        have hw0 : monomialTerm e w ^ n ≠ 0 := pow_ne_zero _ (monomialTerm_ne_zero e hw.2)
        have ha0 : (a : K) ≠ 0 := left_ne_zero_of_mul (hax ▸ hw0)
        rw [inv_pow, ← hax]
        field_simp
      rw [this]
      exact (localizationAt S P).mul_mem ((localizationAt S P).mul_mem (hle' (C.le (monomialTerm_mem_monoidTermAlgebra (h𝔠.1 hq).1))) (hle' a.2))
        ((localizationAt S P).pow_mem hU.2.2 n)
  have hspan : span S {v | ∃ q ∈ 𝔠, v = monomialTerm e q} = span S {x} := by
    have e1 : Submodule.span S {v | ∃ q ∈ 𝔠, v = monomialTerm e q} = Submodule.span S {x} := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨q, hq, rfl⟩
        exact Submodule.mem_span_singleton.2 ⟨⟨_, hmul q hq⟩, by
          show monomialTerm e q / x * x = monomialTerm e q
          rw [div_mul_cancel₀ _ hx0]⟩
      · rintro _ rfl
        exact hx𝔠
    unfold span
    rw [e1]
  obtain ⟨g, ⟨q₀, hq₀, rfl⟩, -, hg⟩ := hB.gen_of_princ (hB.spec_iff.1 hS).1 hx0 hspan
  have hxg : x ∈ span S {monomialTerm e q₀} := by rw [← hg]; exact hx𝔠
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hxg
  have hbx : (b : K) * monomialTerm e q₀ = x := hb
  refine ⟨q₀, h𝔠.1 hq₀, ?_, div_ne_zero hx0 (monomialTerm_ne_zero e (h𝔠.1 hq₀).2), ?_⟩
  · rw [← hbx, mul_div_cancel_right₀ _ (monomialTerm_ne_zero e (h𝔠.1 hq₀).2)]
    exact b.2
  · rw [inv_div]
    exact hmul q₀ hq₀

end EtaleInclusionFlatness

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness

theorem logChartMonomialsUnitTimesTerm_of_logChartFaceIdealPrime (hP : LogChartFaceIdealPrime.{u}) : LogChartMonomialsUnitTimesTerm.{u} := by
  intro kk _ g B K _ _ L A' r s m t e z h S hS x hx
  have h' := h
  obtain ⟨hch, -, ⟨hle, hEt⟩, hli⟩ := h
  obtain ⟨hxS, hx0, hrad⟩ := hx
  obtain ⟨-, n, hn⟩ := hrad (Submodule.subset_span (Set.mem_singleton L.uniformizerForm))
  have hterm : monomialTerm e ((L.subfieldUniformizer : L.E), (0 : Fin r → ℤ)) = L.uniformizerForm := by simp [monomialTerm, FunctionFieldFormOver.uniformizerForm]
  have hw : ((L.subfieldUniformizer : L.E), (0 : Fin r → ℤ)) ∈ nonzeroPairs (polytopeMonoid L.toDiscreteSubfieldOver t) :=
    ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid (vk := g.vE) L.lt.le, fun h0 => L.ne (congrArg Subtype.val h0)⟩
  obtain ⟨q, hq, hU⟩ := exists_isUnitIn_div_monomialTerm_of_pow_mem_span (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver) (isValuedMonoid_polytopeMonoid L.toDiscreteSubfieldOver t) hch hle hEt hli
    (fun ξ hξ => facePrimesArePrime_of_isLogChartWith hP L h' hξ) hS hw hxS hx0 (n := n) (by rw [hterm]; exact hn)
  exact ⟨q, hq.1, hq.2, hU⟩

end Desingularization.SemistableReduction.LevelIdeals
