import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.HorizontalEtaleLevelChartDefs
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleChartOverPolynomial
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LogChartNearGoodPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AwaySubalgebra
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace GenericFiberEtaleChart

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable abbrev evalCoordinates {c d : ℕ} (y : Fin c → K) (W : Fin d → K) : MvPolynomial (Fin c ⊕ Fin d) g.Eb →ₐ[g.Eb] K :=
  MvPolynomial.aeval (Sum.elim y W)

theorem evalCoordinates_mem_adjoinBaseField {c d : ℕ} (y : Fin c → K) (W : Fin d → K) (p : MvPolynomial (Fin c ⊕ Fin d) g.Eb) :
    evalCoordinates (g := g) y W p ∈ adjoinBaseField g y W := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, rfl⟩))
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine mul_mem hp (Algebra.subset_adjoin ?_)
    cases i with
    | inl i => exact Or.inl (Or.inr ⟨i, rfl⟩)
    | inr i => exact Or.inr ⟨i, rfl⟩

theorem exists_evalCoordinates_eq {c d : ℕ} (y : Fin c → K) (W : Fin d → K) {x : K} (hx : x ∈ adjoinBaseField g y W) :
    ∃ p, evalCoordinates (g := g) y W p = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨a, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C a, MvPolynomial.aeval_C _ _⟩
    · exact ⟨MvPolynomial.X (Sum.inl i), by simp [evalCoordinates]⟩
    · exact ⟨MvPolynomial.X (Sum.inr i), by simp [evalCoordinates]⟩
  | algebraMap r => exact ⟨MvPolynomial.C (r : g.Eb), by rw [MvPolynomial.aeval_C]; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p + q, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p * q, map_mul _ _ _⟩

theorem evalCoordinates_injective {c d : ℕ} {y : Fin c → K} {W : Fin d → K}
    (ind : LinearIndependent g.Eb (fun μ : (Fin c ⊕ Fin d) →₀ ℕ => μ.prod fun i n => Sum.elim y W i ^ n)) :
    Function.Injective (evalCoordinates (g := g) y W) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hsum : ∑ μ ∈ p.support, MvPolynomial.coeff μ p • (μ.prod fun i n => Sum.elim y W i ^ n) = 0 := by
    rw [← hp]
    conv_rhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
  ext μ
  rw [MvPolynomial.coeff_zero_apply]
  by_cases hμ : μ ∈ p.support
  · exact linearIndependent_iff'.1 ind p.support (fun μ => MvPolynomial.coeff μ p) hsum μ hμ
  · simpa [MvPolynomial.mem_support_iff] using hμ

noncomputable def structureMapToSubalgebra (C : Subalgebra g.vE.integer K) (h : ∀ x : g.Eb, algebraMap g.Eb K x ∈ C) : g.Eb →+* C :=
  (algebraMap g.Eb K).codRestrict C h

theorem smooth_of_genericFiberEtaleChart {C : Subalgebra g.vE.integer K} {c d : ℕ} {y : Fin c → K} {W : Fin d → K}
    (hC : IsEtaleChartOverPolynomial C c d y W) (h : ∀ x : g.Eb, algebraMap g.Eb K x ∈ C) : (structureMapToSubalgebra C h).Smooth := by
  let ψ : MvPolynomial (Fin c ⊕ Fin d) g.Eb →+* adjoinBaseField g y W :=
    (evalCoordinates (g := g) y W).toRingHom.codRestrict _ (evalCoordinates_mem_adjoinBaseField y W)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun p q e => evalCoordinates_injective hC.ind (congrArg Subtype.val e), fun x => ?_⟩
    obtain ⟨p, hp⟩ := exists_evalCoordinates_eq y W x.2
    exact ⟨p, Subtype.ext hp⟩
  have h0 : (algebraMap g.Eb (MvPolynomial (Fin c ⊕ Fin d) g.Eb)).Smooth := RingHom.smooth_algebraMap.2 {}
  have h1 : (ψ.comp (algebraMap g.Eb (MvPolynomial (Fin c ⊕ Fin d) g.Eb))).Smooth :=
    h0.comp (RingHom.Smooth.of_bijective hψ)
  have h2 : (Subalgebra.inclusion hC.le).toRingHom.Smooth :=
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hC.et).2
  have h3 := h1.comp h2
  convert h3 using 1
  refine RingHom.ext fun x => Subtype.ext ?_
  show algebraMap g.Eb K x = evalCoordinates (g := g) y W (MvPolynomial.C x)
  rw [MvPolynomial.aeval_C]

end
end GenericFiberEtaleChart

open Desingularization.SemistableReduction.LevelIdeals.GenericFiberEtaleChart in
theorem smoothGenericFiberOfGoodHorizontal : SmoothGenericFiberOfGoodHorizontal.{u} := by
  classical
  intro kk _ g K _ _ A _ hA hG
  set Bs := Algebra.adjoin g.Eb (A : Set K) with hBs
  have hAB : ∀ x ∈ A, x ∈ Bs := fun x hx => Algebra.subset_adjoin hx
  let S : Set Bs := {b | (b : K) ∈ A ∧ (b : K) ≠ 0 ∧
    ∃ (c d : ℕ) (y : Fin c → K) (W : Fin d → K), IsEtaleChartOverPolynomial (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (b : K)) c d y W}
  have hspan : Ideal.span S = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let ι : A →+* Bs :=
      { toFun := fun a => ⟨a, hAB _ a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl }
    let P : Ideal A := M.comap ι
    have hP : P.IsPrime := by have := hM.isPrime; exact Ideal.IsPrime.comap ι
    have hπ0 : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
    let πA : A := ⟨algebraMap g.Eb K g.π, algebraMap_valuedField_mem_subalgebra_of_valuation_le_one A g.π_lt.le⟩
    have hπP : πA ∉ P := by
      intro h
      apply hM.ne_top
      refine (Ideal.eq_top_iff_one _).2 ?_
      have hinv : algebraMap g.Eb K g.π⁻¹ ∈ Bs := Bs.algebraMap_mem _
      have e1 : (1 : Bs) = ⟨_, hinv⟩ * ι πA := Subtype.ext (by
        show (1 : K) = algebraMap g.Eb K g.π⁻¹ * algebraMap g.Eb K g.π
        rw [map_inv₀, inv_mul_cancel₀ hπ0])
      rw [e1]
      exact M.mul_mem_left _ h
    have hR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := ⟨P, hP, rfl⟩
    have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) (algebraMap g.Eb K g.π) :=
      ⟨mem_localizationAt_of_mem_rankOneBase P πA.2, hπ0, inv_mem_localizationAt_rankOneBase hπP⟩
    obtain ⟨s, hs, hUs, c, d, y, W, hch⟩ :=
      exists_away_isEtaleChartOverPolynomial (logChartNearGoodPoint_of_rankOneBase g) hA hR (fun _ _ => rfl) (hG _ hR (fun hV => hV.2 hU)) hU
    have hsS : ι ⟨s, hs⟩ ∈ S := ⟨hs, hUs.2.1, c, d, y, W, hch⟩
    have hsP : (⟨s, hs⟩ : A) ∈ P := hle (Ideal.subset_span hsS)
    exact (mem_nonunitsIn_localizationAt_of_mul_mem_rankOneBase hP hUs.1 (a := ⟨s, hs⟩) (b := 1) (fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)) hsP
      (by simp)).2 hUs
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.OfLocalizationSpanTarget.ofIsLocalization RingHom.Smooth.ofLocalizationSpanTarget
    RingHom.Smooth.respectsIso _ S hspan ?_
  rintro ⟨b, hbA, hb0, c, d, y, W, hch⟩
  have hEC : ∀ x : g.Eb, algebraMap g.Eb K x ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (b : K) :=
    fun x => hch.le (Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, rfl⟩)))
  have hBC : ∀ x ∈ Bs, x ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (b : K) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.le_away A _ hx
    | algebraMap r => exact hEC r
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  let j : Bs →+* Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (b : K) := (Bs.val : Bs →+* K).codRestrict _ (fun x => hBC x x.2)
  let _ : Algebra Bs (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (b : K)) := j.toAlgebra
  have hloc : IsLocalization.Away b (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (b : K)) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨z, n, rfl⟩
      refine IsUnit.of_mul_eq_one ⟨(b : K)⁻¹ ^ n, pow_mem (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.inv_mem_away A _) n⟩ (Subtype.ext ?_)
      show (b : K) ^ n * (b : K)⁻¹ ^ n = 1
      rw [← mul_pow, mul_inv_cancel₀ hb0, one_pow]
    · intro z
      obtain ⟨n, hn⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.mem_away hbA hb0).1 z.2
      refine ⟨⟨⟨_, hAB _ hn⟩, ⟨b ^ n, n, rfl⟩⟩, Subtype.ext ?_⟩
      show (z : K) * (b : K) ^ n = (b : K) ^ n * z
      ring
    · intro x z e
      refine ⟨1, ?_⟩
      have e' := congrArg Subtype.val e
      have e'' : x = z := Subtype.ext e'
      rw [e'']
  refine ⟨_, inferInstance, j.toAlgebra, hloc, ?_⟩
  have e : (algebraMap Bs (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (b : K))).comp (algebraMap g.Eb Bs) = GenericFiberEtaleChart.structureMapToSubalgebra _ hEC :=
    RingHom.ext fun x => Subtype.ext rfl
  rw [e]
  exact GenericFiberEtaleChart.smooth_of_genericFiberEtaleChart hch hEC

end Desingularization.SemistableReduction.LevelIdeals
