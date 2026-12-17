import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VerticalPointDimensionFormula
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra IsLocalRing
universe u

namespace DimensionAtPoints

theorem exists_ringKrullDim_add_trdeg_residueField_eq (k : Type u) [Field k] (hD : DimensionFormulaFiniteType (k := k)) (B R K : Type u) [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [CommRing R] [IsLocalRing R] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
    [Field K] [Algebra k K] [Algebra B K] [IsScalarTower k B K] [IsFractionRing B K]
    (p : Ideal B) [p.IsPrime] [IsLocalization.AtPrime R p] (n : ℕ) (hn : Algebra.trdeg k K = n) :
    ∃ h d : ℕ, ringKrullDim R = h ∧ Algebra.trdeg k (ResidueField R) = d ∧ h + d = n := by
  have h1 : Algebra.trdeg k (FractionRing B) = n := by
    rw [← hn]; exact ((FractionRing.algEquiv B K).restrictScalars k).trdeg_eq
  obtain ⟨a, b, ha, hb, hs⟩ := hD B n h1 p inferInstance
  refine ⟨a, b, ?_, ?_, hs⟩
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height p R, ha]
    rfl
  · let e1 : R ≃ₐ[k] Localization.AtPrime p :=
      (IsLocalization.algEquiv p.primeCompl R (Localization.AtPrime p)).restrictScalars k
    let e2 := IsLocalRing.ResidueField.mapAlgEquiv e1
    let e3 : FractionRing (B ⧸ p) ≃ₐ[k] p.ResidueField :=
      (FractionRing.algEquiv (B ⧸ p) p.ResidueField).restrictScalars k
    rw [e2.trdeg_eq, ← e3.trdeg_eq, hb]

theorem exists_transcendenceBasis_fin (k κ : Type u) [Field k] [Field κ] [Algebra k κ] (d : ℕ) (h : Algebra.trdeg k κ = d) :
    ∃ w : Fin d → κ, AlgebraicIndependent k w ∧
      ∀ z : κ, ¬ AlgebraicIndependent k (fun o : Option (Fin d) => o.elim z w) := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k κ
  have hc : Cardinal.mk ι = d := by rw [hx.cardinalMk_eq_trdeg, h]
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 hc
  refine ⟨x ∘ e.symm, hx.1.comp _ e.symm.injective, fun z hz => ?_⟩
  have h2 := (AlgebraicIndependent.option_iff.1 hz).2
  have hr : Set.range (x ∘ e.symm) = Set.range x := e.symm.surjective.range_comp x
  have := hx.isAlgebraic
  rw [hr] at h2
  exact h2 (Algebra.IsAlgebraic.isAlgebraic z)

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem ne_zero_of_isPrimitive {σ : Type} {q : MvPolynomial σ k} (h : IsPrimitive vk q) : q ≠ 0 := by
  rintro rfl
  obtain ⟨-, m, hm⟩ := h
  rw [MvPolynomial.coeff_zero_apply, map_zero] at hm
  exact zero_ne_one hm

theorem exists_C_mul_isPrimitive {σ : Type} (q : MvPolynomial σ k) (hq : q ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ IsPrimitive vk (MvPolynomial.C c * q) := by
  classical
  have hne : q.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hq (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image q.support (fun n => vk (q.coeff n)) hne
  have hm0 : q.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  refine ⟨(q.coeff m)⁻¹, inv_ne_zero hm0, fun n => ?_, m, ?_⟩
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hn : n ∈ q.support
    · have h0 : vk (q.coeff m) ≠ 0 := (Valuation.ne_zero_iff _).2 hm0
      rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
      exact hmax n hn
    · rw [MvPolynomial.notMem_support_iff.1 hn]; simp
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hm0, map_one]

theorem exists_residueTranscendenceBasis_of_mem_spec_fg (hB : SpecLocalizationProperties vk) (hD : DimensionFormulaFiniteType (k := k)) (R : Subalgebra vk.integer K) [IsLocalRing R] (n : ℕ)
    (hn : Algebra.trdeg k K = n) (hk : ∀ c : k, algebraMap k K c ∈ R) (B' : Subalgebra k K) (hfg : B'.FG)
    (hfrac : ∀ z : K, ∃ a ∈ B', ∃ b ∈ B', z = a / b) (hBR : B'.restrictScalars vk.integer ≤ R)
    (hRB : R ∈ spec (B'.restrictScalars vk.integer)) :
    ∃ (h d : ℕ) (W : Fin d → K), IsResidueTranscendenceBasis R W ∧ h + d = n ∧ ringKrullDim R = h := by
  classical
  obtain ⟨p, hp, -, -, hl⟩ := hB.atPrime hBR hRB
  letI : Algebra k (B'.restrictScalars vk.integer) :=
    ((algebraMap k K).codRestrict (B'.restrictScalars vk.integer) fun c => B'.algebraMap_mem c).toAlgebra
  letI : Algebra k R := ((algebraMap k K).codRestrict R hk).toAlgebra
  letI : Algebra (B'.restrictScalars vk.integer) R := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  haveI : IsScalarTower k (B'.restrictScalars vk.integer) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k (B'.restrictScalars vk.integer) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k B' := (Subalgebra.fg_iff_finiteType B').1 hfg
  let eBB : B' ≃ₐ[k] (B'.restrictScalars vk.integer) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  haveI : Algebra.FiniteType k (B'.restrictScalars vk.integer) := Algebra.FiniteType.equiv inferInstance eBB
  haveI : IsFractionRing (B'.restrictScalars vk.integer) K :=
    IsFractionRing.of_field (B'.restrictScalars vk.integer) K fun z => by
      obtain ⟨a, ha, b, hb, rfl⟩ := hfrac z
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  haveI := hp
  haveI : IsLocalization.AtPrime R p := hl
  obtain ⟨h, d, hh, hd, hs⟩ := exists_ringKrullDim_add_trdeg_residueField_eq k hD (B'.restrictScalars vk.integer) R K p n hn
  obtain ⟨w, hw1, hw2⟩ := exists_transcendenceBasis_fin k (ResidueField R) d hd
  choose Wr hWr using fun i => residue_surjective (w i)
  let valk : R →ₐ[k] K := { R.val.toRingHom with commutes' := fun _ => rfl }
  let resk : R →ₐ[k] ResidueField R := Ideal.Quotient.mkₐ k (maximalIdeal R)
  have hval : ∀ {σ : Type} (v : σ → R) (q : MvPolynomial σ k),
      ((MvPolynomial.aeval v q : R) : K) = MvPolynomial.aeval (fun s => (v s : K)) q := by
    intro σ v q
    show valk (MvPolynomial.aeval v q) = _
    rw [MvPolynomial.comp_aeval_apply]; rfl
  have hres : ∀ {σ : Type} (v : σ → R) (q : MvPolynomial σ k),
      residue R (MvPolynomial.aeval v q) = MvPolynomial.aeval (fun s => residue R (v s)) q := by
    intro σ v q
    show resk (MvPolynomial.aeval v q) = _
    rw [MvPolynomial.comp_aeval_apply]; rfl
  have hw' : (fun s => residue R (Wr s)) = w := funext hWr
  refine ⟨h, d, fun i => (Wr i : K), ⟨?_, ?_⟩, hs, hh⟩
  · intro P hP
    rw [← hval Wr P, hB.isU_iff]
    by_contra hnu
    have h0 : residue R (MvPolynomial.aeval Wr P) = 0 :=
      (residue_eq_zero_iff _).2 (by rw [mem_maximalIdeal, mem_nonunits_iff]; exact hnu)
    rw [hres, hw'] at h0
    exact ne_zero_of_isPrimitive hP ((algebraicIndependent_iff.1 hw1) P h0)
  · intro f hf
    have h1 := hw2 (residue R ⟨f, hf⟩)
    rw [algebraicIndependent_iff] at h1
    obtain ⟨q, hq⟩ := not_forall.1 h1
    obtain ⟨hq1, hq0⟩ := Classical.not_imp.1 hq
    obtain ⟨c, -, hprim⟩ := exists_C_mul_isPrimitive (vk := vk) q hq0
    refine ⟨MvPolynomial.C c * q, hprim, ?_⟩
    have e : (fun o : Option (Fin d) => Option.elim o f fun i => (Wr i : K)) =
        fun o => ((Option.elim o (⟨f, hf⟩ : R) Wr : R) : K) := by
      funext o; cases o <;> rfl
    rw [e, ← hval (fun o : Option (Fin d) => Option.elim o (⟨f, hf⟩ : R) Wr) (MvPolynomial.C c * q)]
    refine ⟨Subtype.property _, fun hU => ?_⟩
    rw [hB.isU_iff] at hU
    have h0 : residue R (MvPolynomial.aeval (fun o : Option (Fin d) => Option.elim o (⟨f, hf⟩ : R) Wr)
        (MvPolynomial.C c * q)) = 0 := by
      have e2 : (fun o : Option (Fin d) => residue R (Option.elim o (⟨f, hf⟩ : R) Wr)) =
          fun o : Option (Fin d) => o.elim (residue R ⟨f, hf⟩) w := by
        funext o
        cases o with
        | none => rfl
        | some i => exact hWr i
      rw [hres, e2, map_mul, hq1, mul_zero]
    exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 ((residue_eq_zero_iff _).1 h0))) hU

theorem exists_residueTranscendenceBasis_of_isPoint (hB : SpecLocalizationProperties vk) (hD : DimensionFormulaFiniteType (k := k)) (R : Subalgebra vk.integer K) [IsLocalRing R] (n : ℕ) (hR : IsPoint R)
    (hn : Algebra.trdeg k K = n) (hk : ∀ c : k, algebraMap k K c ∈ R) :
    ∃ (h d : ℕ) (W : Fin d → K), IsResidueTranscendenceBasis R W ∧ h + d = n ∧ ringKrullDim R = h := by
  obtain ⟨A, hA, hRA⟩ := hR
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  have hAB : A ≤ (Algebra.adjoin k (A : Set K)).restrictScalars vk.integer :=
    fun a ha => (Algebra.subset_adjoin ha : a ∈ Algebra.adjoin k (A : Set K))
  have hBR' : ∀ x, x ∈ Algebra.adjoin k (A : Set K) → x ∈ R := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact hAR h
    | algebraMap c => exact hk c
    | add x y _ _ h1 h2 => exact R.add_mem h1 h2
    | mul x y _ _ h1 h2 => exact R.mul_mem h1 h2
  have hBR : (Algebra.adjoin k (A : Set K)).restrictScalars vk.integer ≤ R := fun x hx => hBR' x hx
  obtain ⟨T, hT⟩ := hA.1
  have hTA : (T : Set K) ⊆ A := fun t ht => hT ▸ (Algebra.subset_adjoin ht : t ∈ Algebra.adjoin vk.integer (T : Set K))
  have hAle : A ≤ (Algebra.adjoin k (T : Set K)).restrictScalars vk.integer := by
    rw [← hT]
    exact Algebra.adjoin_le fun t ht => (Algebra.subset_adjoin ht : t ∈ Algebra.adjoin k (T : Set K))
  have hfg : (Algebra.adjoin k (A : Set K)).FG :=
    ⟨T, le_antisymm (Algebra.adjoin_mono hTA)
      (Algebra.adjoin_le fun a ha => (hAle ha : a ∈ Algebra.adjoin k (T : Set K)))⟩
  refine exists_residueTranscendenceBasis_of_mem_spec_fg hB hD R n hn hk (Algebra.adjoin k (A : Set K)) hfg (fun z => ?_) hBR (hB.mid hRA hAB hBR)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hA.2.1 z
  exact ⟨a, hAB ha, b, hAB hb, rfl⟩

end DimensionAtPoints

theorem dimensionFormulaPoint_of_verticalPoint (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hD : DimensionFormulaFiniteType (k := k))
    (hV : DimensionFormulaVerticalPoint vk) : DimensionFormulaPoint vk := by
  intro K _ _ R _ n hR hn
  by_cases hv : ∃ c : k, c ≠ 0 ∧ algebraMap k K c ∈ nonunitsIn R
  · obtain ⟨h, d, W, h1, h2, h3⟩ := hV K R n hR hn hv
    refine ⟨h, d, W, h1, h2, fun hk => ?_, fun _ => h3⟩
    obtain ⟨c, hc0, hc⟩ := hv
    exact absurd ⟨hc.1, (_root_.map_ne_zero _).2 hc0, by rw [← map_inv₀]; exact hk _⟩ hc.2
  · have hk : ∀ c : k, algebraMap k K c ∈ R := by
      intro c
      by_cases hc0 : c = 0
      · rw [hc0, map_zero]; exact R.zero_mem
      rcases le_total (vk c) 1 with h1 | h1
      · exact R.algebraMap_mem (⟨c, h1⟩ : vk.integer)
      · have h2 : vk c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
        have hx : algebraMap k K c⁻¹ ∈ R := R.algebraMap_mem (⟨c⁻¹, h2⟩ : vk.integer)
        have hU : IsUnitIn R (algebraMap k K c⁻¹) := by
          by_contra hU
          exact hv ⟨c⁻¹, inv_ne_zero hc0, hx, hU⟩
        have h3 := hU.2.2
        rwa [map_inv₀, inv_inv] at h3
    obtain ⟨h, d, W, h1, h2, h3⟩ := DimensionAtPoints.exists_residueTranscendenceBasis_of_isPoint hB hD R n hR hn hk
    exact ⟨h, d, W, h1, h2, fun _ => h3, fun hv' => absurd hv' hv⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
