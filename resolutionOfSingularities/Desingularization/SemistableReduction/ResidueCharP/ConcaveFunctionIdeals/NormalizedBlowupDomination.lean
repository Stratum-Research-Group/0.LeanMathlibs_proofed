import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem dominates_trans_of_dominates_of_dominates {O R R₀ : Subalgebra g.vE.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O R) (h' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O R₀ := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem isUnitIn_of_dominates_of_mem {O R : Subalgebra g.vE.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O R) {x : K} (hx : x ∈ R) (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn O x) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x := by
  by_contra hn
  exact (h.2 ⟨hx, hn⟩).2 hu

theorem mem_normalization_iff {D : Subalgebra g.vE.integer K} {x : K} : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D ↔ IsIntegral D x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := D) (x := algebraMap g.vE.integer D r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem self_le_normalization (D : Subalgebra g.vE.integer K) : D ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D := fun x hx =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := D) (A := K) (x := (⟨x, hx⟩ : D)))

theorem isIntegral_of_le {D R : Subalgebra g.vE.integer K} (h : D ≤ R) {x : K} (hx : IsIntegral D x) : IsIntegral R x := by
  obtain ⟨P, hmon, hroot⟩ := hx
  refine ⟨P.map (Subalgebra.inclusion h).toRingHom, hmon.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hroot

theorem mem_normalization_of_isIntegral (D : Subalgebra g.vE.integer K) (x : K) (hx : IsIntegral (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D) x) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D := by
  rw [mem_normalization_iff]
  let φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization D →+* integralClosure D K :=
    { toFun := fun y => ⟨(y : K), mem_normalization_iff.1 y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h2 : IsIntegral (integralClosure D K) x := by
    obtain ⟨P, hmon, hroot⟩ := hx
    refine ⟨P.map φ, hmon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hroot
  exact isIntegral_trans x h2

theorem le_of_dominates_of_mem_spec_normalization_adjoin_div {R₀ R R' O : Subalgebra g.vE.integer K} {I : Set K} {j j' : K} (hj : j ∈ I) (hj' : j' ∈ I) (hj0 : j ≠ 0) (hj0' : j' ≠ 0)
    (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin g.vE.integer ((R₀ : Set K) ∪ (fun f => f / j) '' I))))
    (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin g.vE.integer ((R₀ : Set K) ∪ (fun f => f / j') '' I))))
    (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O R) (hO' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O R') : R' ≤ R := by
  have hBR := le_of_mem_spec hR
  have hBR' := le_of_mem_spec hR'
  have hDR := (self_le_normalization _).trans hBR
  have hDR' := (self_le_normalization _).trans hBR'
  have h1 : j' / j ∈ R := hDR (Algebra.subset_adjoin (Or.inr ⟨j', hj', rfl⟩))
  have h2 : j / j' ∈ R' := hDR' (Algebra.subset_adjoin (Or.inr ⟨j, hj, rfl⟩))
  have hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (j' / j) :=
    isUnitIn_of_dominates_of_mem hO h1 ⟨hO.1 h1, div_ne_zero hj0' hj0, by rw [inv_div]; exact hO'.1 h2⟩
  have h3 : j / j' ∈ R := by have := hu.2.2; rwa [inv_div] at this
  have hD'R : Algebra.adjoin g.vE.integer ((R₀ : Set K) ∪ (fun f => f / j') '' I) ≤ R := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hDR (Algebra.subset_adjoin (Or.inl hx))
    · have h4 : f / j ∈ R := hDR (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
      have : f / j' = f / j * (j / j') := by field_simp
      show f / j' ∈ R
      rw [this]; exact R.mul_mem h4 h3
  have hRn : ∀ x : K, IsIntegral R x → x ∈ R := by
    obtain ⟨q, hq, rfl⟩ := hR
    exact mem_localizationAt_of_isIntegral _ (mem_normalization_of_isIntegral _) q hq
  have hB'R : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin g.vE.integer ((R₀ : Set K) ∪ (fun f => f / j') '' I)) ≤ R :=
    fun x hx => hRn x (isIntegral_of_le hD'R (mem_normalization_iff.1 hx))
  obtain ⟨q', hq', rfl⟩ := hR'
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hB'R hx
  · have hb0 : (b : K) ≠ 0 := fun h => hb (by
      have : b = 0 := Subtype.ext h
      rw [this]; exact q'.zero_mem)
    have hbi : (b : K)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt _ q' := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    exact (isUnitIn_of_dominates_of_mem hO (hB'R b.2) ⟨hO.1 (hB'R b.2), hb0, hO'.1 hbi⟩).2.2

theorem eq_of_mem_normalizedBlowup_of_dominates {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) :
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V J, ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V J, ∀ O : Subalgebra g.vE.integer K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O R' → R = R' := by
  rintro R ⟨R₀, hR₀, j, hj, hj0, A, rfl, hR, hdom⟩ R' ⟨R₀', hR₀', j', hj', hj0', A', rfl, hR', hdom'⟩ O hval hO hO'
  obtain rfl : R₀ = R₀' := hV.2 R₀ hR₀ R₀' hR₀' O hval (dominates_trans_of_dominates_of_dominates hO hdom) (dominates_trans_of_dominates_of_dominates hO' hdom')
  exact le_antisymm (le_of_dominates_of_mem_spec_normalization_adjoin_div hj' hj hj0' hj0 hR' hR hO' hO) (le_of_dominates_of_mem_spec_normalization_adjoin_div hj hj' hj0 hj0' hR hR' hO hO')

end

theorem isSeparatedVariety_normalizedBlowup (p : ℕ) [Fact p.Prime] {kk : Type u} [Field kk] [IsAlgClosed kk] [CharP kk p] {g : RankOneBase kk} {K : Type u} [Field K]
    [Algebra g.Eb K] {L : FunctionFieldForm g K} {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K)
    (s' : FormModel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V J)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V J) := by
  refine ⟨?_, eq_of_mem_normalizedBlowup_of_dominates hV J⟩
  obtain ⟨s, hfin, hch, hcov⟩ := s'.cov
  refine ⟨s, hfin, ?_, fun A hA => (hch A hA).1, hcov⟩
  obtain ⟨⟨sA, -, ⟨A', hA'⟩, -, hE⟩, -⟩ := s'.var
  have hS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' ⊥ ∈ s'.𝒳 := by
    rw [hE]; exact Set.mem_iUnion₂.2 ⟨A', hA', ⊥, Ideal.isPrime_bot, rfl⟩
  obtain ⟨R, hR, -⟩ := s'.loc _ hS
  rw [hcov] at hR
  obtain ⟨A, hA, -⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hA⟩

end Desingularization.SemistableReduction.LevelIdeals
