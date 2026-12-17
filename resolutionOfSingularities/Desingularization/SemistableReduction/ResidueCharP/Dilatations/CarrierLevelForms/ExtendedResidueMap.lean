import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MaximalMinorUnit
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BaseChangeMaximalIdeal
open scoped NNReal BigOperators
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {K' : Type u} [Field K'] [Algebra kk K']

theorem extendedResidueMap_unique {ξ : Subalgebra L.valuation.integer L.FormField} {ρ : ξ →+* K'} {ρo ρo' : L.baseChangePoint ξ →+* K'} (h : IsResidueMapExtension L ξ ρ ρo)
    (h' : IsResidueMapExtension L ξ ρ ρo') : ρo = ρo' := by
  have hA : ∀ b (hb : b ∈ L.baseChangeSubalgebra ξ), ρo ⟨b, baseChangeSubalgebra_le_baseChangePoint L ξ hb⟩ = ρo' ⟨b, baseChangeSubalgebra_le_baseChangePoint L ξ hb⟩ := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      rw [h.ext ⟨f, hf⟩, h'.ext ⟨f, hf⟩]
    | algebraMap c =>
      have e : (⟨algebraMap g.vE.integer K c, baseChangeSubalgebra_le_baseChangePoint L ξ ((L.baseChangeSubalgebra ξ).algebraMap_mem c)⟩ : L.baseChangePoint ξ) = algebraMap g.vE.integer (L.baseChangePoint ξ) c := rfl
      rw [e, h.const, h'.const]
    | add x y hx hy e1 e2 =>
      have e : (⟨x + y, baseChangeSubalgebra_le_baseChangePoint L ξ ((L.baseChangeSubalgebra ξ).add_mem hx hy)⟩ : L.baseChangePoint ξ) = ⟨x, baseChangeSubalgebra_le_baseChangePoint L ξ hx⟩ + ⟨y, baseChangeSubalgebra_le_baseChangePoint L ξ hy⟩ := rfl
      rw [e, RingHom.map_add, RingHom.map_add, e1, e2]
    | mul x y hx hy e1 e2 =>
      have e : (⟨x * y, baseChangeSubalgebra_le_baseChangePoint L ξ ((L.baseChangeSubalgebra ξ).mul_mem hx hy)⟩ : L.baseChangePoint ξ) = ⟨x, baseChangeSubalgebra_le_baseChangePoint L ξ hx⟩ * ⟨y, baseChangeSubalgebra_le_baseChangePoint L ξ hy⟩ := rfl
      rw [e, map_mul, map_mul, e1, e2]
  ext ⟨x, hx⟩
  have hx' : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra ξ) (L.extendedMaxIdeal ξ) := hx
  revert hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx =>
    intro hx0
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact hA x hx
    · have hb0 : (b : K) ≠ 0 := fun h0 => hb (by
        have : b = 0 := Subtype.ext h0
        rw [this]; exact (L.extendedMaxIdeal ξ).zero_mem)
      have hbP : (b : K) ∈ L.baseChangePoint ξ := baseChangeSubalgebra_le_baseChangePoint L ξ b.2
      have e1 : ρo ⟨(b : K)⁻¹, hx0⟩ * ρo ⟨b, hbP⟩ = 1 := by
        rw [← map_mul, ← map_one ρo]; congr 1; exact Subtype.ext (inv_mul_cancel₀ hb0)
      have e2 : ρo' ⟨(b : K)⁻¹, hx0⟩ * ρo' ⟨b, hbP⟩ = 1 := by
        rw [← map_mul, ← map_one ρo']; congr 1; exact Subtype.ext (inv_mul_cancel₀ hb0)
      rw [eq_inv_of_mul_eq_one_left e1, eq_inv_of_mul_eq_one_left e2, hA b b.2]
  | algebraMap c =>
    intro hx0
    have e : (⟨algebraMap g.vE.integer K c, hx0⟩ : L.baseChangePoint ξ) = algebraMap g.vE.integer (L.baseChangePoint ξ) c := rfl
    rw [e, h.const, h'.const]
  | add x y hx hy e1 e2 =>
    intro hx0
    have hx1 : x ∈ L.baseChangePoint ξ := hx
    have hy1 : y ∈ L.baseChangePoint ξ := hy
    have e : (⟨x + y, hx0⟩ : L.baseChangePoint ξ) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
    rw [e, RingHom.map_add, RingHom.map_add, e1 hx1, e2 hy1]
  | mul x y hx hy e1 e2 =>
    intro hx0
    have hx1 : x ∈ L.baseChangePoint ξ := hx
    have hy1 : y ∈ L.baseChangePoint ξ := hy
    have e : (⟨x * y, hx0⟩ : L.baseChangePoint ξ) = ⟨x, hx1⟩ * ⟨y, hy1⟩ := rfl
    rw [e, map_mul, map_mul, e1 hx1, e2 hy1]

theorem exists_residueMap_mem_of_dominates (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) {ξ : Subalgebra L.valuation.integer L.FormField} {ρ : ξ →+* K'} {ρo : L.baseChangePoint ξ →+* K'}
    (hUp : IsResidueMapExtension L ξ ρ ρo) (hlocP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (L.baseChangePoint ξ)) (hvert : IsVertical g (L.baseChangePoint ξ))
    (hnz : ∀ x : L.baseChangePoint ξ, (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint ξ) → ρo x = 0) {S : Subalgebra L.valuation.integer L.FormField} (hSξ : S ≤ ξ)
    {R' : Subalgebra kk K'} (hdomR' : Desingularization.LogRegularModels.Dominates R' (imageSubalgebra ρ S)) :
    ∀ x ∈ L.baseChangePoint S, ∃ hx : x ∈ L.baseChangePoint ξ, ρo ⟨x, hx⟩ ∈ R' := by
  haveI : IsLocalRing (L.baseChangePoint ξ) := hBo.loc_iff.1 hlocP
  have hup : L.baseChangeSubalgebra S ≤ L.baseChangePoint ξ := (baseChangeSubalgebra_mono hSξ).trans (baseChangeSubalgebra_le_baseChangePoint L ξ)
  have hA : ∀ b ∈ L.baseChangeSubalgebra (S), ∃ s, ∃ hs : s ∈ S, ∃ hb : b ∈ L.baseChangePoint ξ, ρo ⟨b, hb⟩ = ρ ⟨s, hSξ hs⟩ ∧
      b - L.incl s ∈ baseChangeMaximalIdealSpan L (S) := by
    intro b hb
    obtain ⟨s, hs, e⟩ := exists_sub_mem_baseChangeMaximalIdealSpan (S) b hb
    have hn := baseChangeMaximalIdealSpan_subset_nonunitsIn hBo hlocP hvert hup e
    have hsm : L.incl s ∈ L.baseChangePoint ξ := hup (Algebra.subset_adjoin ⟨s, hs, rfl⟩)
    refine ⟨s, hs, hup hb, ?_, e⟩
    calc ρo ⟨b, hup hb⟩ = ρo (toBaseChangePoint L ξ ⟨s, hSξ hs⟩) + ρo ⟨b - L.incl s, (L.baseChangePoint ξ).sub_mem (hup hb) hsm⟩ := by
          rw [← RingHom.map_add]
          congr 1
          exact Subtype.ext (by show b = L.incl s + (b - L.incl s); ring)
      _ = ρ ⟨s, hSξ hs⟩ := by
          rw [hnz ⟨b - L.incl s, (L.baseChangePoint ξ).sub_mem (hup hb) hsm⟩ hn, add_zero]
          exact hUp.ext ⟨s, hSξ hs⟩ _
  have himR : ∀ s (hs : s ∈ S), ρ ⟨s, hSξ hs⟩ ∈ R' := fun s hs => hdomR'.1 (Algebra.subset_adjoin ⟨⟨s, hSξ hs⟩, hs, rfl⟩)
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · obtain ⟨s, hs, hb', e, -⟩ := hA x hx
      exact ⟨hb', by rw [e]; exact himR s hs⟩
    · obtain ⟨s, hs, hb', e, hmO⟩ := hA b b.2
      have hsm : L.incl s ∈ L.baseChangeSubalgebra (S) := Algebra.subset_adjoin ⟨s, hs, rfl⟩
      have hsU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (S) s := by
        by_contra hns
        apply hb
        obtain ⟨hm, hnI⟩ := mem_maximalIdeal_of_mem_baseChangeMaximalIdealSpan (S) _ hmO
        have h1 : (⟨L.incl s, hsm⟩ : L.baseChangeSubalgebra (S)) ∈ L.extendedMaxIdeal (S) :=
          Ideal.subset_span (Or.inl ⟨s, ⟨hs, hns⟩, rfl⟩)
        have : b = (⟨L.incl s, hsm⟩ : L.baseChangeSubalgebra (S)) + ⟨_, hm⟩ :=
          Subtype.ext (by show (b : K) = L.incl s + (b - L.incl s); ring)
        rw [this]
        exact (L.extendedMaxIdeal (S)).add_mem h1 hnI
      have hn := baseChangeMaximalIdealSpan_subset_nonunitsIn hBo hlocP hvert hup hmO
      have hbU : IsUnit (⟨b, hb'⟩ : L.baseChangePoint ξ) := by
        by_contra hnb
        have hsU' : IsUnit (toBaseChangePoint L ξ ⟨s, hSξ hs⟩) := by
          refine isUnit_iff_exists_inv.2 ⟨toBaseChangePoint L ξ ⟨s⁻¹, hSξ hsU.2.2⟩, ?_⟩
          rw [← map_mul]
          have : (⟨s, hSξ hs⟩ : ξ) * ⟨s⁻¹, hSξ hsU.2.2⟩ = 1 := Subtype.ext (by simp [hsU.2.1])
          rw [this, map_one]
        have hm1 : (⟨b, hb'⟩ : L.baseChangePoint ξ) ∈ IsLocalRing.maximalIdeal (L.baseChangePoint ξ) := (IsLocalRing.mem_maximalIdeal _).2 hnb
        have hm2 : (⟨b - L.incl s, (L.baseChangePoint ξ).sub_mem hb' (hup hsm)⟩ : L.baseChangePoint ξ) ∈ IsLocalRing.maximalIdeal (L.baseChangePoint ξ) := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hBo.isU_iff]; exact hn.2
        have heq : toBaseChangePoint L ξ ⟨s, hSξ hs⟩ = ⟨b, hb'⟩ - ⟨b - L.incl s, (L.baseChangePoint ξ).sub_mem hb' (hup hsm)⟩ :=
          Subtype.ext (by show L.incl s = b - (b - L.incl s); ring)
        have h3 := (IsLocalRing.mem_maximalIdeal _).1 (Ideal.sub_mem _ hm1 hm2)
        rw [← heq] at h3
        exact h3 hsU'
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hbU
      have hyv : (y : K) = (b : K)⁻¹ := by
        have h0 := congrArg Subtype.val hy
        have h0' : (b : K) * (y : K) = 1 := h0
        exact (eq_inv_of_mul_eq_one_right h0')
      have hmem : (b : K)⁻¹ ∈ L.baseChangePoint ξ := hyv ▸ y.2
      refine ⟨hmem, ?_⟩
      have hy' : (⟨(b : K)⁻¹, hmem⟩ : L.baseChangePoint ξ) = y := Subtype.ext hyv.symm
      have hρy : ρo ⟨b, hb'⟩ * ρo y = 1 := by rw [← map_mul, hy, map_one]
      rw [hy', eq_inv_of_mul_eq_one_right hρy, e]
      have hsinv : ρ ⟨s⁻¹, hSξ hsU.2.2⟩ = (ρ ⟨s, hSξ hs⟩)⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← map_mul]
        have : (⟨s, hSξ hs⟩ : ξ) * ⟨s⁻¹, hSξ hsU.2.2⟩ = 1 := Subtype.ext (by simp [hsU.2.1])
        rw [this, map_one]
      rw [← hsinv]
      exact himR _ hsU.2.2
  | algebraMap c =>
    refine ⟨(L.baseChangePoint ξ).algebraMap_mem c, ?_⟩
    rw [show (⟨algebraMap g.vE.integer K c, (L.baseChangePoint ξ).algebraMap_mem c⟩ : L.baseChangePoint ξ) = algebraMap g.vE.integer (L.baseChangePoint ξ) c from rfl,
      hUp.const]
    exact R'.algebraMap_mem _
  | add x y hx hy h1 h2 =>
    obtain ⟨hx', e1⟩ := h1
    obtain ⟨hy', e2⟩ := h2
    refine ⟨(L.baseChangePoint ξ).add_mem hx' hy', ?_⟩
    have : (⟨x + y, (L.baseChangePoint ξ).add_mem hx' hy'⟩ : L.baseChangePoint ξ) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
    rw [this, RingHom.map_add]
    exact R'.add_mem e1 e2
  | mul x y hx hy h1 h2 =>
    obtain ⟨hx', e1⟩ := h1
    obtain ⟨hy', e2⟩ := h2
    refine ⟨(L.baseChangePoint ξ).mul_mem hx' hy', ?_⟩
    have : (⟨x * y, (L.baseChangePoint ξ).mul_mem hx' hy'⟩ : L.baseChangePoint ξ) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
    rw [this, map_mul]
    exact R'.mul_mem e1 e2
end

end Desingularization.SemistableReduction.LevelIdeals
