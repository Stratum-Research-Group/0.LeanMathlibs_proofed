import Desingularization.SemistableReduction.AbhyankarInequality.SeparableResidueGenerator
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks Polynomial

theorem valuation_eq_one_of_mem_adjoin {S : ℕ} {W : Fin S → Ω} (hW : Desingularization.AlgebraicIndependentResidues k w W) {c : Ω}
    (hc : c ∈ adjoin k (Set.range W)) : w c ≤ 1 ∧ (c ≠ 0 → w c = 1) := by
  obtain ⟨r, hr, s, hs, hs0, rfl⟩ := exists_eq_div_of_mem_adjoin hc
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  have hQ : Q ≠ 0 := fun h => hs0 (by rw [h]; simp)
  have hs1 := hW Q hQ
  by_cases hP : P = 0
  · simp [hP]
  · have hr1 := hW P hP
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr1 hs1 ⊢
    rw [map_div₀, hr1, hs1, div_one]
    exact ⟨le_rfl, fun _ => rfl⟩

section
variable (hw : IsTrivialOnBase k Ω w) {K : IntermediateField k Ω} {s : ℕ} (Wb : Fin s → residueSubfield hw K)
  (hWb : AlgebraicIndependent k Wb)

include hWb in
theorem exists_lift_algebraicIndependentResidues : ∃ W : Fin s → Ω, (∀ l, W l ∈ K) ∧ (∀ l, w (W l) ≤ 1) ∧
    (∀ l, residue hw (W l) = ((Wb l : residueSubfield hw K) : ResidueField hw)) ∧ Desingularization.AlgebraicIndependentResidues k w W := by
  have h := fun l => (Wb l).2
  choose W hWK hW1 hWr using h
  refine ⟨W, hWK, hW1, hWr, fun P hP => ?_⟩
  obtain ⟨h1, h2⟩ := residue_aeval hw W hW1 P
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  rw [← residue_eq_zero_iff hw h1, h2] at hlt
  have e : (fun i => residue hw (W i)) = fun i => (residueSubfield hw K).val (Wb i) := funext hWr
  rw [e, ← DFunLike.congr_fun (MvPolynomial.comp_aeval Wb (residueSubfield hw K).val) P] at hlt
  have : MvPolynomial.aeval Wb P = 0 := Subtype.ext hlt
  exact hP ((algebraicIndependent_iff.1 hWb) P this)

theorem residue_aeval_of_residue_eq {W : Fin s → Ω} (hW1 : ∀ l, w (W l) ≤ 1)
    (hWr : ∀ l, residue hw (W l) = ((Wb l : residueSubfield hw K) : ResidueField hw)) (P : MvPolynomial (Fin s) k) :
    residue hw (MvPolynomial.aeval W P) = ((MvPolynomial.aeval Wb P : residueSubfield hw K) : ResidueField hw) := by
  rw [(residue_aeval hw W hW1 P).2]
  have e : (fun i => residue hw (W i)) = fun i => (residueSubfield hw K).val (Wb i) := funext hWr
  rw [e, ← DFunLike.congr_fun (MvPolynomial.comp_aeval Wb (residueSubfield hw K).val) P]; rfl

theorem coe_coe_inj {E : IntermediateField k (residueSubfield hw K)} {e e' : E}
    (h : ((e : residueSubfield hw K) : ResidueField hw) = ((e' : residueSubfield hw K) : ResidueField hw)) : e = e' :=
  Subtype.ext (Subtype.ext h)

include hWb in
theorem exists_ringEquiv_adjoin_residue {W : Fin s → Ω} (hW1 : ∀ l, w (W l) ≤ 1)
    (hWr : ∀ l, residue hw (W l) = ((Wb l : residueSubfield hw K) : ResidueField hw)) (hW : Desingularization.AlgebraicIndependentResidues k w W) :
    ∃ ψ : adjoin k (Set.range W) ≃+* adjoin k (Set.range Wb),
      ∀ f : adjoin k (Set.range W), residue hw (f : Ω) =
        (((ψ f : adjoin k (Set.range Wb)) : residueSubfield hw K) : ResidueField hw) := by
  set F' := adjoin k (Set.range W)
  set E := adjoin k (Set.range Wb)
  have hmemE : ∀ Q : MvPolynomial (Fin s) k, MvPolynomial.aeval Wb Q ∈ E := fun Q =>
    IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩)
  have hmemF : ∀ Q : MvPolynomial (Fin s) k, MvPolynomial.aeval W Q ∈ F' := fun Q =>
    IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩)
  have hF2 : ∀ f : F', ∃ e : E, residue hw (f : Ω) = ((e : residueSubfield hw K) : ResidueField hw) := by
    intro f
    obtain ⟨r, hr, t, ht, ht0, hf⟩ := exists_eq_div_of_mem_adjoin f.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := ht
    have hQ : Q ≠ 0 := fun h => ht0 (by rw [h]; simp)
    refine ⟨⟨MvPolynomial.aeval Wb P / MvPolynomial.aeval Wb Q, div_mem (hmemE P) (hmemE Q)⟩, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
    rw [hf, residue_div hw (residue_aeval hw W hW1 P).1 (hW Q hQ), residue_aeval_of_residue_eq hw Wb hW1 hWr,
      residue_aeval_of_residue_eq hw Wb hW1 hWr]
    push_cast; rfl
  have hF3 : ∀ e : E, ∃ f : F', residue hw (f : Ω) = ((e : residueSubfield hw K) : ResidueField hw) := by
    intro e
    obtain ⟨r, hr, t, ht, ht0, he⟩ := exists_eq_div_of_mem_adjoin e.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := ht
    have hQ : Q ≠ 0 := fun h => ht0 (by rw [h]; simp)
    refine ⟨⟨MvPolynomial.aeval W P / MvPolynomial.aeval W Q, div_mem (hmemF P) (hmemF Q)⟩, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
    show residue hw (MvPolynomial.aeval W P / MvPolynomial.aeval W Q) = _
    rw [he, residue_div hw (residue_aeval hw W hW1 P).1 (hW Q hQ), residue_aeval_of_residue_eq hw Wb hW1 hWr,
      residue_aeval_of_residue_eq hw Wb hW1 hWr]
    push_cast; rfl
  choose φ hφ using hF2
  have hle : ∀ f : F', w (f : Ω) ≤ 1 := fun f => (valuation_eq_one_of_mem_adjoin hW f.2).1
  let ψ0 : F' →+* E :=
    { toFun := φ
      map_one' := coe_coe_inj hw (by rw [← hφ]; push_cast; rw [residue_one hw])
      map_mul' := fun a b => coe_coe_inj hw (by
        rw [← hφ]; push_cast; rw [residue_mul hw (hle a) (hle b), hφ, hφ])
      map_zero' := coe_coe_inj hw (by rw [← hφ]; push_cast; rw [residue_zero hw])
      map_add' := fun a b => coe_coe_inj hw (by
        rw [← hφ]; push_cast; rw [residue_add hw (hle a) (hle b), hφ, hφ]) }
  have hbij : Function.Bijective ψ0 := by
    refine ⟨ψ0.injective, fun e => ?_⟩
    obtain ⟨f, hf⟩ := hF3 e
    exact ⟨f, coe_coe_inj hw (by rw [← hf]; exact (hφ f).symm)⟩
  exact ⟨RingEquiv.ofBijective ψ0 hbij, fun f => hφ f⟩

end

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound
