import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.IdealRestriction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AwaySubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field L] [Algebra k L]

theorem exists_isUnitIn_inclusion_mem_of_isIntegral (hB : SpecLocalizationProperties vk) {A N C : Subalgebra vk.integer L} (hAN : A ≤ N)
    (hint : ∀ n ∈ N, IsIntegral A n) (hC : C ∈ spec A) (I : Ideal N)
    (hI : ∀ Q : Ideal N, Q.IsPrime → Dominates (localizationAt N Q) C → ¬ I ≤ Q) :
    ∃ m : A, IsUnitIn C (m : L) ∧ Subalgebra.inclusion hAN m ∈ I := by
  by_contra H
  push_neg at H
  have hAC := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hC
  obtain ⟨p, hp, hpu, -, -⟩ := hB.atPrime hAC hC
  letI : Algebra A N := (Subalgebra.inclusion hAN).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral A N := ⟨fun n => by
    let g : N →ₐ[A] L :=
      { toFun := fun n => (n : L), map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    exact (isIntegral_algHom_iff g Subtype.val_injective).1 (hint n n.2)⟩
  haveI := hp
  have hcomap : I.comap (algebraMap A N) ≤ p := by
    intro a ha
    rw [hpu]
    intro hu
    exact H a hu ha
  obtain ⟨Q, hIQ, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p I hcomap
  have hQm : ∀ a : A, Subalgebra.inclusion hAN a ∈ Q ↔ ¬ IsUnitIn C (a : L) := by
    intro a
    rw [← hpu, ← hQp, Ideal.mem_comap]
    rfl
  have hl := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hC).2
  have hfr : ∀ x ∈ C, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn C b ∧ x = a / b ∧ x ∈ localizationAt N Q ∧
      IsUnitIn (localizationAt N Q) b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl.2 x hx
    have hbQ : Subalgebra.inclusion hAN ⟨b, hb⟩ ∉ Q := fun h => (hQm ⟨b, hb⟩).1 h hbu
    have hbu' : IsUnitIn (localizationAt N Q) b := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isUnitIn_localizationAt_iff hQ (Subalgebra.inclusion hAN ⟨b, hb⟩)).2 hbQ
    refine ⟨a, ha, b, hb, hbu, rfl, ?_, hbu'⟩
    rw [div_eq_mul_inv]
    exact (localizationAt N Q).mul_mem (Algebra.subset_adjoin (Or.inl (hAN ha))) hbu'.2.2
  refine hI Q hQ ⟨fun x hx => by obtain ⟨-, -, -, -, -, -, h, -⟩ := hfr x hx; exact h, fun x hx => ?_⟩ hIQ
  obtain ⟨a, ha, b, hb, hbu, rfl, hmem, hbu'⟩ := hfr x hx.1
  refine ⟨hmem, fun hu => ?_⟩
  have hau : ¬ IsUnitIn C a := fun h => hx.2 (by
    rw [div_eq_mul_inv]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul h (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.inv hbu))
  have haQ : Subalgebra.inclusion hAN ⟨a, ha⟩ ∈ Q := (hQm ⟨a, ha⟩).2 hau
  have h2 : IsUnitIn (localizationAt N Q) (a / b * b) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul hu hbu'
  rw [div_mul_cancel₀ _ hbu.2.1] at h2
  exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isUnitIn_localizationAt_iff hQ _).1 h2 haQ
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

theorem span_subset_of_subset {L : Type u} [Field L] [Algebra k L] {R : Subalgebra vk.integer L} {S : Set L} (h : S ⊆ R) :
    span R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => show (r : L) * x ∈ R; exact R.mul_mem r.2 hx

theorem span_one {L : Type u} [Field L] [Algebra k L] (R : Subalgebra vk.integer L) :
    span R {1} = (R : Set L) := by
  ext x
  constructor
  · exact fun hx => span_subset_of_subset (Set.singleton_subset_iff.2 R.one_mem) hx
  · intro hx
    have := mul_mem_span (S := {1}) hx (Submodule.subset_span rfl)
    rwa [mul_one] at this

theorem preimageIdeal_eq_of_not_le {X : ModelSpace vk K} {J' : IdealSheaf vk K'} {R : Subalgebra vk.integer K} (hR : ¬ R ≤ ξ) :
    preimageIdeal X ρ J' R = (R : Set K) := by
  ext f
  constructor
  · exact fun hf => hf.1
  · exact fun hf => ⟨hf, fun _ _ _ hb => absurd hb.2.1 hR⟩

theorem exists_isUnitIn_not_isUnitIn_of_not_le {O R : Subalgebra vk.integer K} (hOξ : O ≤ ξ) (hl : IsLocalizationOf O R) (hR : ¬ R ≤ ξ) :
    ∃ b ∈ O, IsUnitIn R b ∧ ¬ IsUnitIn ξ b := by
  by_contra H
  push_neg at H
  apply hR
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl.2 x hx
  have hbξ := H b hb hbu
  rw [div_eq_mul_inv]
  exact ξ.mul_mem (hOξ ha) hbξ.2.2

theorem exists_residue_eq_mul_of_isUnitIn_residueImage (hρ : IsResidueMap ξ ρ) {O R : Subalgebra vk.integer K} (hRξ : R ≤ ξ) (hl : IsLocalizationOf O R) {m : K'}
    (hmu : IsUnitIn (residueImage ρ R) m) : ∃ t c : ξ, (t : K) ∈ O ∧ (c : K) ∈ O ∧ IsUnitIn R (t : K) ∧ ρ t = m * ρ c := by
  obtain ⟨r, hr, hre⟩ := mem_residueImage.1 hmu.2.2
  obtain ⟨c, hc, t, ht, htu, hrct⟩ := hl.2 r hr
  let t' : ξ := ⟨t, hRξ (hl.1 ht)⟩
  let c' : ξ := ⟨c, hRξ (hl.1 hc)⟩
  have e : r * t' = c' := Subtype.ext (by
    show (r : K) * t = c
    rw [hrct]; field_simp [htu.2.1])
  have e2 : ρ r * ρ t' = ρ c' := by rw [← map_mul, e]
  rw [hre] at e2
  refine ⟨t', c', ht, hc, htu, ?_⟩
  rw [← e2, ← mul_assoc, mul_inv_cancel₀ hmu.2.1, one_mul]

def colonIdeal {L : Type u} [Field L] [Algebra k L] (N : Subalgebra vk.integer L) (T : Set L) (y : L) : Ideal N where
  carrier := {n | (n : L) * y ∈ span N T}
  add_mem' {a b} ha hb := by
    show ((a : L) + b) * y ∈ span N T
    rw [add_mul]; exact (Submodule.span N T).add_mem ha hb
  zero_mem' := by
    show (0 : L) * y ∈ span N T
    rw [zero_mul]; exact (Submodule.span N T).zero_mem
  smul_mem' c x hx := by
    show ((c : L) * x) * y ∈ span N T
    rw [mul_assoc]; exact mul_mem_span c.2 hx

end

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties
