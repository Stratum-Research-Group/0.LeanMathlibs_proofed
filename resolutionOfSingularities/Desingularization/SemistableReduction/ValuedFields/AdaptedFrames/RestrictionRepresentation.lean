import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.StabilizerBound
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

lemma substitution_comp {R : Type u} [CommRing R] {M : ℕ} (g g' : Matrix (Fin M) (Fin M) R) (G : MvPolynomial (Fin M) R) :
    substitution g (substitution g' G) = substitution (g' * g) G := by
  have : (substitution g).comp (substitution g') = substitution (g' * g) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, substitution, aeval_X, map_sum, map_mul, aeval_C, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [algebraMap_eq, map_mul]; ring
  exact congrArg (fun f => f G) this

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma hom_unique (ρ ρ' : Matrix (Fin U.M) (Fin U.M) (residue U.K'))
    (h : ∀ a, residueOfElement U (substitution ρ (X a)) = residueOfElement U (substitution ρ' (X a))) : ρ = ρ' := by
  refine Matrix.ext fun a b => ?_
  have h1 : ∑ l, C (ρ a l - ρ' a l) * X l ∈ U.I := by
    rw [mem_ideal_iff]
    have e : ∑ l, C (ρ a l - ρ' a l) * (X l : MvPolynomial (Fin U.M) (residue U.K')) =
        substitution ρ (X a) - substitution ρ' (X a) := by
      simp only [substitution, aeval_X, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [e, map_sub, h a, sub_self]
  have := congrFun (linearIndependent U _ h1) b
  exact sub_eq_zero.1 this

variable (A : GroupActionData U)

open Classical in
def representation (δ : U.AA ≃+* U.AA) : Matrix (Fin U.M) (Fin U.M) (residue U.K') :=
  if h : δ ∈ A.Γ then Classical.choose (smul_basis U (A.grp.iso δ h) (A.grp.base δ h) (A.grp.invariant δ h)) else 1

lemma hom_spec {δ : U.AA ≃+* U.AA} (h : δ ∈ A.Γ) : IsUpperTriangular (representation U A δ) ∧
    ∀ G, residueRingAction U δ (A.grp.iso δ h) (residueOfElement U G) = residueOfElement U (substitution (representation U A δ) G) := by
  rw [representation, dif_pos h]
  exact Classical.choose_spec (smul_basis U (A.grp.iso δ h) (A.grp.base δ h) (A.grp.invariant δ h))

lemma hom_mul {δ ε : U.AA ≃+* U.AA} (hδ : δ ∈ A.Γ) (hε : ε ∈ A.Γ) :
    representation U A (δ * ε) = representation U A ε * representation U A δ := by
  have hδε := A.Γ.mul_mem hδ hε
  apply hom_unique U
  intro a
  rw [← (hom_spec U A hδε).2, ← substitution_comp, ← (hom_spec U A hδ).2, ← (hom_spec U A hε).2]
  exact action_mul U _ _ _ _

lemma hom_one : representation U A 1 = 1 := by
  apply hom_unique U
  intro a
  rw [← (hom_spec U A A.Γ.one_mem).2, substitution_one]
  exact action_one U _

lemma action_trivial {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (h : representation U A θ = 1) (r : residueRing U) :
    residueRingAction U θ (A.grp.iso θ hθ) r = r := by
  obtain ⟨y, rfl⟩ := residue_surjective U r
  obtain ⟨Gb, hGb⟩ := residue_mem_range U y
  rw [← hGb, (hom_spec U A hθ).2, h, substitution_one]

lemma eq_one_of_hom_eq_one {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (h : representation U A θ = 1) : θ = 1 := by
  by_contra hne
  have h1 := free_residue U (A.grp.iso θ hθ) (A.grp.free θ hθ hne)
  have h2 : Set.range (fun r : residueRing U => residueRingAction U θ (A.grp.iso θ hθ) r - r) = {0} := by
    ext r; simp [action_trivial U A hθ h]
  rw [h2, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h1
  exact one_ne_zero h1

lemma hom_injective {δ ε : U.AA ≃+* U.AA} (hδ : δ ∈ A.Γ) (hε : ε ∈ A.Γ) (h : representation U A δ = representation U A ε) : δ = ε := by
  have hε' := A.Γ.inv_mem hε
  have : representation U A (δ * ε⁻¹) = 1 := by
    rw [hom_mul U A hδ hε', h, ← hom_mul U A hε hε', mul_inv_cancel, hom_one]
  have := eq_one_of_hom_eq_one U A (A.Γ.mul_mem hδ hε') this
  exact mul_inv_eq_one.1 this

def representationRestriction : A.Γ →* GL (Fin U.M) (residue U.K') where
  toFun δ := ⟨representation U A (δ⁻¹ : A.Γ), representation U A δ, by
      rw [Subgroup.coe_inv, ← hom_mul U A δ.2 (A.Γ.inv_mem δ.2), mul_inv_cancel, hom_one],
    by rw [Subgroup.coe_inv, ← hom_mul U A (A.Γ.inv_mem δ.2) δ.2, inv_mul_cancel, hom_one]⟩
  map_one' := by ext1; simp [hom_one]
  map_mul' δ ε := by
    ext1
    simp only [Units.val_mul, mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv]
    exact hom_mul U A (A.Γ.inv_mem ε.2) (A.Γ.inv_mem δ.2)

lemma restrictHom_apply (δ : A.Γ) : Units.val (representationRestriction U A δ) = representation U A (δ⁻¹ : A.Γ) := rfl

lemma restrictHom_injective : Function.Injective (representationRestriction U A) := by
  intro δ ε h
  have h1 := congrArg (fun g : GL (Fin U.M) (residue U.K') => Units.val g) h
  simp only [restrictHom_apply] at h1
  have := hom_injective U A (A.Γ.inv_mem δ.2) (A.Γ.inv_mem ε.2) h1
  exact Subtype.ext (inv_injective this)

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
