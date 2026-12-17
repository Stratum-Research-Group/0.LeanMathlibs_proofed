import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoeffwiseDerivation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries Finset
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianFailureLocusIsStable
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem residue_eq_zero_iff_mem_nonunitsIn (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} [IsLocalRing R] (y : R) :
    IsLocalRing.residue R y = 0 ↔ (y : K) ∈ nonunitsIn R := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
  exact ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩

theorem exists_mul_mem_of_mem_localizationAt {R : Subalgebra vk.integer K} (P : Ideal R) [hP : P.IsPrime] :
    ∀ x ∈ localizationAt R P, ∃ s : R, s ∉ P ∧ (s : K) * x ∈ R := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨1, P.ne_top_iff_one.1 hP.ne_top, by simpa using hx⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
      rw [mul_inv_cancel₀ hb0]; exact R.one_mem
  | algebraMap r => exact ⟨1, P.ne_top_iff_one.1 hP.ne_top, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨s', hs', hsy⟩ := hy
    refine ⟨s * s', fun h => (hP.mem_or_mem h).elim hs hs', ?_⟩
    have : ((s * s' : R) : K) * (x + y) = (s' : K) * ((s : K) * x) + (s : K) * ((s' : K) * y) := by
      push_cast; ring
    rw [this]; exact R.add_mem (R.mul_mem s'.2 hsx) (R.mul_mem s.2 hsy)
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨s', hs', hsy⟩ := hy
    refine ⟨s * s', fun h => (hP.mem_or_mem h).elim hs hs', ?_⟩
    have : ((s * s' : R) : K) * (x * y) = ((s : K) * x) * ((s' : K) * y) := by push_cast; ring
    rw [this]; exact R.mul_mem hsx hsy

theorem mem_iff_not_isUnitIn_localizationAt {R : Subalgebra vk.integer K} (P : Ideal R) [hP : P.IsPrime] (a : R) :
    a ∈ P ↔ ¬ IsUnitIn (localizationAt R P) a := by
  constructor
  · rintro ha ⟨-, ha0, hinv⟩
    obtain ⟨s, hs, hsx⟩ := exists_mul_mem_of_mem_localizationAt P _ hinv
    apply hs
    have : s = a * ⟨_, hsx⟩ := by
      apply Subtype.ext
      change (s : K) = (a : K) * ((s : K) * (a : K)⁻¹)
      field_simp
    rw [this]; exact P.mul_mem_right _ ha
  · intro h
    by_contra ha
    apply h
    have ha0 : (a : K) ≠ 0 := fun h0 => ha (by rw [show a = 0 from Subtype.ext h0]; exact P.zero_mem)
    exact ⟨Algebra.subset_adjoin (Or.inl a.2), ha0, Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)⟩


end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianFailureLocusIsStable

namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianFailureLocusIsStable
universe u

theorem jacobianFailureLocusIsStable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) : JacobianFailureLocusIsStable vk := by
  classical
  intro K _ _ R I c n t D p f hloc _ hC hIdealMemConj _ hp hIst hnJ hf hfR₁
  have hIR' : I ⊆ R := fun x hx => (hIdealMemConj hx).1
  have h1 : jacobianMinors I c D ⊆ nonunitsIn R := jacobianMinors_subset_nonunitsIn hC.2.1 hIR' hnJ
  let Mod : Submodule R K := Submodule.span R (jacobianMinors I c D ∪ I)
  have hMod : ∀ x ∈ Mod, x ∈ nonunitsIn R := span_subset_nonunitsIn hB hloc (Set.union_subset h1 hIdealMemConj)
  let T : Submodule R K := Submodule.span R (nonunitsIn R)
  have hT : ∀ x, x ∈ T ↔ x ∈ nonunitsIn R := fun x => by
    rw [← SetLike.mem_coe]; change x ∈ span R (nonunitsIn R) ↔ _; rw [hB.nonU_add hloc]
  have hstab : ∀ x ∈ Mod, HasCoeffsIn (T : Set K) (p.τ x) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · intro d
        exact (hT _).2 (span_subset_nonunitsIn hB hloc h1 (jacobianMinors_hasCoeffsIn_span p hC hp hIst x hx d))
      · intro d; exact (hT _).2 (hIdealMemConj (hIst x hx d))
    | zero => intro d; rw [map_zero, map_zero]; exact T.zero_mem
    | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact T.add_mem (hx d) (hy d)
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      exact hasCoeffsIn_submodule_mul (hp a a.2) hx
  let Jid : Ideal R := Mod.comap (Algebra.linearMap R K)
  have hrad : (⟨f, hf⟩ : R) ∈ Jid.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hJP, hP⟩
    let R₁ := localizationAt R P
    have hR₁ : R₁ ∈ spec R := ⟨P, hP, rfl⟩
    have hRR₁ : R ≤ R₁ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hloc₁ : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁).1
    have hsub : ∀ x ∈ jacobianMinors I c D ∪ I, x ∈ nonunitsIn R₁ := by
      intro x hx
      have hxR : x ∈ R := (hMod x (Submodule.subset_span hx)).1
      have hxP : (⟨x, hxR⟩ : R) ∈ P := hJP (show x ∈ Mod from Submodule.subset_span hx)
      exact ⟨hRR₁ hxR, (mem_iff_not_isUnitIn_localizationAt P _).1 hxP⟩
    have hnot := not_jacobianCriterion_span hB hC hloc₁ hRR₁ (fun x hx => hsub x (Or.inl hx)) (fun x hx => hsub x (Or.inr hx))
    have hfN := hfR₁ R₁ hR₁ (fun x hx => hsub x (Or.inr hx)) hnot
    exact (mem_iff_not_isUnitIn_localizationAt P ⟨f, hf⟩).2 hfN.2
  obtain ⟨N, hN⟩ := hrad
  have hfN : f ^ N ∈ Mod := by simpa [Jid] using hN
  have hτN : HasCoeffsIn (T : Set K) (p.τ f ^ N) := by rw [← map_pow]; exact hstab _ hfN
  have : IsLocalRing R := (hB.loc_iff).1 hloc
  let F' : MvPowerSeries (Fin p.N) R := fun d => (⟨coeff d (p.τ f), hp f hf d⟩ : R)
  have hF' : MvPowerSeries.map R.val.toRingHom F' = p.τ f := by
    ext d; rw [coeff_map]; rfl
  have hzero : (MvPowerSeries.map (IsLocalRing.residue R) F') ^ N = 0 := by
    rw [← map_pow]
    ext d
    rw [coeff_map, map_zero, residue_eq_zero_iff_mem_nonunitsIn hB, ← hT]
    have := hτN d
    rw [← hF', ← map_pow, coeff_map] at this
    exact this
  have h0 := eq_zero_of_pow_eq_zero hzero
  intro d
  have := congrArg (coeff d) h0
  rw [coeff_map, map_zero, residue_eq_zero_iff_mem_nonunitsIn hB] at this
  exact this

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
