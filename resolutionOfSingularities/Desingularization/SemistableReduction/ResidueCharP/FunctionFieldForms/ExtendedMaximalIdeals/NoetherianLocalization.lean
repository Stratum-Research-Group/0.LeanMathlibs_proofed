import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem exists_finite_span_eq_of_isNoetherianRing {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (hN : IsNoetherianRing (L.restrictSubalgebra A)) (I : Set K) (hIA : I ⊆ A) (hI : IsIdealDefinedOverForm L A I) :
    ∃ T : Set K, T.Finite ∧ T ⊆ I ∧ I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
  classical
  have := hN
  have hdn := span_restrictSubalgebra_restrictSet_eq L A I hI
  have hmem : ∀ y ∈ Ideal.span {y : L.restrictSubalgebra A | (y : L.FormField) ∈ L.restrictSet I}, (y : L.FormField) ∈ L.restrictSet I := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => show L.incl 0 ∈ I; rw [map_zero]; exact zero_mem_of_isIdealDefinedOverForm hI
    | add x y _ _ hx hy => show L.incl ((x : L.FormField) + y) ∈ I; rw [map_add]; exact add_mem_of_isIdealDefinedOverForm hI hx hy
    | smul r x _ hx => show L.incl ((r : L.FormField) * x) ∈ I; rw [map_mul]; exact mul_mem_of_isIdealDefinedOverForm hI r.2 hx
  obtain ⟨t, ht⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance (Ideal.span {y : L.restrictSubalgebra A | (y : L.FormField) ∈ L.restrictSet I})
  have htI : ∀ y ∈ t, L.incl (y : L.FormField) ∈ I := fun y hy => hmem y (ht ▸ Ideal.subset_span (Finset.mem_coe.mpr hy))
  refine ⟨(fun y : L.restrictSubalgebra A => L.incl (y : L.FormField)) '' (t : Set (L.restrictSubalgebra A)), t.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact htI y hy
  · apply Set.Subset.antisymm
    · intro x hx
      have hx' := (mem_iff_mem_span_of_isIdealDefinedOverForm hI x).mp hx
      refine Submodule.span_le.mpr ?_ hx'
      rintro _ ⟨y, hy, rfl⟩
      have hyA : y ∈ L.restrictSubalgebra A := hIA hy
      have hyJ : (⟨y, hyA⟩ : L.restrictSubalgebra A) ∈ Ideal.span (t : Set (L.restrictSubalgebra A)) := by
        rw [ht]; exact Ideal.subset_span hy
      have key : ∀ w ∈ Ideal.span (t : Set (L.restrictSubalgebra A)), L.incl (w : L.FormField) ∈
          Submodule.span A ((fun y : L.restrictSubalgebra A => L.incl (y : L.FormField)) '' (t : Set (L.restrictSubalgebra A))) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
        | zero => show L.incl 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => show L.incl ((x : L.FormField) + y) ∈ _; rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx =>
          show L.incl ((r : L.FormField) * x) ∈ _
          rw [map_mul]
          exact Submodule.smul_mem _ (L.restrictSubalgebraHom A r) hx
      exact key _ hyJ
    · intro x hx
      have hx' : x ∈ Submodule.span A ((fun y : L.restrictSubalgebra A => L.incl (y : L.FormField)) '' (t : Set (L.restrictSubalgebra A))) := hx
      refine mem_of_mem_span_of_subset_closed A I _ (zero_mem_of_isIdealDefinedOverForm hI) (fun a ha b hb => add_mem_of_isIdealDefinedOverForm hI ha hb) (fun r hr a ha => mul_mem_of_isIdealDefinedOverForm hI hr ha) ?_ x hx'
      rintro _ ⟨y, hy, rfl⟩; exact htI y hy

theorem isNoetherianRing_localizationAt {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field Ks] [Algebra k Ks] (S : Subalgebra vk.integer Ks) (q : Ideal S)
    (hq : q.IsPrime) (hN : IsNoetherianRing S) : IsNoetherianRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt S q) := by
  have hle : S ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt S q := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let _ : Algebra S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt S q) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hL : IsLocalization q.primeCompl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt S q) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationAtPrime_localizationAt hq hle
  exact IsLocalization.isNoetherianRing q.primeCompl _ hN

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem fg_inf_and_fg_colon_span_of_isNoetherianRing (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hN : IsNoetherianRing (L.restrictSubalgebra R))
    (hops : ∀ I J : Set K, I ⊆ R → J ⊆ R → IsIdealDefinedOverForm L R I → IsIdealDefinedOverForm L R J →
      IsIdealDefinedOverForm L R (I ∩ J) ∧ ((∃ s : Finset L.FormField, J = L.extendIdeal R (s : Set L.FormField)) → IsIdealDefinedOverForm L R (colon R I J)))
    (S T : Finset R) (hS : ∀ x ∈ S, ∃ y : L.FormField, L.incl y = (x : K)) (hT : ∀ x ∈ T, ∃ y : L.FormField, L.incl y = (x : K)) :
    (Ideal.span (S : Set R) ⊓ Ideal.span (T : Set R)).FG ∧ ((Ideal.span (S : Set R)).colon (Ideal.span (T : Set R))).FG := by
  obtain ⟨s, hs⟩ := exists_idealImage_span_eq_extendIdeal L R S hS
  obtain ⟨t, ht⟩ := exists_idealImage_span_eq_extendIdeal L R T hT
  have hI := isIdealDefinedOverForm_extendIdeal L R (s : Set L.FormField)
  have hJ := isIdealDefinedOverForm_extendIdeal L R (t : Set L.FormField)
  rw [← hs] at hI
  rw [← ht] at hJ
  obtain ⟨h1, h2⟩ := hops _ _ (idealImage_subset _ _) (idealImage_subset _ _) hI hJ
  have h2 := h2 ⟨t, ht⟩
  rw [← idealImage_inf] at h1
  rw [← idealImage_colon] at h2
  constructor
  · obtain ⟨T', hf, hsub, heq⟩ := exists_finite_span_eq_of_isNoetherianRing L R hN _ (idealImage_subset _ _) h1
    exact fg_of_idealImage_eq_span R _ T' hf (hsub.trans (idealImage_subset _ _)) heq
  · obtain ⟨T', hf, hsub, heq⟩ := exists_finite_span_eq_of_isNoetherianRing L R hN _ (idealImage_subset _ _) h2
    exact fg_of_idealImage_eq_span R _ T' hf (hsub.trans (idealImage_subset _ _)) heq

end
end Desingularization.SemistableReduction.LevelIdeals
