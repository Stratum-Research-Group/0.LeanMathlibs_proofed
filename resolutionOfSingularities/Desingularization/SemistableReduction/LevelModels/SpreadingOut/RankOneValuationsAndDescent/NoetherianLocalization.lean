import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealAsSet
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

theorem exists_finite_span_eq_of_isNoetherianRing_comapSubalgebra {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (hN : IsNoetherianRing (L.comapSubalgebra A)) (I : Set K) (hIA : I ⊆ A) (hI : IsIdealDefinedOver L A I) :
    ∃ T : Set K, T.Finite ∧ T ⊆ I ∧ I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := by
  classical
  have := hN
  have hdn := spanIn_comapSet_eq_of_isIdealDefinedOver L A I hI
  have hmem : ∀ y ∈ Ideal.span {y : L.comapSubalgebra A | (y : L.formField) ∈ L.comapSet I}, (y : L.formField) ∈ L.comapSet I := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => show L.incl 0 ∈ I; rw [map_zero]; exact zero_mem_of_isIdealDefinedOver hI
    | add x y _ _ hx hy => show L.incl ((x : L.formField) + y) ∈ I; rw [map_add]; exact add_mem_of_isIdealDefinedOver hI hx hy
    | smul r x _ hx => show L.incl ((r : L.formField) * x) ∈ I; rw [map_mul]; exact mul_mem_of_isIdealDefinedOver hI r.2 hx
  obtain ⟨t, ht⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance (Ideal.span {y : L.comapSubalgebra A | (y : L.formField) ∈ L.comapSet I})
  have htI : ∀ y ∈ t, L.incl (y : L.formField) ∈ I := fun y hy => hmem y (ht ▸ Ideal.subset_span (Finset.mem_coe.mpr hy))
  refine ⟨(fun y : L.comapSubalgebra A => L.incl (y : L.formField)) '' (t : Set (L.comapSubalgebra A)), t.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact htI y hy
  · apply Set.Subset.antisymm
    · intro x hx
      have hx' := (mem_iff_mem_span_comapSet_of_isIdealDefinedOver hI x).mp hx
      refine Submodule.span_le.mpr ?_ hx'
      rintro _ ⟨y, hy, rfl⟩
      have hyA : y ∈ L.comapSubalgebra A := hIA hy
      have hyJ : (⟨y, hyA⟩ : L.comapSubalgebra A) ∈ Ideal.span (t : Set (L.comapSubalgebra A)) := by
        rw [ht]; exact Ideal.subset_span hy
      have key : ∀ w ∈ Ideal.span (t : Set (L.comapSubalgebra A)), L.incl (w : L.formField) ∈
          Submodule.span A ((fun y : L.comapSubalgebra A => L.incl (y : L.formField)) '' (t : Set (L.comapSubalgebra A))) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
        | zero => show L.incl 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => show L.incl ((x : L.formField) + y) ∈ _; rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx =>
          show L.incl ((r : L.formField) * x) ∈ _
          rw [map_mul]
          exact Submodule.smul_mem _ (L.comapSubalgebraHom A r) hx
      exact key _ hyJ
    · intro x hx
      have hx' : x ∈ Submodule.span A ((fun y : L.comapSubalgebra A => L.incl (y : L.formField)) '' (t : Set (L.comapSubalgebra A))) := hx
      refine mem_of_mem_span_of_subset A I _ (zero_mem_of_isIdealDefinedOver hI) (fun a ha b hb => add_mem_of_isIdealDefinedOver hI ha hb) (fun r hr a ha => mul_mem_of_isIdealDefinedOver hI hr ha) ?_ x hx'
      rintro _ ⟨y, hy, rfl⟩; exact htI y hy

theorem isNoetherianRing_localizationAt {kk Ks : Type u} [Field kk] [Field Ks] [Algebra kk Ks] (S : Subalgebra kk Ks) (q : Ideal S)
    (hq : q.IsPrime) (hN : IsNoetherianRing S) : IsNoetherianRing (Desingularization.LogRegularModels.localizationAt S q) := by
  have hle : S ≤ Desingularization.LogRegularModels.localizationAt S q := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let _ : Algebra S (Desingularization.LogRegularModels.localizationAt S q) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hL : IsLocalization q.primeCompl (Desingularization.LogRegularModels.localizationAt S q) := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationAtPrime_localizationAt hq hle
  exact IsLocalization.isNoetherianRing q.primeCompl _ hN

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem fg_inf_span_and_fg_colon_span (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hN : IsNoetherianRing (L.comapSubalgebra R))
    (hops : ∀ I J : Set K, I ⊆ R → J ⊆ R → IsIdealDefinedOver L R I → IsIdealDefinedOver L R J →
      IsIdealDefinedOver L R (I ∩ J) ∧ ((∃ s : Finset L.formField, J = L.spanImage R (s : Set L.formField)) → IsIdealDefinedOver L R (colonIn R I J)))
    (S T : Finset R) (hS : ∀ x ∈ S, ∃ y : L.formField, L.incl y = (x : K)) (hT : ∀ x ∈ T, ∃ y : L.formField, L.incl y = (x : K)) :
    (Ideal.span (S : Set R) ⊓ Ideal.span (T : Set R)).FG ∧ ((Ideal.span (S : Set R)).colon (Ideal.span (T : Set R))).FG := by
  obtain ⟨s, hs⟩ := exists_idealAsSet_span_eq_spanImage L R S hS
  obtain ⟨t, ht⟩ := exists_idealAsSet_span_eq_spanImage L R T hT
  have hI := spanImage_isIdealDefinedOver L R (s : Set L.formField)
  have hJ := spanImage_isIdealDefinedOver L R (t : Set L.formField)
  rw [← hs] at hI
  rw [← ht] at hJ
  obtain ⟨h1, h2⟩ := hops _ _ (idealAsSet_subset _ _) (idealAsSet_subset _ _) hI hJ
  have h2 := h2 ⟨t, ht⟩
  rw [← idealAsSet_inf] at h1
  rw [← idealAsSet_colon] at h2
  constructor
  · obtain ⟨T', hf, hsub, heq⟩ := exists_finite_span_eq_of_isNoetherianRing_comapSubalgebra L R hN _ (idealAsSet_subset _ _) h1
    exact fg_of_idealAsSet_eq_span R _ T' hf (hsub.trans (idealAsSet_subset _ _)) heq
  · obtain ⟨T', hf, hsub, heq⟩ := exists_finite_span_eq_of_isNoetherianRing_comapSubalgebra L R hN _ (idealAsSet_subset _ _) h2
    exact fg_of_idealAsSet_eq_span R _ T' hf (hsub.trans (idealAsSet_subset _ _)) heq

end
end Desingularization.SemistableReduction.LevelSubrings
