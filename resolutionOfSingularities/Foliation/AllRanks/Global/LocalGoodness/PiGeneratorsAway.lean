import Foliation.AllRanks.Global.LocalGoodness.GoodStarCongruence
import Foliation.AllRanks.Global.LocalGoodness.ListPullback

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem exists_dominated_of_isFrameOpen [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V) :
    ∀ R ∈ V, ∃ R₀ ∈ X, Dominates R R₀ := by
  intro R hR
  obtain ⟨WV, -, hVWV, hdom⟩ := exists_ambientVariety_of_isFrameOpen ff hV
  obtain ⟨R₂, hR₂, hd2⟩ := hdom R (hVWV.1 hR)
  obtain ⟨J0, -, -, hWeq, -⟩ := ff.isNormalizedBlowupModel
  rw [hWeq] at hR₂
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd0⟩ := hR₂
  exact ⟨R₀, hR₀, dominates_trans hd2 hd0⟩

theorem piGens_coherent [Desingularization.PerfectBaseField k] (hS : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K}
    (hV : ff.IsFrameOpen V) {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) :
    ∃ S : Set K, S ⊆ A ∧ ∀ R ∈ spec A, pullback X π R = spanIn R S := by
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hOver : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (spec A) X := fun R hR => exists_dominated_of_isFrameOpen ff hV R (hAV hR)
  obtain ⟨S, -, hSA, -, hSgen⟩ :=
    ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_idl hX (isOpenIn_spec_self hA) hOver hπ).1 A hA subset_rfl
  exact ⟨S, hSA, hSgen⟩

theorem piGeneratorsAwaySpan (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) : PiGeneratorsAwaySpan K F X π := by
  intro hS ff V La A h hL hAh f hfA hf0 C hC
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨S, hSA, hSgen⟩ := piGens_coherent hS ff hL.1 hAh.1 hAh.2.1
  have hAle : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hspec := spec_away_le hAh.1 hfA hf0

  have hSpi : ∀ s ∈ S, ((s : K) : E) ∈ piGens K X π A := fun s hs =>
    ⟨s, hSA hs, fun R hR => by rw [hSgen R hR]; exact Submodule.subset_span hs, rfl⟩
  apply Set.Subset.antisymm
  · show ((Submodule.span C (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) : Submodule C E) : Set E) ⊆
      (Submodule.span C (piGens K X π A) : Set E)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro x ⟨g, hg, hgR, rfl⟩
    have hgS : g ∈ spanIn (Desingularization.SemistableReduction.BirationalAlgebra.away A f) S :=
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).span_local.2 fun R hR => by rw [← hSgen R (hspec hR)]; exact hgR R hR
    have hgS' : g ∈ Submodule.span (Desingularization.SemistableReduction.BirationalAlgebra.away A f) S := hgS
    refine Submodule.span_induction (p := fun y _ => ((y : K) : E) ∈ (Submodule.span C (piGens K X π A) : Set E))
      (fun y hy => Submodule.subset_span (hSpi y hy)) ?_ ?_ ?_ hgS'
    · simp
    · intro y z _ _ hy hz
      have := (Submodule.span C (piGens K X π A)).add_mem hy hz
      simpa using this
    · intro a y _ hy
      have haC : ((a : K) : E) ∈ C := hC ⟨(a : K), a.2, rfl⟩
      have := (Submodule.span C (piGens K X π A)).smul_mem (⟨((a : K) : E), haC⟩ : C) hy
      rw [Subalgebra.smul_def] at this ⊢
      simpa using this
  · show ((Submodule.span C (piGens K X π A) : Submodule C E) : Set E) ⊆
      (Submodule.span C (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f)) : Set E)
    apply Submodule.span_mono
    rintro x ⟨g, hg, hgR, rfl⟩
    exact ⟨g, hAle hg, fun R hR => hgR R (hspec hR), rfl⟩

end Foliation.AllRanks.Global.LocalGoodness
