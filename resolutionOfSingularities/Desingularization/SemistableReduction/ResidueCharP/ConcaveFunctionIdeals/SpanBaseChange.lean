import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelDescentHypotheses
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NonunitsInclusion
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ExtendedMaximalIdeal
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.mem_span_baseChangeSubalgebra_of_mem_span (hK : QuotientPowUniformizerEqForm.{u}) (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R) (G : Set K)
    (hG : G ⊆ L.baseChangeSubalgebra (L.restrictSubalgebra R)) (hpiG : algebraMap g.Eb K L.ϖ ∈ G) {z : K} (hz : z ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R))
    (hzR : z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G) : z ∈ Submodule.span (L.baseChangeSubalgebra (L.restrictSubalgebra R)) G := by
  have hK := hK kk g K L R hV hP 1
  have hle : ∀ x ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R), x ∈ R := fun x hx => by rw [hP]; exact le_localizationAt _ _ hx
  have hsub : ∀ w ∈ Submodule.span R G, w ∈ R := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem x hx => exact hle x (hG hx)
    | zero => exact R.zero_mem
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx
  have hmulS : ∀ t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ 1)}, ∀ s ∈ R,
      s * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ 1)} := fun t ht s hs => by
    have h1 := Submodule.smul_mem (Submodule.span R {algebraMap g.Eb K (L.ϖ ^ 1)}) (⟨s, hs⟩ : R) ht
    rwa [Subalgebra.smul_def] at h1
  have main : ∀ w ∈ Submodule.span R G, ∃ y ∈ Submodule.span (L.baseChangeSubalgebra (L.restrictSubalgebra R)) G,
      w - y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ 1)} := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact ⟨x, Submodule.subset_span hx, by rw [sub_self]; exact Submodule.zero_mem _⟩
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [sub_self]; exact Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      refine ⟨a + b, Submodule.add_mem _ ha hb, ?_⟩
      rw [show x + y - (a + b) = (x - a) + (y - b) by ring]
      exact Submodule.add_mem _ ha' hb'
    | smul r x hxs hx =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨yr, hyr, hr'⟩ := hK.1 r r.2
      refine ⟨yr * a, ?_, ?_⟩
      · have h1 := Submodule.smul_mem _ (⟨yr, hyr⟩ : L.baseChangeSubalgebra (L.restrictSubalgebra R)) ha
        rwa [Subalgebra.smul_def] at h1
      · change (r : K) * x - yr * a ∈ _
        rw [show (r : K) * x - yr * a = x * (r - yr) + yr * (x - a) by ring]
        exact Submodule.add_mem _ (hmulS _ hr' _ (hsub x hxs)) (hmulS _ ha' _ (hle _ hyr))
  have hspA : ∀ y ∈ Submodule.span (L.baseChangeSubalgebra (L.restrictSubalgebra R)) G, y ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx => exact hG hx
    | zero => exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def]; exact Subalgebra.mul_mem _ a.2 hx
  obtain ⟨y, hy, hzy⟩ := main z hzR
  have h2 := hK.2 (z - y) (Subalgebra.sub_mem _ hz (hspA y hy)) hzy
  have h3 : z - y ∈ Submodule.span (L.baseChangeSubalgebra (L.restrictSubalgebra R)) G :=
    Submodule.span_mono (Set.singleton_subset_iff.2 (by rw [pow_one]; exact hpiG)) h2
  rw [show z = (z - y) + y by ring]
  exact Submodule.add_mem _ h3 hy

theorem mem_of_mem_span_image_inclusion (h : LevelDescentHypotheses.{u}) (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (I' : Set L.FormField)
    (hIS : I' ⊆ L.restrictSubalgebra R) (hI0 : (0 : L.FormField) ∈ I') (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I')
    (hImul : ∀ s ∈ L.restrictSubalgebra R, ∀ i ∈ I', s * i ∈ I') (hpi : L.uniformizerForm ∈ I') {x : L.FormField} (hx : x ∈ L.restrictSubalgebra R)
    (hh : L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' I' ∪ {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c})) :
    x ∈ I' :=
  mem_of_inclusion_mem_span_union_smallConstants L hI (fun _ hc => algebraMap_mem_nonunitsIn_of_isVertical_of_valuation_lt_one R hV hc) h.split h.ld hP I' hIS hI0 hIadd hImul hpi hx hh

end
end Desingularization.SemistableReduction.LevelIdeals
