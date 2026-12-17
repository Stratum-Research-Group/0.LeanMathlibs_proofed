import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

theorem exists_sum_eq_of_closure_eq_top (hB : IsDiscreteAlgebraicBase g B) {K : Type u} [Field K] [Algebra g.Eb K] (F : Subfield K) (hE₀ : ∀ x ∈ B, algebraMap g.Eb K x ∈ F)
    (htop : Subfield.closure ((F : Set K) ∪ Set.range (algebraMap g.Eb K)) = ⊤) (x : K) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → F), x = ∑ i, algebraMap g.Eb K (c i) * F.subtype (f i) := by
  let φ : B →+* F := ((algebraMap g.Eb K).comp (algebraMap B g.Eb)).codRestrict F (fun x => hE₀ x x.2)
  have hint : Set.range (algebraMap g.Eb K) ⊆ (integralClosure F K : Set K) := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨P, hPm, hP⟩ := (hB.2.1 c).isIntegral
    refine ⟨P.map φ, hPm.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap F K).comp φ = (algebraMap g.Eb K).comp (algebraMap B g.Eb) :=
      RingHom.ext fun _ => rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hP, map_zero]
  set T : Subalgebra F K := Algebra.adjoin F (Set.range (algebraMap g.Eb K)) with hT
  have hTint : ∀ y ∈ T, IsIntegral F y := fun y hy => (Algebra.adjoin_le hint) hy
  let T' : Subfield K :=
    { T.toSubring with
      inv_mem' := fun y hy => T.inv_mem_of_algebraic (x := ⟨y, hy⟩) (hTint y hy).isAlgebraic }
  have hle : (⊤ : Subfield K) ≤ T' := by
    rw [← htop]
    refine Subfield.closure_le.mpr ?_
    rintro y (hy | hy)
    · exact T.algebraMap_mem (⟨y, hy⟩ : F)
    · exact Algebra.subset_adjoin hy
  have hx : x ∈ T := hle (Subfield.mem_top x)
  have h1 : x ∈ Subalgebra.toSubmodule T := hx
  rw [hT, Algebra.adjoin_eq_span] at h1
  have hcl : ∀ y ∈ Submonoid.closure (Set.range (algebraMap g.Eb K)),
      y ∈ Set.range (algebraMap g.Eb K) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact hy
    | one => exact ⟨1, map_one _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨c, rfl⟩ := ha
      obtain ⟨d, rfl⟩ := hb
      exact ⟨c * d, map_mul _ _ _⟩
  obtain ⟨n, f, gg, hsum⟩ := Submodule.mem_span_set'.mp h1
  choose c hc using fun i => hcl _ (gg i).2
  refine ⟨n, c, f, ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc, Algebra.smul_def, mul_comm]
  rfl

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
