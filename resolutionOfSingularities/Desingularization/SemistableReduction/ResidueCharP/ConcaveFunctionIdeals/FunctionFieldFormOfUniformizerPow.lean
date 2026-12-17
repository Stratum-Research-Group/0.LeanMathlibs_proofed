import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.DiscreteSubfieldUniformizer
import Desingularization.SemistableReduction.LevelModels.RationalCones.LinearDependenceDescent
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.PolyhedralComplexOfStrata
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata

theorem exists_functionFieldForm_of_uniformizer_pow_eq {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L₂ : FunctionFieldForm g K)
    (L₀ : DiscreteSubfield g) (c : ℕ) (hc : 1 ≤ c) (hpow : L₀.ϖ ^ c = L₂.ϖ)
    (hE : L₀.E = L₂.E ⊔ Subfield.closure {L₀.ϖ}) :
    ∃ L : FunctionFieldForm g K, L.toDiscreteSubfieldOver = L₀ ∧ L₂ ≤ L ∧
      ∀ x : K, x ∈ Set.range L.incl ↔ ∃ (m : ℕ) (a : Fin m → g.Eb) (f : Fin m → K),
        (∀ t, a t ∈ L₀.E) ∧ (∀ t, f t ∈ Set.range L₂.incl) ∧ x = ∑ t, algebraMap g.Eb K (a t) * f t := by
  classical
  let F₂ : Subfield K := L₂.incl.fieldRange
  let ϖK : K := algebraMap g.Eb K L₀.ϖ
  let S : IntermediateField F₂ K := IntermediateField.adjoin F₂ {ϖK}
  have hF₂ : ∀ z : L₂.FormField, L₂.incl z ∈ F₂ := fun z => RingHom.mem_fieldRange.2 ⟨z, rfl⟩
  have hF₂S : ∀ x ∈ F₂, x ∈ S := fun x hx => S.algebraMap_mem ⟨x, hx⟩
  have hϖS : ϖK ∈ S := IntermediateField.mem_adjoin_simple_self F₂ ϖK
  have hbase₂ : ∀ x ∈ L₂.E, algebraMap g.Eb K x ∈ F₂ := by
    intro x hx
    exact L₂.compat ⟨x, hx⟩ ▸ hF₂ _
  have hE₂ : L₂.E ≤ L₀.E := by rw [hE]; exact le_sup_left
  have hrep : ∀ x ∈ S, ∃ a : ℕ → K, (∀ j, a j ∈ F₂) ∧ x = ∑ j ∈ Finset.range c, a j * ϖK ^ j := by
    intro x hx
    obtain ⟨a, ha⟩ := exists_eq_sum_pow_of_mem_adjoin (F := F₂) ϖK c (by omega)
      ⟨algebraMap g.Eb K L₂.ϖ, hbase₂ _ L₂.mem⟩ (by
        change algebraMap g.Eb K L₀.ϖ ^ c = algebraMap g.Eb K L₂.ϖ
        rw [← map_pow, hpow]) x hx
    exact ⟨fun j => (a j : K), fun j => (a j).2, ha⟩
  have hbase : ∀ x ∈ L₀.E, algebraMap g.Eb K x ∈ S := by
    intro x hx
    rw [hE] at hx
    obtain ⟨a, ha, rfl⟩ := exists_eq_sum_range_mul_pow_of_mem_sup_closure L₂.E L₀.ϖ c (by omega) (by rw [hpow]; exact L₂.mem) x hx
    rw [map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_mul, map_pow]
    exact S.mul_mem (hF₂S _ (hbase₂ _ (ha j))) (pow_mem hϖS j)
  let φ : L₀.E →+* S := ((algebraMap g.Eb K).comp L₀.E.subtype).codRestrict S fun a => hbase _ a.2
  let algS : Algebra L₀.E S := φ.toAlgebra
  let E₂' : IntermediateField g.E₀ g.Eb := L₂.E.toIntermediateField fun x => L₂.le x.2
  let E' : IntermediateField g.E₀ g.Eb := L₀.E.toIntermediateField fun x => L₀.le x.2
  have hLD₂ : LinearDependenceDescends E₂' (F₂ : Set K) := by
    intro n f cc hf hrel hne
    choose f₂ hf₂ using fun i => RingHom.mem_fieldRange.1 (hf i)
    obtain ⟨e, he1, he2, he3⟩ := L₂.ld n f₂ cc (by simpa [hf₂] using hrel) hne
    exact ⟨e, he1, he2, by simpa [hf₂] using he3⟩
  have hLD : LinearDependenceDescends E' (S : Set K) := hLD₂.of_eq_sum_mul_pow F₂ L₀.ϖ c hE₂ L₀.mem hbase₂ hrep
  let ι : L₂.FormField →+* S :=
    { toFun := fun z => ⟨L₂.incl z, hF₂S _ (hF₂ z)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  have hfg : ∃ s : Finset S, IntermediateField.adjoin L₀.E (s : Set S) = ⊤ := by
    obtain ⟨s₂, hs₂⟩ := L₂.fg
    refine ⟨insert ⟨ϖK, hϖS⟩ (s₂.image ι), top_le_iff.1 fun y _ => ?_⟩
    have hι : ∀ z : L₂.FormField, ι z ∈ IntermediateField.adjoin L₀.E
        ((insert ⟨ϖK, hϖS⟩ (s₂.image ι) : Finset S) : Set S) := by
      intro z
      have hz : z ∈ IntermediateField.adjoin L₂.E (s₂ : Set L₂.FormField) := by rw [hs₂]; trivial
      let T : IntermediateField L₂.E L₂.FormField :=
        ((IntermediateField.adjoin L₀.E ((insert ⟨ϖK, hϖS⟩ (s₂.image ι) : Finset S) : Set S)).toSubfield.comap
          ι).toIntermediateField fun x => by
            have e : ι (algebraMap L₂.E L₂.FormField x) = algebraMap L₀.E S ⟨x.1, hE₂ x.2⟩ := Subtype.ext (L₂.compat x)
            change ι (algebraMap L₂.E L₂.FormField x) ∈ IntermediateField.adjoin L₀.E _
            rw [e]
            exact IntermediateField.algebraMap_mem _ _
      have hT : IntermediateField.adjoin L₂.E (s₂ : Set L₂.FormField) ≤ T := by
        rw [IntermediateField.adjoin_le_iff]
        intro w hw
        change ι w ∈ IntermediateField.adjoin L₀.E _
        refine IntermediateField.subset_adjoin L₀.E _ ?_
        simp only [Finset.coe_insert, Finset.coe_image]
        exact Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩
      exact hT hz
    obtain ⟨a, ha, hy⟩ := hrep y y.2
    choose z hz using fun j => RingHom.mem_fieldRange.1 (ha j)
    have hy' : y = ∑ j ∈ Finset.range c, ι (z j) * (⟨ϖK, hϖS⟩ : S) ^ j := by
      apply Subtype.ext
      rw [hy]
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      exact Finset.sum_congr rfl fun j _ => by rw [← hz j]; rfl
    rw [hy']
    refine sum_mem fun j _ => mul_mem (hι _) (pow_mem (IntermediateField.subset_adjoin L₀.E _ ?_) j)
    simp
  refine ⟨{ toDiscreteSubfieldOver := L₀
            FormField := S
            instFieldFormField := inferInstance
            instAlgebraSubfieldFormField := algS
            incl := algebraMap S K
            compat := fun _ => rfl
            fg := hfg
            ld := fun n f cc hrel hne => hLD n (fun i => (f i : K)) cc (fun i => (f i).2) hrel hne
            gen := ?_ }, rfl, ⟨hE₂, ?_⟩, ?_⟩
  · intro x
    obtain ⟨n, cc, f, hx⟩ := L₂.gen x
    exact ⟨n, cc, fun i => ⟨L₂.incl (f i), hF₂S _ (hF₂ _)⟩, hx⟩
  · intro x hx
    exact RingHom.mem_fieldRange.2 ⟨⟨x, hF₂S x hx⟩, rfl⟩
  · intro x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨a, ha, hy⟩ := hrep y y.2
      refine ⟨c, fun t => L₀.ϖ ^ (t : ℕ), fun t => a t, fun t => pow_mem L₀.mem _,
        fun t => RingHom.mem_fieldRange.1 (ha t), ?_⟩
      change (y : K) = _
      rw [hy, Finset.sum_range fun j => a j * ϖK ^ j]
      exact Finset.sum_congr rfl fun t _ => by rw [map_pow, mul_comm]
    · rintro ⟨m, a, f, ha, hf, rfl⟩
      have hmem : ∑ t, algebraMap g.Eb K (a t) * f t ∈ S := by
        refine sum_mem fun t _ => S.mul_mem (hbase _ (ha t)) (hF₂S _ ?_)
        obtain ⟨z, hz⟩ := hf t
        exact hz ▸ hF₂ z
      exact ⟨⟨_, hmem⟩, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.PolyhedralComplexOfStrata
