import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundedDerivation
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def topologicalClosure (L : IntermediateField k Ω) : IntermediateField k Ω :=
  { carrier := closure (L : Set Ω)
    mul_mem' := fun ha hb => L.toSubfield.topologicalClosure.mul_mem ha hb
    one_mem' := L.toSubfield.topologicalClosure.one_mem
    add_mem' := fun ha hb => L.toSubfield.topologicalClosure.add_mem ha hb
    zero_mem' := L.toSubfield.topologicalClosure.zero_mem
    algebraMap_mem' := fun c => subset_closure (L.algebraMap_mem c)
    inv_mem' := fun _ hx => L.toSubfield.topologicalClosure.inv_mem hx }

theorem le_topologicalClosure (L : IntermediateField k Ω) : L ≤ topologicalClosure L := fun _ hx => subset_closure hx

theorem isClosed_topologicalClosure (L : IntermediateField k Ω) : IsClosed ((topologicalClosure L : IntermediateField k Ω) : Set Ω) :=
  isClosed_closure

theorem exists_bounded_derivation_ext_topologicalClosure [CompleteSpace Ω] (L : IntermediateField k Ω) (D : Derivation k L Ω) (M : ℝ≥0)
    (hD : ∀ f : L, ‖D f‖₊ ≤ M * ‖(f : Ω)‖₊) :
    ∃ D' : Derivation k (topologicalClosure L) Ω, (∀ (f : L) (g : topologicalClosure L), (g : Ω) = f → D' g = D f) ∧
      ∀ g : topologicalClosure L, ‖D' g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  set ι : L → topologicalClosure L := fun f => ⟨f, le_topologicalClosure L f.2⟩ with hι
  have hui : IsUniformInducing ι := by
    refine IsUniformInducing.of_comp (g := ((↑) : topologicalClosure L → Ω)) ?_ uniformContinuous_subtype_val ?_
    · exact uniformContinuous_subtype_val.subtype_mk _
    · exact isUniformInducing_val (L : Set Ω)
  have hdr : DenseRange ι := by
    intro g
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have h1 : ((↑) : topologicalClosure L → Ω) '' Set.range ι = (L : Set Ω) := by
      ext z; constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact f.2
      · intro hz; exact ⟨ι ⟨z, hz⟩, ⟨_, rfl⟩, rfl⟩
    show (g : Ω) ∈ closure _
    have hg := g.2
    change (g : Ω) ∈ closure (L : Set Ω) at hg
    convert hg using 2
  have hlip : ∀ a b : L, ‖D a - D b‖₊ ≤ M * ‖(a : Ω) - b‖₊ := by
    intro a b; rw [← map_sub]; exact hD (a - b)
  have huc : UniformContinuous fun f : L => D f := by
    refine (LipschitzWith.of_dist_le_mul (K := M) fun a b => ?_).uniformContinuous
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have := hlip a b
    exact_mod_cast this
  set E := (hui.isDenseInducing hdr).extend (fun f : L => D f) with hEdef
  have hEι : ∀ f, E (ι f) = D f := uniformly_extend_of_ind hui hdr huc
  have hEc : Continuous E := (uniformContinuous_uniformly_extend hui hdr huc).continuous
  have hcv : Continuous ((↑) : topologicalClosure L → Ω) := continuous_subtype_val
  have hadd : ∀ a b, E (a + b) = E a + E b := by
    intro a b
    refine DenseRange.induction_on₂ hdr (p := fun a b => E (a + b) = E a + E b)
      (isClosed_eq (hEc.comp continuous_add) ((hEc.comp continuous_fst).add (hEc.comp continuous_snd)))
      (fun f g => ?_) a b
    rw [show ι f + ι g = ι (f + g) from Subtype.ext rfl, hEι, hEι, hEι, map_add]
  have hmul : ∀ a b : topologicalClosure L, E (a * b) = (a : Ω) * E b + (b : Ω) * E a := by
    intro a b
    refine DenseRange.induction_on₂ hdr (p := fun a b : topologicalClosure L => E (a * b) = (a : Ω) * E b + (b : Ω) * E a)
      (isClosed_eq (hEc.comp continuous_mul) (((hcv.comp continuous_fst).mul (hEc.comp continuous_snd)).add
        ((hcv.comp continuous_snd).mul (hEc.comp continuous_fst)))) (fun f g => ?_) a b
    rw [show ι f * ι g = ι (f * g) from Subtype.ext rfl, hEι, hEι, hEι, D.leibniz, Algebra.smul_def,
      Algebra.smul_def]
    rfl
  have hk : ∀ c : k, E (algebraMap k (topologicalClosure L) c) = 0 := by
    intro c
    rw [show algebraMap k (topologicalClosure L) c = ι (algebraMap k L c) from Subtype.ext rfl, hEι, D.map_algebraMap]
  let lin : topologicalClosure L →ₗ[k] Ω :=
    { toFun := E
      map_add' := hadd
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, hmul, hk, mul_zero, add_zero, Algebra.smul_def]
        rfl }
  let D' : Derivation k (topologicalClosure L) Ω := Derivation.mk' lin fun a b => by
    show E (a * b) = a • E b + b • E a
    rw [hmul, Algebra.smul_def, Algebra.smul_def]
    rfl
  refine ⟨D', fun f g hg => ?_, fun g => ?_⟩
  · have : g = ι f := Subtype.ext hg
    rw [this]; exact hEι f
  · show ‖E g‖₊ ≤ M * ‖(g : Ω)‖₊
    refine DenseRange.induction_on hdr (p := fun a : topologicalClosure L => ‖E a‖₊ ≤ M * ‖(a : Ω)‖₊) g
      (isClosed_le (continuous_nnnorm.comp hEc) (continuous_const.mul (continuous_nnnorm.comp hcv))) ?_
    intro f
    rw [hEι]; exact hD f

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
