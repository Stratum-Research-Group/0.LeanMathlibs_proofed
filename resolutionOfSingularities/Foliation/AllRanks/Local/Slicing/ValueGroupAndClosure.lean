import Foliation.AllRanks.Local.Slicing.ResidueAlgebraic
import Foliation.Curves.Local.Derivations.ValueGroupBasisAndResidueTranscendence
import Foliation.CodimOne.Local.UltrametricRootApproximation

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.Local.Derivations Polynomial Slicing

section Val

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem finiteDimensional_rationalValueGroup_of_fg (K : IntermediateField k Ω) (hfg : K.FG) (htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) :
    FiniteDimensional ℚ (divisibleValueGroup K) := by
  classical
  obtain ⟨N, hN⟩ := exists_bound_card_algebraicIndependent_of_fg K hfg
  set s : Set ℝ := addValReal '' {a | a ∈ K ∧ a ≠ 0} with hs
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℚ s
  have hpre : ∀ y : b, ∃ a : Ω, (a ∈ K ∧ a ≠ 0) ∧ addValReal a = y := fun y => hbs y.2
  choose a ha hav using hpre
  have hfin : b.Finite := by
    by_contra hinf
    haveI : Infinite b := Set.infinite_coe_iff.mpr hinf
    let e : Fin (N + 1) → b := fun i => Infinite.natEmbedding b i
    have he : Function.Injective e := fun i j hij =>
      Fin.ext ((Infinite.natEmbedding b).injective hij)
    have hli' : LinearIndependent ℚ (fun i => addValReal (a (e i))) := by
      have : (fun i => addValReal (a (e i))) = ((↑) : b → ℝ) ∘ e := by
        funext i; exact hav (e i)
      rw [this]; exact hli.comp e he
    have hind := algebraicIndependent_of_addValReal_linearIndependent htriv (fun i => a (e i)) (fun i => (ha (e i)).2) hli'
    have := hN (N + 1) (fun i => a (e i)) (fun i => (ha (e i)).1) hind
    omega
  have hG : divisibleValueGroup K = Submodule.span ℚ b := by rw [divisibleValueGroup, hspan]
  rw [hG]
  exact FiniteDimensional.span_of_finite ℚ hfin

noncomputable def topologicalClosureField (L : IntermediateField k Ω) : IntermediateField k Ω :=
  (L.toSubfield.topologicalClosure).toIntermediateField
    (fun c => Subfield.le_topologicalClosure _ (L.algebraMap_mem c))

theorem mem_intermediateFieldClosure_iff {L : IntermediateField k Ω} {z : Ω} : z ∈ topologicalClosureField L ↔ ∀ ε > 0, ∃ a ∈ L, ‖z - a‖ < ε := by
  show z ∈ closure ((L.toSubfield : Set Ω)) ↔ _
  rw [Metric.mem_closure_iff]
  simp only [dist_eq_norm]
  rfl

theorem le_intermediateFieldClosure (L : IntermediateField k Ω) : L ≤ topologicalClosureField L := fun z hz =>
  mem_intermediateFieldClosure_iff.2 fun ε hε => ⟨z, hz, by rw [sub_self, norm_zero]; exact hε⟩

theorem negLogNorm_mem_rationalValueGroup_of_mem_closure (K : IntermediateField k Ω) {z : Ω} (hz : z ∈ topologicalClosureField (relAlgClosure K)) (hz0 : z ≠ 0) :
    addValReal z ∈ divisibleValueGroup K := by
  obtain ⟨a, ha, hza⟩ := mem_intermediateFieldClosure_iff.1 hz ‖z‖ (norm_pos_iff.mpr hz0)
  have hna : ‖a‖ = ‖z‖ := by
    have e : a = z + (a - z) := by ring
    have hlt : ‖a - z‖ < ‖z‖ := by rw [norm_sub_rev]; exact hza
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  have ha0 : a ≠ 0 := fun h0 => hz0 (norm_eq_zero.mp (by rw [← hna, h0, norm_zero]))
  rw [addValReal_eq_of_norm_eq hna.symm]
  exact addValReal_mem_divisibleValueGroup_of_Ka ha ha0

end Val

end Foliation.AllRanks.Local.Slicing
