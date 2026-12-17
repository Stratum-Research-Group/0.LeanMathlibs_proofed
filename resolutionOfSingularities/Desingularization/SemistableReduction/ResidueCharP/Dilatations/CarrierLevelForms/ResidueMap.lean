import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem residueMap_comp_levelIntegerToInteger_surjective (L : DiscreteSubfield g) : Function.Surjective (g.ρ.comp (levelIntegerToInteger L)) := by
  intro a
  obtain ⟨x, rfl⟩ := g.ρ_surj a
  obtain ⟨c, hc, hxc⟩ := g.full (x : g.Eb) x.2
  have hc1 : g.vE c ≤ 1 := by
    have h : c = (x : g.Eb) - ((x : g.Eb) - c) := by ring
    rw [h]
    exact (g.vE.map_sub _ _).trans (max_le x.2 hxc.le)
  refine ⟨⟨⟨c, L.le hc⟩, hc1⟩, ?_⟩
  have h0 : g.ρ (x - ⟨c, hc1⟩) = 0 := (g.ρ_ker _).2 hxc
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

theorem exists_eq_uniformizer_mul_of_valuation_lt_one {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) (c : L.valuation.integer) (h : g.vE ((c : L.E) : g.Eb) < 1) :
    ∃ y : L.valuation.integer, (c : L.E) = L.subfieldUniformizer * (y : L.E) := by
  obtain ⟨y, hy, hy1, hxy⟩ := L.unif _ (c : L.E).2 h
  exact ⟨⟨⟨y, hy⟩, hy1⟩, Subtype.ext hxy⟩

theorem existsResidueMap (g : RankOneBase kk) : ExistsResidueMap g := by
  intro K _ _ L ξ hloc hv
  haveI : Nontrivial ξ := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  haveI : IsLocalRing ξ := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    rcases hloc x x.2 with h | h
    · exact Or.inl ((Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem ξ x).2 ⟨h.2.1, h.2.2⟩)
    · exact Or.inr ((Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem ξ (1 - x)).2 ⟨h.2.1, h.2.2⟩)
  have hker : ∀ f : ξ, IsLocalRing.residue ξ f = 0 ↔ (f : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := fun f => by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem]
    exact ⟨fun h => ⟨f.2, fun hu => h ⟨hu.2.1, hu.2.2⟩⟩, fun h hu => h.2 ⟨f.2, hu.1, hu.2⟩⟩
  let r₀ : L.valuation.integer →+* kk := g.ρ.comp (levelIntegerToInteger L.toDiscreteSubfieldOver)
  let s₀ : L.valuation.integer →+* IsLocalRing.ResidueField ξ := (IsLocalRing.residue ξ).comp (algebraMap L.valuation.integer ξ)
  have hle : RingHom.ker r₀ ≤ RingHom.ker s₀ := by
    intro c hc
    have hc' : g.vE ((c : L.E) : g.Eb) < 1 := (g.ρ_ker _).1 hc
    obtain ⟨y, hy⟩ := exists_eq_uniformizer_mul_of_valuation_lt_one L.toDiscreteSubfieldOver c hc'
    have hπm : L.uniformizerForm ∈ ξ := hv.1
    have he : algebraMap L.valuation.integer ξ c = ⟨L.uniformizerForm, hπm⟩ * algebraMap L.valuation.integer ξ y := by
      apply Subtype.ext
      show algebraMap L.E L.FormField (c : L.E) = algebraMap L.E L.FormField L.subfieldUniformizer * algebraMap L.E L.FormField (y : L.E)
      rw [hy, map_mul]
    show IsLocalRing.residue ξ (algebraMap L.valuation.integer ξ c) = 0
    rw [he, map_mul, (hker ⟨L.uniformizerForm, hπm⟩).2 hv, zero_mul]
  let j : kk →+* IsLocalRing.ResidueField ξ := RingHom.liftOfSurjective r₀ (residueMap_comp_levelIntegerToInteger_surjective L.toDiscreteSubfieldOver) ⟨s₀, hle⟩
  refine ⟨IsLocalRing.ResidueField ξ, inferInstance, j.toAlgebra, IsLocalRing.residue ξ, ?_⟩
  letI := j.toAlgebra
  refine ⟨IsLocalRing.residue_surjective, hker, fun c => ?_⟩
  exact (RingHom.liftOfRightInverse_comp_apply r₀ _ _ ⟨s₀, hle⟩ c).symm

end Desingularization.SemistableReduction.LevelIdeals
