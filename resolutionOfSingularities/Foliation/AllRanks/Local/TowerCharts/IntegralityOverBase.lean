import Foliation.AllRanks.Local.TowerCharts.KtildeGalois

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing

section Int

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_of_subalgebra_le {S T : Subalgebra k E} (hle : S ≤ T) {x : E} (h : IsIntegral S x) : IsIntegral T x := by
  obtain ⟨p, hp, hev⟩ := h
  refine ⟨p.map (Subalgebra.inclusion hle).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  convert hev using 2 <;> first | rfl | exact RingHom.ext (fun _ => rfl)

end Int

section Data

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem A_le_O (hV : D.IsValidWithoutGoodOrDensity n ρ) : D.A ≤ D.localRing := fun _ hz => mem_O_of_mem_A hV hz

theorem mem_boundaryNormalization_of_mem_O (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.localRing) : z ∈ D.boundaryNormalization := by
  refine ⟨?_, ?_⟩
  · show IsIntegral D.localRing z
    have : z = algebraMap D.localRing E ⟨z, hz⟩ := rfl
    rw [this]; exact isIntegral_algebraMap
  · show z ∈ D.adjoinBoundary
    exact (IntermediateField.adjoin D.K (Set.range D.n)).algebraMap_mem ⟨z, mem_K_of_mem_O hV hz⟩

theorem mul_prod_zpow_n_mem_Kn {k₀ : E} (hk₀ : k₀ ∈ D.K) (al : Fin D.numBoundary → ℤ) : k₀ * ∏ i, D.n i ^ al i ∈ D.adjoinBoundary := by
  show _ ∈ IntermediateField.adjoin D.K (Set.range D.n)
  refine IntermediateField.mul_mem _ ((IntermediateField.adjoin D.K (Set.range D.n)).algebraMap_mem ⟨k₀, hk₀⟩) ?_
  exact IntermediateField.prod_mem _ (fun i _ =>
    zpow_mem (IntermediateField.subset_adjoin D.K (Set.range D.n) (Set.mem_range_self i)) _)

theorem mem_A_of_mem_K_of_isIntegral (hV : D.IsValidWithoutGoodOrDensity n ρ) {x : E} (hxK : x ∈ D.K) (hx : IsIntegral D.A x) : x ∈ D.A := by
  let φ : D.A →+* D.K :=
    { toFun := fun a => ⟨a, hV.A_subset_K a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  letI : Algebra D.A D.K := φ.toAlgebra
  have hinj : Function.Injective (algebraMap D.A D.K) := fun a b h =>
    Subtype.ext (congrArg (fun z : D.K => (z : E)) h)
  haveI : FaithfulSMul D.A D.K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing D.A D.K := IsFractionRing.of_field D.A D.K (fun z => by
    obtain ⟨a, ha, b, hb, -, e⟩ := hV.K_eq_fractions (z : E) z.2
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    rw [e]; rfl)
  have := hV.A_isIntegrallyClosed
  have hxi : IsIntegral D.A (⟨x, hxK⟩ : D.K) := by
    obtain ⟨p, hp, hev⟩ := hx
    refine ⟨p, hp, Subtype.ext ?_⟩
    have := Polynomial.hom_eval₂ p (algebraMap D.A D.K) (algebraMap D.K E) ⟨x, hxK⟩
    simp only [IntermediateField.algebraMap_apply] at this
    rw [this]; convert hev using 2 <;> first | rfl | exact RingHom.ext (fun _ => rfl)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := D.A) (K := D.K)).1 hxi
  have : (y : E) = x := congrArg (fun z : D.K => (z : E)) hy
  rw [← this]; exact y.2

end Data

end Foliation.AllRanks.Local.TowerCharts
