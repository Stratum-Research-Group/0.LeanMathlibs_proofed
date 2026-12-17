import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.FiniteExtensionDvr
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.ComponentFunctionFields
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents

section
variable {k O K : Type u} [Field k] [CommRing O] [Field K] [Algebra k O] [Algebra O K] [Algebra k K] [IsScalarTower k O K]
  (v : Valuation K ℝ≥0)

theorem valuation_le_one_of_mem_adjoin (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) {G : Set K} (hG : ∀ x ∈ G, v x ≤ 1) {x : K}
    (hx : x ∈ Algebra.adjoin k G) : v x ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap c => exact hk c
  | add x y _ _ hx hy => exact (v.map_add x y).trans (max_le hx hy)
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy

theorem exists_finset_le_one_adjoin_eq_top (hfg : ∃ S : Finset K, IntermediateField.adjoin k (S : Set K) = ⊤) :
    ∃ S : Finset K, (∀ x ∈ S, v x ≤ 1) ∧ IntermediateField.adjoin k (S : Set K) = ⊤ := by
  classical
  obtain ⟨S, hS⟩ := hfg
  refine ⟨S.image fun x => if v x ≤ 1 then x else x⁻¹, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    split_ifs with h
    · exact h
    · rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
  · rw [eq_top_iff, ← hS, IntermediateField.adjoin_le_iff]
    intro x hx
    have hm : (if v x ≤ 1 then x else x⁻¹) ∈
        IntermediateField.adjoin k ((S.image fun x => if v x ≤ 1 then x else x⁻¹ : Finset K) : Set K) :=
      IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    split_ifs at hm with h
    · exact hm
    · simpa using inv_mem hm

theorem exists_finset_forall_le_one_mul_mem_adjoin [Desingularization.PerfectBaseField k] [IsDomain O] [IsDiscreteValuationRing O] (hft : Algebra.EssFiniteType k O)
    (hinj : Function.Injective (algebraMap O K)) (hv : ∀ a : O, v (algebraMap O K a) ≤ 1) (halg : ∀ x : K, IsAlgebraic O x)
    (hfg : ∃ S : Finset K, IntermediateField.adjoin k (S : Set K) = ⊤) :
    ∃ T : Finset K, (∀ t ∈ T, v t ≤ 1) ∧ ∀ y : K, v y ≤ 1 →
      ∃ a ∈ Algebra.adjoin k (T : Set K), ∃ b ∈ Algebra.adjoin k (T : Set K), v b = 1 ∧ y * b = a := by
  classical
  obtain ⟨s, hs⟩ := hft.cond
  obtain ⟨S, hS1, hS⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.exists_finset_le_one_adjoin_eq_top v hfg
  have hk : ∀ c : k, v (algebraMap k K c) ≤ 1 := fun c => by
    rw [IsScalarTower.algebraMap_apply k O K]; exact hv _
  let G : Finset K := s.image (algebraMap O K) ∪ S
  have hG1 : ∀ x ∈ (G : Set K), v x ≤ 1 := by
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
      exact hv a
    · exact hS1 x h
  let A₁ : Subalgebra k K := Algebra.adjoin k (G : Set K)
  have hA₁v : ∀ x ∈ A₁, v x ≤ 1 := fun x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.valuation_le_one_of_mem_adjoin v hk hG1 hx
  have hFG : A₁.FG := ⟨G, rfl⟩
  have hFrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A₁ := by
    intro x
    have hx : x ∈ IntermediateField.adjoin k (S : Set K) := hS ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    have hle : Algebra.adjoin k (S : Set K) ≤ A₁ :=
      Algebra.adjoin_mono (by intro z hz; exact Finset.mem_coe.2 (Finset.mem_union_right _ hz))
    by_cases hb0 : b = 0
    · exact ⟨0, A₁.zero_mem, 1, A₁.one_mem, one_ne_zero, by simp [hb0]⟩
    · exact ⟨a, hle ha, b, hle hb, hb0, rfl⟩
  obtain ⟨⟨⟨T, hT⟩, -, -⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k hFG hFrac
  have hNv : ∀ x ∈ Desingularization.LogRegularModels.normalization A₁, v x ≤ 1 := fun x hx =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.valuation_le_one_of_mem_adjoin v hk (fun z hz => Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.valuation_le_one_of_isIntegral (O := A₁) v (fun a => hA₁v a a.2) hz) hx
  have hsA : ∀ x : Algebra.adjoin k (s : Set O), algebraMap O K x ∈ A₁ := by
    intro x
    have h1 : (Algebra.adjoin k (s : Set O)).map (IsScalarTower.toAlgHom k O K) ≤ A₁ := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨a, ha, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
    exact h1 ⟨x, x.2, rfl⟩
  have hA₁N : ∀ x ∈ A₁, x ∈ Desingularization.LogRegularModels.normalization A₁ := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral A₁ x from isIntegral_algebraMap (R := A₁) (x := ⟨x, hx⟩))
  let φ : Algebra.adjoin k (s : Set O) →+* A₁ :=
    ((algebraMap O K).comp (Algebra.adjoin k (s : Set O)).val.toRingHom).codRestrict A₁ hsA
  have key : ∀ a : K, IsIntegral O a → ∃ d : K, d ∈ Desingularization.LogRegularModels.normalization A₁ ∧ v d = 1 ∧ d * a ∈ Desingularization.LogRegularModels.normalization A₁ := by
    intro a ha
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      ((IsUnit.submonoid O).comap (algebraMap (Algebra.adjoin k (s : Set O)) O)) a ha
    refine ⟨algebraMap O K (m : Algebra.adjoin k (s : Set O)), hA₁N _ (hsA _), Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.valuation_algebraMap_eq_one_of_isUnit v hv _ m.2, ?_⟩
    refine Algebra.subset_adjoin ?_
    have hm' : IsIntegral (Algebra.adjoin k (s : Set O)) (algebraMap O K (m : Algebra.adjoin k (s : Set O)) * a) := by
      rw [Submonoid.smul_def, Algebra.smul_def] at hm
      exact hm
    exact IsIntegral.map_of_comp_eq φ (RingHom.id K) rfl hm'
  refine ⟨T, fun t ht => hNv t (hT ▸ Algebra.subset_adjoin ht), fun y hy => ?_⟩
  obtain ⟨a, b, hb, hab⟩ := Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.exists_mul_eq_of_isAlgebraic v hinj hv (halg y) hy
  obtain ⟨d, hd, hd1, hda⟩ := key a a.2
  obtain ⟨e, he, he1, heb⟩ := key b b.2
  rw [hT]
  refine ⟨(d * a) * e, mul_mem hda he, (e * b) * d, mul_mem heb hd, ?_, ?_⟩
  · rw [map_mul, map_mul, he1, hb, hd1]; simp
  · rw [← hab]; ring

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.CenterIntegralClosure

theorem essFiniteTypeRingHom_of_isValuationRingOfSubfield {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra k O] (hft : Algebra.EssFiniteType k O) (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb) (hg : Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι) (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g)
    (O' : Type u) [CommRing O'] [IsDomain O'] [Algebra O O'] (j : O' →+* g.Eb)
    (hj : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsValuationRingOfDiscretelyValuedSubfield g ι L₀ O' j) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeRingHom ((algebraMap O O').comp (algebraMap k O)) := by
  classical
  have hmemE₀ : ∀ a, ι a ∈ g.E₀ := fun a => (hg.2.1 _).2 ⟨a, 1, one_ne_zero, by simp⟩
  let ιE : O →+* L₀.E := (ι : O →+* g.Eb).codRestrict L₀.E (fun a => L₀.le (hmemE₀ a))
  have hιE : Function.Injective ιE := fun a b h => hg.1 (congrArg Subtype.val h)
  let aO : Algebra O L₀.E := ιE.toAlgebra
  have hιE' : Function.Injective (algebraMap O L₀.E) := hιE
  let aF : Algebra (FractionRing O) L₀.E := (IsFractionRing.lift hιE').toAlgebra
  have tower : IsScalarTower O (FractionRing O) L₀.E :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsFractionRing.lift_algebraMap hιE' a).symm)
  have hO : ∀ a : O, ((algebraMap O L₀.E a : L₀.E) : g.Eb) = ι a := fun _ => rfl
  have towk : IsScalarTower k O L₀.E :=
    IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext ((hO _).trans (ι.commutes c)).symm)
  let v : Valuation L₀.E ℝ≥0 := g.vE.comap (algebraMap L₀.E g.Eb)
  have hv : ∀ a : O, v (algebraMap O L₀.E a) ≤ 1 := fun a => (hg.2.2.1 a).1
  have halgO : ∀ x : L₀.E, IsAlgebraic O x := fun x =>
    (IsFractionRing.isAlgebraic_iff O (FractionRing O) L₀.E).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.CenterIntegralClosure.isAlgebraic_fractionRing ι g.E₀ L₀.E hO hg.1 hg.2.1 g.algc x)
  have hfg : ∃ S : Finset L₀.E, IntermediateField.adjoin k (S : Set L₀.E) = ⊤ := by
    obtain ⟨s, hs⟩ := L₀.fin
    obtain ⟨s₀, hs₀⟩ := g.fg
    have h1 : L₀.E.FG := by
      refine ⟨s₀ ∪ s, ?_⟩
      rw [hs, Finset.coe_union]
      refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
      · rintro x (hx | hx)
        · exact IntermediateField.subset_adjoin _ _ (Or.inl (hs₀ ▸ IntermediateField.subset_adjoin _ _ hx))
        · exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
      · rintro x (hx | hx)
        · have hx' : x ∈ IntermediateField.adjoin k (s₀ : Set g.Eb) := hs₀ ▸ hx
          exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left hx'
        · exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
    exact IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 h1)
  obtain ⟨T, hT1, hT⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.exists_finset_forall_le_one_mul_mem_adjoin v hft hιE' hv halgO hfg
  have hpre : ∀ t : L₀.E, ∃ y : O', t ∈ T → j y = t := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨y, hy⟩ := (hj.2.2 t).2 ⟨t.2, hT1 t ht⟩
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose σ hσ using hpre
  have hlift : ∀ x : L₀.E, x ∈ Algebra.adjoin k (T : Set L₀.E) →
      ∃ y ∈ Subring.closure (Set.range ((algebraMap O O').comp (algebraMap k O)) ∪ ((T.image σ : Finset O') : Set O')),
        j y = x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact ⟨σ x, Subring.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))), hσ x hx⟩
    | algebraMap c =>
      refine ⟨_, Subring.subset_closure (Or.inl ⟨c, rfl⟩), ?_⟩
      rw [RingHom.comp_apply, hj.2.1, ι.commutes]
      rfl
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', hx⟩ := hx
      obtain ⟨y', hy', hy⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', by rw [map_add, hx, hy]; rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x', hx', hx⟩ := hx
      obtain ⟨y', hy', hy⟩ := hy
      exact ⟨x' * y', mul_mem hx' hy', by rw [map_mul, hx, hy]; rfl⟩
  refine ⟨T.image σ, fun y => ?_⟩
  have hy := (hj.2.2 (j y)).1 ⟨y, rfl⟩
  obtain ⟨a, ha, b, hb, hb1, hab⟩ := hT ⟨j y, hy.1⟩ hy.2
  obtain ⟨a', ha', haj⟩ := hlift a ha
  obtain ⟨b', hb', hbj⟩ := hlift b hb
  refine ⟨a', ha', b', hb', ?_, hj.1 ?_⟩
  · refine Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.isUnit_of_valuation_eq_one g.vE L₀.E.toSubfield j hj.1 hj.2.2 ?_
    rw [hbj]; exact hb1
  · rw [map_mul, hbj, haj, ← hab]; rfl

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
