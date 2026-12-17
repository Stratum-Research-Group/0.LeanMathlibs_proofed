import Desingularization.SemistableReduction.LogChartAlgebra.WeightedSumOrders
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isSimplicial_of_dominates_of_components_eq_insert (hB : SubalgebraSpectrumProperties k) (hVr : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hL : LocalToricStructure k) (hR : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionFiniteIndexIff)
    {X V W : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {η : Subalgebra k K} {c : ℕ}
    (hG : IsGoodModelOver X π₀ V) (hGW : IsGoodModelOver X π₀ W) (hoff : ∀ R ∈ V, ¬ R ≤ η → R ∈ W)
    {R R' ρ ζ : Subalgebra k K} (hRV : R ∈ V) (hR'W : R' ∈ W) (hd : Desingularization.LogRegularModels.Dominates R' R)
    (hρV : ρ ∈ V) (hRρ : R ≤ ρ) (hρη : ¬ ρ ≤ η)
    (hηρ : ¬ components V (Desingularization.LogRegularModels.pullback X π₀) η ⊆ components V (Desingularization.LogRegularModels.pullback X π₀) ρ) (hRη : R ≤ η)
    (hc : 0 < c) (hζ : ζ ∉ V) (hcomps : components W (Desingularization.LogRegularModels.pullback X π₀) R' = insert ζ (components V (Desingularization.LogRegularModels.pullback X π₀) ρ))
    (hord : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, (c : ℚ) * (ord (Desingularization.LogRegularModels.pullback X π₀) ζ m : ℚ) = weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) m)
    (hmono : ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R', ∃ m₁ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∃ m₂ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R,
      Desingularization.LogRegularModels.IsUnitIn R' (m' * m₂ / m₁))
    (hsimp : IsSimplicial W (Desingularization.LogRegularModels.pullback X π₀) ρ) : IsSimplicial W (Desingularization.LogRegularModels.pullback X π₀) R' := by
  classical
  have hX : Desingularization.LogRegularModels.IsNormalVariety X := hG.1
  have hπ₀ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀ := hG.2.1
  have hV : Desingularization.LogRegularModels.IsNormalVariety V := hG.2.2.1
  have hVX : LiesOver V X := hG.2.2.2.1
  have hW : Desingularization.LogRegularModels.IsNormalVariety W := hGW.2.2.1
  have hWX : LiesOver W X := hGW.2.2.2.1
  have hfC := hL.fin K X π₀ V hG R hRV
  have hfC' := hL.fin K X π₀ W hGW R' hR'W
  obtain ⟨⟨mρ, hmρ, -, hmρz⟩, hgen⟩ := hL.gen K X π₀ V hG R hRV ρ hρV hRρ
  set π := Desingularization.LogRegularModels.pullback X π₀ with hπdef
  letI : Fintype (components V π R) := hfC.fintype
  letI : Fintype (components W π R') := hfC'.fintype
  have hπV : Desingularization.LogRegularModels.IsCoherentIdeal V π := isIdealSheaf_pullback hI hX hV hVX hπ₀
  have hπW : Desingularization.LogRegularModels.IsCoherentIdeal W π := isIdealSheaf_pullback hI hX hW hWX hπ₀
  have hR'loc : IsLocalSubalgebra R' := NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hW hR'W
  have hmRR' : Desingularization.LogRegularModels.monomials π R ⊆ Desingularization.LogRegularModels.monomials π R' := monomials_subset_of_dominates hI hX hV hVX hRV hR'loc hd
  have hρW : ρ ∈ W := hoff ρ hρV hρη
  have hρeq : components W π ρ = components V π ρ := components_eq_of_not_le hVr hV hW hoff hρV hρW hρη
  have compsρR : components V π ρ ⊆ components V π R := fun x hx => ⟨hx.1, hRρ.trans hx.2.1, hx.2.2⟩
  have hηR : components V π η ⊆ components V π R := fun x hx => ⟨hx.1, hRη.trans hx.2.1, hx.2.2⟩
  obtain ⟨j, hjη, hjρ⟩ := Set.not_subset.1 hηρ
  have hjR : j ∈ components V π R := hηR hjη
  let o : components W π R' := ⟨ζ, by rw [hcomps]; exact Set.mem_insert _ _⟩
  have memρ : ∀ ξ : components W π R', ξ ≠ o → ξ.1 ∈ components V π ρ := by
    intro ξ hne
    have h : ξ.1 ∈ insert ζ (components V π ρ) := by rw [← hcomps]; exact ξ.2
    rcases h with h | h
    · exact absurd (Subtype.ext h) hne
    · exact h
  let g : components W π R' → components V π R := fun ξ =>
    if h : ξ.1 ∈ components V π ρ then ⟨ξ.1, compsρR h⟩ else ⟨j, hjR⟩
  have hg : ∀ ξ, ξ ≠ o → (g ξ).1 = ξ.1 := fun ξ hne => by simp [g, memρ ξ hne]
  let v : components V π R → ℚ := fun x => if x.1 ∈ components V π η then 1 / c else 0
  let Φ : components W π R' → components V π R → ℚ := fun ξ => if ξ = o then v else Pi.single (g ξ) 1
  have hv0 : ∀ x, 0 ≤ v x := fun x => by simp only [v]; split_ifs <;> positivity
  have hmx' : ∀ x ∈ components W π R', Desingularization.LogRegularModels.monomials π R ⊆ Desingularization.LogRegularModels.monomials π x := fun x hx =>
    hmRR'.trans (monomials_subset_of_le hI hW hπW hR'W hx.1 hx.2.1)
  have hmx : ∀ x ∈ components V π R, Desingularization.LogRegularModels.monomials π R ⊆ Desingularization.LogRegularModels.monomials π x := fun x hx => monomials_subset_of_le hI hV hπV hRV hx.1 hx.2.1
  have h1 : IsImageLattice (monomialLattice V π R) Φ (monomialLattice W π R') := by
    show IsImageLattice (AddSubgroup.closure (tropicalization V π R '' Desingularization.LogRegularModels.monomials π R)) Φ
      (AddSubgroup.closure (tropicalization W π R' '' Desingularization.LogRegularModels.monomials π R'))
    apply isImageLattice_closure_of_generators
    · intro m hm
      refine ⟨hmRR' hm, funext fun ξ => ?_⟩
      show ∑ x, Φ ξ x * (ord π x.1 m : ℚ) = (ord π ξ.1 m : ℚ)
      by_cases hξ : ξ = o
      · have hΦ : Φ ξ = v := if_pos hξ
        rw [hΦ, hξ]
        show ∑ x, v x * (ord π x.1 m : ℚ) = (ord π ζ m : ℚ)
        have hfη : (components V π η).Finite := hfC.subset hηR
        letI : Fintype (components V π η) := hfη.fintype
        have e1 : ∑ x, v x * (ord π x.1 m : ℚ) =
            ∑ x : components V π R, (if x.1 ∈ components V π η then (1 * (ord π x.1 m : ℚ)) / c else 0) :=
          Finset.sum_congr rfl (fun x _ => by simp only [v]; split_ifs <;> ring)
        rw [e1, sum_ite_mem_eq_finsum hηR (fun a => (1 * (ord π a m : ℚ)) / c), finsum_eq_sum_of_fintype, ← Finset.sum_div]
        have e2 : weightedOrderSum V π η (fun _ => 1) m = ∑ i : components V π η, 1 * (ord π i.1 m : ℚ) := by
          rw [weightedOrderSum, finsum_eq_sum_of_fintype]
        rw [← e2, ← hord m hm]
        have : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
        field_simp
      · have hΦ : Φ ξ = Pi.single (g ξ) 1 := if_neg hξ
        rw [hΦ]
        simp [Pi.single_apply, hg ξ hξ]
    · intro m' hm'
      obtain ⟨m₁, h₁, m₂, h₂, hu⟩ := hmono m' hm'
      refine ⟨m₁, h₁, m₂, h₂, funext fun ξ => ?_⟩
      show ord π ξ.1 m' = ord π ξ.1 m₁ - ord π ξ.1 m₂
      have hx : ξ.1 ∈ components W π R' := ξ.2
      have hp : IsPoint ξ.1 := isPoint_of_mem hW hx.1
      have h1x := hmx' _ hx h₁
      have h2x := hmx' _ hx h₂
      rw [← ord_div hL hp hx.2.2 h1x h2x]
      apply ord_eq_of_isUnitIn_div hL hp hx.2.2 (div_ne_zero h1x.2.1 h2x.2.1)
      have : m' / (m₁ / m₂) = m' * m₂ / m₁ := by
        have := h1x.2.1; have := h2x.2.1; field_simp
      rw [this]; exact isUnitIn_of_le hx.2.1 hu
  have h2 : IsStarShape Φ o g v := by
    refine ⟨if_pos rfl, fun ξ hξ => if_neg hξ, fun ξ ξ₂ hξ hξ₂ he => ?_, hv0⟩
    apply Subtype.ext; rw [← hg ξ hξ, ← hg ξ₂ hξ₂, he]
  let e : {ξ : components W π R' // ξ ≠ o} ≃ components W π ρ :=
    { toFun := fun ξ => ⟨ξ.1.1, by rw [hρeq]; exact memρ ξ.1 ξ.2⟩
      invFun := fun x => ⟨⟨x.1, by
          rw [hcomps]; exact Or.inr (by rw [← hρeq]; exact x.2)⟩, fun h => hζ (by
          have h2 : x.1 = ζ := congrArg Subtype.val h
          rw [← h2]; exact (show x.1 ∈ components V π ρ by rw [← hρeq]; exact x.2).1)⟩
      left_inv := fun ξ => rfl
      right_inv := fun x => rfl }
  have h3 : IsImageLattice (monomialLattice V π R) (fun ξ : {ξ : components W π R' // ξ ≠ o} => Φ ξ.1) ((monomialLattice W π ρ).map (precompEquiv e)) := by
    have hmap : (monomialLattice W π ρ).map (precompEquiv e) =
        AddSubgroup.closure ((fun m => precompEquiv e (tropicalization W π ρ m)) '' Desingularization.LogRegularModels.monomials π ρ) := by
      show (AddSubgroup.closure (tropicalization W π ρ '' Desingularization.LogRegularModels.monomials π ρ)).map (precompEquiv e) = _
      rw [AddMonoidHom.map_closure, Set.image_image]
    rw [hmap]
    show IsImageLattice (AddSubgroup.closure (tropicalization V π R '' Desingularization.LogRegularModels.monomials π R)) _ _
    apply isImageLattice_closure_of_generators
    · intro m hm
      refine ⟨monomials_subset_of_le hI hV hπV hRV hρV hRρ hm, funext fun ξ => ?_⟩
      show ∑ x, Φ ξ.1 x * (ord π x.1 m : ℚ) = (ord π ξ.1.1 m : ℚ)
      have hΦ : Φ ξ.1 = Pi.single (g ξ.1) 1 := if_neg ξ.2
      rw [hΦ]
      simp [Pi.single_apply, hg ξ.1 ξ.2]
    · intro m' hm'
      obtain ⟨m, hm, hu⟩ := hgen m' hm'
      refine ⟨m, hm, 1, one_mem_monomials (apply_subset_of_mem hI hV hπV hRV), funext fun ξ => ?_⟩
      show ord π ξ.1.1 m' = ord π ξ.1.1 m - ord π ξ.1.1 1
      have hx : ξ.1.1 ∈ components V π ρ := memρ ξ.1 ξ.2
      have hp := isPoint_of_mem hV hx.1
      have h1m : (1 : K) ∈ Desingularization.LogRegularModels.monomials π ξ.1.1 := one_mem_monomials (apply_subset_of_mem hI hV hπV hx.1)
      have h10 : ord π ξ.1.1 1 = 0 := (ord_eq_zero_iff_isUnitIn hL hp hx.2.2 h1m).2
        ⟨ξ.1.1.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.1.1.one_mem⟩
      rw [h10, sub_zero]
      exact ord_eq_of_isUnitIn_div hL hp hx.2.2 hm.2.1 (isUnitIn_of_le hx.2.1 hu)
  have h4 : ∃ l ∈ monomialLattice V π R, (∀ ξ, ξ ≠ o → l (g ξ) = 0) ∧ ∑ x, v x * (l x : ℚ) ≠ 0 := by
    refine ⟨tropicalization V π R mρ, AddSubgroup.subset_closure ⟨mρ, hmρ, rfl⟩, fun ξ hξ => ?_, ?_⟩
    · show ord π (g ξ).1 mρ = 0
      rw [hg ξ hξ]; exact (hmρz ξ.1 (compsρR (memρ ξ hξ))).1 (memρ ξ hξ).2.1
    · apply ne_of_gt
      apply Finset.sum_pos'
      · intro x _
        apply mul_nonneg (hv0 x)
        exact_mod_cast ord_nonneg hL (isPoint_of_mem hV x.2.1) x.2.2.2 (hmx _ x.2 hmρ)
      · refine ⟨⟨j, hjR⟩, Finset.mem_univ _, ?_⟩
        show 0 < v ⟨j, hjR⟩ * (ord π j mρ : ℚ)
        have hv : v ⟨j, hjR⟩ = 1 / c := if_pos hjη
        have hne : ord π j mρ ≠ 0 := fun h0 => hjρ ⟨hjη.1, (hmρz j hjR).2 h0, hjη.2.2⟩
        have hnn := ord_nonneg hL (isPoint_of_mem hV hjR.1) hjR.2.2 (hmx _ hjR hmρ)
        rw [hv]
        apply mul_pos (by positivity)
        exact_mod_cast lt_of_le_of_ne hnn (Ne.symm hne)
  have key := finiteIndex_iff_finiteIndex_of_isStarShape hR _ _ (monomialLattice V π R) (monomialLattice W π R') Φ o ((monomialLattice W π ρ).map (precompEquiv e)) g v h1 h2 h3 h4
  exact key.2 ((finiteIndex_map_precompEquiv_iff e _).2 hsimp)

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices
