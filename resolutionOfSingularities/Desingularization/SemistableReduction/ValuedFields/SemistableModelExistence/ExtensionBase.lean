import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.PrimaryTorsion
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} (S : MonomialChart w l)

theorem translate_mem (o : Option S.Index) : translatedCoordinate S o ∈ S.R := by
  rcases o with _ | i
  · exact S.x0_mem.1
  · exact S.t_mem i

theorem generator_mem {θ : Ω} {G : Polynomial Ω} (hG : S.IsStandard θ G) : θ ∈ S.R := by
  rw [hG.2.2.2.2.2]
  exact le_center _ ((le_sup_right : Algebra.adjoin (valuationRing k w) {θ} ≤ _) (Algebra.subset_adjoin (Set.mem_singleton θ)))

theorem ring_le_adjoin {θ : Ω} {G : Polynomial Ω} (hG : S.IsStandard θ G) :
    S.R ≤ (IntermediateField.adjoin k (insert θ (Set.range (translatedCoordinate S)))).toSubalgebra.restrictScalars (valuationRing k w) := by
  rw [hG.2.2.2.2.2]
  refine center_le_field (sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_))
  · rintro z (rfl | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨none, rfl⟩)
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨some i, rfl⟩)
  · rintro z rfl
    exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)

theorem extensionBase_le_adjoin {θ : Ω} {G : Polynomial Ω} (hG : S.IsStandard θ G) {f : Ω} (hf : f ∈ l) :
    f ∈ IntermediateField.adjoin k (insert θ (Set.range (translatedCoordinate S))) := by
  obtain ⟨g, hg, h, hh, -, rfl⟩ := S.exists_div hf
  exact div_mem (ring_le_adjoin S hG hg) (ring_le_adjoin S hG hh)

theorem localRing_le_one {ζ θ θ1 x0' : Ω} {x' : Fin S.r → Ω} (hζ : w ζ = 1) (hx0 : w x0' ≤ 1)
    (hx : ∀ i, w (x' i) < 1) (hθ : w θ ≤ 1) (hθ1 : w θ1 ≤ 1) :
    ∀ f ∈ center w (ZeroTypeCondition (k := k) w x0' x' ζ ⊔ Algebra.adjoin (valuationRing k w) (insert θ (insert θ1 (Set.range (translatedCoordinate S))))),
      w f ≤ 1 :=
  center_le_one (sup_adjoin_le_one (torsion_le_one hζ hx0 hx) (by
    rintro z (rfl | rfl | ⟨i, rfl⟩)
    exacts [hθ, hθ1, S.le_one (translate_mem S i)]))

theorem adjoinBase_le (θ θ1 : Ω) :
    Algebra.adjoin (valuationRing k w) (insert θ1 (Set.range (translatedParameter S 0 0))) ≤
      Algebra.adjoin (valuationRing k w) (insert θ (insert θ1 (Set.range (translatedCoordinate S)))) := by
  refine Algebra.adjoin_le ?_
  rintro z (rfl | ⟨i, rfl⟩)
  · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · rcases i with _ | (i | i)
    · exact zero_mem _
    · exact zero_mem _
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨some (Sum.inr i), rfl⟩))

theorem baseRing_sup_le (ζ θ θ1 x0' : Ω) (x' : Fin S.r → Ω) :
    center w (Algebra.adjoin (valuationRing k w) (insert θ1 (Set.range (translatedParameter S 0 0)))) ⊔ ZeroTypeCondition (k := k) w x0' x' ζ ≤
      center w (ZeroTypeCondition (k := k) w x0' x' ζ ⊔ Algebra.adjoin (valuationRing k w) (insert θ (insert θ1 (Set.range (translatedCoordinate S))))) :=
  sup_le (center_mono ((adjoinBase_le S θ θ1).trans le_sup_right)) (le_sup_left.trans (le_center _))

theorem baseRing_le_extension (θ1 x0' : Ω) (x' : Fin S.r → Ω) :
    center w (Algebra.adjoin (valuationRing k w) (insert θ1 (Set.range (translatedParameter S 0 0)))) ≤
      (IntermediateField.adjoin k (insert θ1 (Set.range (translatedParameter S x0' x')))).toSubalgebra.restrictScalars (valuationRing k w) := by
  refine center_le_field (Algebra.adjoin_le ?_)
  rintro z (rfl | ⟨i, rfl⟩)
  · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  · rcases i with _ | (i | i)
    · exact zero_mem (IntermediateField.adjoin k (insert θ1 (Set.range (translatedParameter S x0' x'))))
    · exact zero_mem (IntermediateField.adjoin k (insert θ1 (Set.range (translatedParameter S x0' x'))))
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨some (Sum.inr i), rfl⟩)

theorem pPrimaryPart_le_extension (θ1 x0' : Ω) (x' : Fin S.r → Ω) :
    PositiveTypeCondition (k := k) w x0' x' ≤
      (IntermediateField.adjoin k (insert θ1 (Set.range (translatedParameter S x0' x')))).toSubalgebra.restrictScalars (valuationRing k w) := by
  refine Algebra.adjoin_le ?_
  rintro z (rfl | ⟨i, rfl⟩)
  · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨none, rfl⟩)
  · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨some (Sum.inl i), rfl⟩)

theorem essFiniteType_extension (θ1 x0' : Ω) (x' : Fin S.r → Ω) :
    Algebra.EssFiniteType k (IntermediateField.adjoin k (insert θ1 (Set.range (translatedParameter S x0' x')))) := by
  have hfin : (insert θ1 (Set.range (translatedParameter S x0' x'))).Finite := (Set.finite_range _).insert θ1
  exact IntermediateField.essFiniteType_iff.2 ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩

theorem isIntegral_extension {θ1 x0' : Ω} {x' : Fin S.r → Ω} {π' : k} {Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X]}
    (hG : Gt.Monic) (hθ1 : (specialization Gt (translatedParameter S 0 0)).eval θ1 = 0) (hx0 : ∀ i, x' i ≠ 0)
    (hprod : x0' * ∏ i, x' i = algebraMap k Ω π') :
    ∀ a ∈ IntermediateField.adjoin k (insert θ1 (Set.range (translatedParameter S x0' x'))),
      IsIntegral (IntermediateField.adjoin k (Set.range fun i : S.Index => translatedParameter S x0' x' (some i))) a := by
  set F := IntermediateField.adjoin k (Set.range fun i : S.Index => translatedParameter S x0' x' (some i)) with hF
  have hx'F : ∀ i, x' i ∈ F := fun i => IntermediateField.subset_adjoin k _ ⟨Sum.inl i, rfl⟩
  have hx0F : x0' ∈ F := by
    have hp : (∏ i, x' i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
    have : x0' = algebraMap k Ω π' / ∏ i, x' i := by rw [← hprod, mul_div_cancel_right₀ _ hp]
    rw [this]
    exact div_mem (IntermediateField.algebraMap_mem F π') (prod_mem fun i _ => hx'F i)
  refine isIntegral_adjoin _ _ ?_
  rintro z (rfl | ⟨o, rfl⟩)
  · refine isIntegral_root F Gt (translatedParameter S 0 0) hG ?_ hθ1
    rintro (_ | (i | i))
    · exact zero_mem F
    · exact zero_mem F
    · exact IntermediateField.subset_adjoin k _ ⟨Sum.inr i, rfl⟩
  · rcases o with _ | i
    · exact PotentialDecrease.isIntegral_of_mem hx0F
    · exact PotentialDecrease.isIntegral_of_mem (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction
