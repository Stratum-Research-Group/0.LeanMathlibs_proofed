import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.CenterIdealMembership
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SimpleAdjunctionBound
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RationalRankResidueDegree
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.SemistableReductionExistence
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuationCharts Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.LocalUniformization.ValuationSubringAdjoin

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_chart_normalForm [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [IsAlgClosed Ω] (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (K : IntermediateField k Ω) (r c s : ℕ) (π : k) (x0 : Ω) (x : Fin r → Ω) (y : Fin c → Ω) (W : Fin s → Ω)
    (θ : Ω) (G : Polynomial Ω)
    (hK : K = adjoin k (insert θ (Set.range (Sum.elim x (Sum.elim y W)))))
    (hπ0 : π ≠ 0) (hπ1 : w (algebraMap k Ω π) < 1) (hprod : x0 * ∏ i, x i = algebraMap k Ω π) (hx0 : w x0 < 1)
    (hx : ∀ i, w (x i) < 1) (hy : ∀ j, w (y j) < 1) (hxi : IsValueIndependent k w x) (hWi : IsResidueAlgIndependent k w W) (hGm : G.Monic)
    (hGc : ∀ n, G.coeff n ∈ Algebra.adjoin (valuationRing k w) (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))
    (hG0 : G.eval θ = 0) (hG1 : w ((derivative G).eval θ) = 1)
    (hr : r = rationalRank k (restrict w K)) (hs : s = residueTranscendenceDegree k (restrict w K))
    (hdim : ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K) :
    ∃ C : MonomialChart w K,
      C.R = center w (Algebra.adjoin (valuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))) ∧
      C.HasCoordinatesXY x y ∧ C.HasUniformizer π x0 := by
  classical
  have hw : trivialValuation k Ω w := Or.inr hg
  have hA := ValuedFieldExtensions.AlgebraicallyClosedValuedField.rationalRank_add_residueTrdeg_le hw
  set t : Fin r ⊕ Fin c ⊕ Fin s → Ω := Sum.elim x (Sum.elim y W) with ht
  set B₀ : Subalgebra (valuationRing k w) Ω := Algebra.adjoin (valuationRing k w) (insert x0 (Set.range t)) with hB₀
  set Kt : IntermediateField k Ω := adjoin k (Set.range t) with hKt
  have hW1 : ∀ l, w (W l) ≤ 1 := fun l => (ResidueIndependence.eq_one hWi l).le
  have hB₀1 : ∀ f ∈ B₀, w f ≤ 1 := adjoin_le_one (by
    rintro a (rfl | ⟨(i | j | l), rfl⟩)
    exacts [hx0.le, (hx i).le, (hy j).le, hW1 l])
  have htKt : ∀ i, t i ∈ Kt := fun i => subset_adjoin k _ ⟨i, rfl⟩
  have hxKt : ∀ i, x i ∈ Kt := fun i => htKt (Sum.inl i)
  have hWKt : ∀ l, W l ∈ Kt := fun l => htKt (Sum.inr (Sum.inr l))
  have hx0Kt : x0 ∈ Kt := by
    have hp0 : ∏ i, x i ≠ 0 := fun h => by
      rw [h, mul_zero] at hprod
      exact hπ0 ((map_eq_zero _).1 hprod.symm)
    rw [eq_div_of_mul_eq hp0 hprod]
    exact Kt.div_mem (Kt.algebraMap_mem _) (prod_mem fun i _ => hxKt i)
  have hadj : adjoin k (insert x0 (Set.range t)) = Kt :=
    le_antisymm (adjoin_le_iff.2 (Set.insert_subset hx0Kt (subset_adjoin k _)))
      (adjoin.mono _ _ _ (Set.subset_insert _ _))
  have hAff : IsAffine w Kt B₀ :=
    ⟨Subalgebra.fg_def.2 ⟨_, (Set.finite_range t).insert x0, rfl⟩, hB₀1,
      isFractionRing_iff.2 (by rw [hB₀, adjoin_algebraAdjoin, hadj])⟩
  have hB₀Kt : ∀ f ∈ B₀, f ∈ Kt := fun f hf => hAff.le hf
  have hKsup : K = Kt ⊔ k⟮θ⟯ := by rw [hK, Set.insert_eq, adjoin_union, sup_comm]
  have hle : Kt ≤ K := by rw [hKsup]; exact le_sup_left
  have hKfin : Algebra.EssFiniteType k K := by
    rw [hK]; exact essFiniteType_iff.2 (fg_adjoin_of_finite ((Set.finite_range t).insert θ))
  have hKtfin : Algebra.EssFiniteType k Kt := essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_range t))
  have hθint : IsIntegral Kt θ := by
    obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts G).1
      ((Polynomial.lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hB₀Kt _ (hGc n)⟩, rfl⟩ :
        G ∈ Polynomial.lifts (algebraMap Kt Ω))
    exact ⟨Q, monic_of_injective (algebraMap Kt Ω).injective (by rw [hQ]; exact hGm),
      by rw [← eval_map, hQ]; exact hG0⟩
  have hθ1 : w θ ≤ 1 := valuation_le_one_of_monic_aeval_eq_zero hGm (fun i => hB₀1 _ (hGc i)) hG0
  have hmono := (ValuedFieldExtensions.AlgebraicallyClosedValuedField.ramificationIndex_mul_inertiaDegree_le hw Kt K hle).2.1 hKfin
  have hrt : r = rationalRank k (restrict w Kt) :=
    le_antisymm (Desingularization.SemistableReduction.RegularModels.ChartExpansion.AbhyankarInequality.le_rationalRank hw hA hKtfin hxKt hxi) (hr ▸ hmono.1)
  have hst : s = residueTranscendenceDegree k (restrict w Kt) :=
    le_antisymm (Desingularization.SemistableReduction.RegularModels.ChartExpansion.AbhyankarInequality.le_residueTrdeg hw hA hKtfin hWKt hWi) (hs ▸ hmono.2)
  have htr : Algebra.trdeg k Kt = Algebra.trdeg k K := Desingularization.SemistableReduction.RegularModels.ChartExpansion.AffineChartGluing.trdeg_eq_of_isIntegral hle (fun a ha => by
    rw [hKsup] at ha
    obtain ⟨P, -, rfl⟩ := AdditiveCurves.SeparableValuationBounds.mem_sup_adjoin_simple hθint ha
    exact AdditiveCurves.SeparableValuationBounds.isIntegral_aeval hθint P)
  have hmemB₀ : ∀ a ∈ insert x0 (Set.range t), a ∈ center w B₀ := fun a ha => le_center _ (Algebra.subset_adjoin ha)
  have hgen : ∀ i, initialGenerators x0 x y i ∈ center w B₀ ∧ w (initialGenerators x0 x y i) < 1 := by
    rintro (_ | i | j)
    · exact ⟨hmemB₀ _ (Or.inl rfl), hx0⟩
    · exact ⟨hmemB₀ _ (Or.inr ⟨Sum.inl i, rfl⟩), hx i⟩
    · exact ⟨hmemB₀ _ (Or.inr ⟨Sum.inr (Sum.inl j), rfl⟩), hy j⟩
  have hWB₀ : ∀ l, W l ∈ center w B₀ := fun l => hmemB₀ _ (Or.inr ⟨Sum.inr (Sum.inr l), rfl⟩)
  have hsub : B₀ ≤ Algebra.adjoin (valuationRing k w) (Set.range (initialGenerators x0 x y) ∪ Set.range W) := Algebra.adjoin_mono (by
    rintro a (rfl | ⟨(i | j | l), rfl⟩)
    · exact Or.inl ⟨Sum.inl (), rfl⟩
    · exact Or.inl ⟨Sum.inr (Sum.inl i), rfl⟩
    · exact Or.inl ⟨Sum.inr (Sum.inr j), rfl⟩
    · exact Or.inr ⟨l, rfl⟩)
  have key0 : ∀ f ∈ center w B₀, w f < 1 → initialIdealCenter (center w B₀) (initialGenerators x0 x y) f := by
    rintro _ ⟨g, hgB, h, hh, h1, rfl⟩ hlt
    rw [map_div₀, h1, div_one] at hlt
    obtain ⟨g₀, hg₀, hI⟩ := ideal_restrict (R := center w B₀) (initialGenerators x0 x y) (S := Set.range W) (fun i => (hgen i).1)
      (by rintro _ ⟨l, rfl⟩; exact hWB₀ l) g (hsub hgB)
    have h2 : w (g - g₀) < 1 := hI.lt_one (center_le_one hB₀1) (fun i => (hgen i).2)
    have h3 : w g₀ < 1 := by
      rw [show g₀ = g - (g - g₀) by ring]; exact w.map_sub_lt hlt h2
    have h4 : initialIdealCenter (center w B₀) (initialGenerators x0 x y) g := by
      rw [show g = (g - g₀) + g₀ by ring]
      exact hI.add (mem_centerIdeal_of_valuation_lt _ hWi hWB₀ hg₀ h3)
    rw [div_eq_inv_mul]
    exact h4.mul_left (inv_mem_center (le_center _ hh) h1)
  obtain ⟨S₀, hS₀R, ⟨hS₀r, hS₀c, hS₀x, hS₀y⟩, hS₀π, hS₀x0⟩ := ValuationCharts.ChartConstruction.exists_chart hg Kt B₀ r c s π x0 x y W hAff hπ0 hπ1 hprod
    (hgen (Sum.inl ())) (fun i => hgen (Sum.inr (Sum.inl i))) (fun j => hgen (Sum.inr (Sum.inr j))) hWB₀ key0 hxi hWi
    hrt hst (by rw [htr]; exact hdim)
  have hGS₀ : ∀ i, G.coeff i ∈ S₀.R := fun i => by rw [hS₀R]; exact le_center _ (hGc i)
  obtain ⟨h, hh⟩ : ∃ h, IsMinimalOverResidueField w S₀.R θ h := by
    rcases ValuationCharts.ChartConstruction.residue_dichotomy Kt S₀ θ hθ1 with ⟨-, hT⟩ | hh
    · have := hT G hGS₀ (by rw [hG0]; simp) G.natDegree
      rw [hGm.coeff_natDegree, map_one] at this
      exact absurd this (lt_irrefl _)
    · exact hh
  set R' : Subalgebra (valuationRing k w) Ω :=
    center w (S₀.R ⊔ Algebra.adjoin (valuationRing k w) (insert θ ((∅ : Finset Ω) : Set Ω))) with hR'
  have hS₀R' : S₀.R ≤ R' := le_sup_left.trans (le_center _)
  have hθR' : θ ∈ R' := le_center _ ((le_sup_right : _ ≤ S₀.R ⊔ _) (Algebra.subset_adjoin (Or.inl rfl)))
  have hR'1 : ∀ f ∈ R', w f ≤ 1 := center_le_one (sup_adjoin_le_one (fun f hf => S₀.le_one hf) (by
    rintro z (rfl | hz)
    · exact hθ1
    · simp at hz))
  have hgenR' : ∀ i, initialGenerators x0 x y i ∈ R' := fun i => hS₀R' (by rw [hS₀R]; exact (hgen i).1)
  have hold : ∀ i, initialIdealCenter R' (initialGenerators x0 x y) (S₀.baseCoordinatesXY i) := by
    rintro (_ | i | j)
    · show initialIdealCenter R' (initialGenerators x0 x y) S₀.x0
      rw [hS₀x0]; exact initialIdealCenter.generator (z := initialGenerators x0 x y) (Sum.inl ())
    · show initialIdealCenter R' (initialGenerators x0 x y) (S₀.x i)
      rw [hS₀x]; exact initialIdealCenter.generator (z := initialGenerators x0 x y) (Sum.inr (Sum.inl _))
    · show initialIdealCenter R' (initialGenerators x0 x y) (S₀.y j)
      rw [hS₀y]; exact initialIdealCenter.generator (z := initialGenerators x0 x y) (Sum.inr (Sum.inr _))
  have hmax : ∀ f ∈ S₀.R, w f < 1 → initialIdealCenter R' (initialGenerators x0 x y) f := fun f hf h1 =>
    (S₀.xy_mem_ideal hf h1).trans hS₀R' hold
  have hhθ : initialIdealCenter R' (initialGenerators x0 x y) (h.eval θ) :=
    mem_centerIdeal_of_residue_minimal _ hS₀R' hR'1 (center_center _) hmax hθR' hGS₀ hG0 hG1 hh
  obtain ⟨C, hCR, hCxy, hCπ⟩ := ValuationCharts.ChartConstruction.algebraic_extension hg Kt K S₀ ∅ θ h r c π x0 x y R'
    (by rw [hKsup]; simp) rfl hθ1 (by simp) hπ0 hπ1 hprod ⟨hgenR' (Sum.inl ()), hx0⟩
    (fun i => ⟨hgenR' (Sum.inr (Sum.inl i)), hx i⟩) (fun j => ⟨hgenR' (Sum.inr (Sum.inr j)), hy j⟩) (by simp) hold hh hhθ
    hxi hr (by rw [S₀.s_eq, ← hst, hs]) (by rw [S₀.s_eq, ← hst]; exact hdim)
  refine ⟨C, ?_, hCxy, hCπ⟩
  rw [hCR, hR', hS₀R, center_sup_center, hB₀, ← Algebra.adjoin_union]
  congr 2
  ext a; simp [or_comm, or_assoc, or_left_comm]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
