import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialTaylorExpansion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldCompletionInclusions
open scoped NNReal IntermediateField
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem isRankOneFunctionFieldValuation_and_isThick_of_dense_adjoin (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) (c ζ : Ω) (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → Ω)
    (κS κ1 : Subfield Ω) (l1 : IntermediateField κ1 Ω) (G : Finset Ω)
    (hcl : c ∈ σ.l) (hζL : ζ ∈ (σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω))
    (hxI : Desingularization.MultiplicativelyIndependentValues w xn) (hxlt : ∀ k, w (xn k) < 1)
    (hxnL : ∀ k, xn k ∈ (σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω))
    (hbd : ∀ i, ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℤ), Sp.boundary p w i = (∏ k, xn k ^ A k) * ζ ^ B)
    (hU : ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℕ) (B : ℤ), σ.U - c = (∏ k, xn k ^ A k) * ζ ^ B)
    (hκS : ∀ x ∈ κS, x ∈ adicCompletion w Sp.ambientSubring) (hWS : ∀ k, ((Sp.W k : Sp.S) : Ω) ∈ κS)
    (hres : ∀ f ∈ adicCompletion w Sp.ambientSubring, ∃ g ∈ κS, w (f - g) < 1)
    (hκ1S : κ1 ≤ κS) (htv1 : IsTriviallyValued w κ1) (hg1 : ∀ a ∈ σ.κ, ∃ b ∈ κ1, w (a - b) < 1)
    (hg2 : ∀ b ∈ κ1, ∃ a ∈ σ.κ, w (a - b) < 1)
    (hG : (κS : Set Ω) = (IntermediateField.adjoin κ1 (G : Set Ω) : Set Ω))
    (hl1 : (l1 : Set Ω) = (IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪
      Set.range (fun i => ((Sp.y i : Sp.S) : Ω))) : Set Ω))
    (hTAY : ∀ f ∈ adicCompletion w Sp.ambientSubring, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ Algebra.adjoin κS (Set.range (Sp.boundary p w) ∪
      Set.range (fun i => ((Sp.y i : Sp.S) : Ω))), w (f - g) < ε) :
    Desingularization.IsRankOneFunctionFieldValuation κ1 (Desingularization.restrict w l1) ∧ ThickLocalUniformization.IsThick p (Desingularization.restrict w l1) ∧ Algebra.trdeg κ1 l1 + 1 = (n₀ : Cardinal) ∧
      PBasisAndFrobeniusFiniteness.HasPDegree p l1.toSubfield (Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c + Sp.s) := by
  classical
  obtain ⟨K0, hK0⟩ := hK
  set F := valuationClosure w K0 with hFdef
  set M : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯ with hM
  set y : Fin Sp.c → Ω := fun i => ((Sp.y i : Sp.S) : Ω) with hy
  set L : Subfield Ω := l1.toSubfield with hL
  have hmemF : ∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K₀, w (x - c) < ε) → x ∈ F := fun x hx =>
    (mem_valuationClosure w).2 fun ε hε => by
      obtain ⟨c, hc, h⟩ := hx ε hε
      exact ⟨c, by rw [← SetLike.mem_coe, hK0]; exact hc, h⟩
  have hlF : ∀ x ∈ σ.l, x ∈ F := fun x hx => hmemF x fun ε hε => σ.inF x hx ε hε
  have hUF : σ.U ∈ F := hmemF _ σ.Uin
  have hκF : ∀ x : σ.κ, algebraMap σ.κ Ω x ∈ F := fun x => hlF _ (σ.l.algebraMap_mem x)
  have hMF : ∀ x ∈ M, x ∈ F := by
    have : M ≤ F.toIntermediateField hκF := sup_le (fun x hx => hlF x hx)
      (IntermediateField.adjoin_simple_le_iff.2 hUF)
    exact fun x hx => this hx
  have hhat : adicCompletion w Sp.ambientSubring ⊆ F :=
    ExchangeFieldConditions.adicCompletion_subset_valuationClosure K0 Sp.ambientSubring (fun g hg => hlF g (ExchangeFieldConditions.mem_of_mem_ambientSubring Sp hg))
  have hgen : ∀ x ∈ (κS : Set Ω) ∪ Set.range xn ∪ Set.range y, x ∈ l1 := by
    intro x hx
    rw [← SetLike.mem_coe, hl1]; exact IntermediateField.subset_adjoin _ _ hx
  have hκ1F : ∀ x : κ1, algebraMap κ1 Ω x ∈ F := fun x => hhat (hκS _ (hκ1S x.2))
  have hl1F : ∀ x ∈ l1, x ∈ F := by
    have : IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪ Set.range y) ≤ F.toIntermediateField hκ1F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x ((hx | ⟨k, rfl⟩) | ⟨i, rfl⟩)
      · exact hhat (hκS x hx)
      · exact hMF _ (hxnL k)
      · exact hlF _ ((Sp.y i : Sp.S) : σ.l).2
    intro x hx
    have hx' : x ∈ (l1 : Set Ω) := hx
    rw [hl1] at hx'
    exact this hx'
  have hζF : ζ ∈ F := hMF _ hζL
  set LL : IntermediateField κ1 Ω := l1 ⊔ κ1⟮ζ⟯ with hLL
  have hl1LL : ∀ x ∈ l1, x ∈ LL := fun x hx => (le_sup_left : l1 ≤ LL) hx
  have hζLL : ζ ∈ LL := (le_sup_right : κ1⟮ζ⟯ ≤ LL) (IntermediateField.mem_adjoin_simple_self _ _)
  have hxLL : ∀ k, xn k ∈ LL := fun k => hl1LL _ (hgen _ (Or.inl (Or.inr ⟨k, rfl⟩)))
  have hyLL : ∀ i, y i ∈ LL := fun i => hl1LL _ (hgen _ (Or.inr ⟨i, rfl⟩))
  have hbdLL : ∀ i, Sp.boundary p w i ∈ LL := fun i => by
    obtain ⟨A, B, h⟩ := hbd i
    rw [h]; exact mul_mem (prod_mem fun k _ => pow_mem (hxLL k) _) (zpow_mem hζLL _)
  have hpolyLL : ∀ g ∈ Algebra.adjoin κS (Set.range (Sp.boundary p w) ∪ Set.range y), g ∈ LL.toSubfield := by
    intro g hg
    refine mem_of_mem_algebra_adjoin_of_subset κS (fun x hx => hl1LL _ (hgen _ (Or.inl (Or.inl hx)))) _ ?_ hg
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hbdLL i
    · exact hyLL i
  have hringLL : ∀ g ∈ Sp.ambientSubring, g ∈ valuationClosure w LL.toSubfield := by
    intro g hg
    refine (mem_valuationClosure w).2 fun ε hε => ?_
    obtain ⟨q, hq, hgq⟩ := hTAY g (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.mem_adicCompletion_of_mem _ hg) ε hε
    exact ⟨q, hpolyLL q hq, hgq⟩
  have hTay : ∀ x ∈ σ.l, x ∈ valuationClosure w LL.toSubfield := by
    intro x hx
    obtain ⟨_, _, hfr, -⟩ := Sp.regm
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Sp.S) (⟨x, hx⟩ : σ.l)
    have e : x = (((a : Sp.S) : σ.l) : Ω) / (((b : Sp.S) : σ.l) : Ω) := by
      have := congrArg (fun z : σ.l => (z : Ω)) hab
      simp only [IntermediateField.coe_div] at this
      exact this.symm
    rw [e]
    exact div_mem (hringLL _ (Subalgebra.mem_map.2 ⟨_, a.2, rfl⟩)) (hringLL _ (Subalgebra.mem_map.2 ⟨_, b.2, rfl⟩))
  have hULL : σ.U ∈ valuationClosure w LL.toSubfield := by
    obtain ⟨A, B, hUc⟩ := hU
    have e : σ.U = c + (∏ k, xn k ^ A k) * ζ ^ B := by rw [← hUc]; ring
    rw [e]
    exact add_mem (hTay c hcl) (le_valuationClosure w _ (mul_mem (prod_mem fun k _ => pow_mem (hxLL k) _) (zpow_mem hζLL _)))
  have hκLL : ∀ x : σ.κ, algebraMap σ.κ Ω x ∈ valuationClosure w LL.toSubfield := fun x =>
    hTay _ (IntermediateField.algebraMap_mem σ.l x)
  have hMLL : ∀ x ∈ M, x ∈ valuationClosure w LL.toSubfield := by
    have : M ≤ (valuationClosure w LL.toSubfield).toIntermediateField hκLL :=
      sup_le (fun x hx => hTay x hx) (IntermediateField.adjoin_simple_le_iff.2 hULL)
    exact fun x hx => this hx
  have hMemValuationClosure : ∀ x ∈ K0, x ∈ valuationClosure w M.toSubfield := fun x hx => by
    have hx' : x ∈ K₀ := by rw [← hK0]; exact hx
    exact (mem_valuationClosure w).2 (σ.dense x hx')
  have hFLL : ∀ x ∈ F, x ∈ valuationClosure w LL.toSubfield := fun x hx =>
    ExchangeFieldConditions.mem_valuationClosure_trans M.toSubfield LL.toSubfield hMLL x (ExchangeFieldConditions.mem_valuationClosure_trans K0 M.toSubfield hMemValuationClosure x hx)
  have hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  obtain ⟨e, he⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p σ.κ σ.ffin).1
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat σ.l
  have hlp : PBasisAndFrobeniusFiniteness.HasPDegree p σ.l (e + d) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ σ.l e d he hd
  have hN := NextFieldConditions.rationalRank_add_numParams_add_numResidueCoords_le σ Sp hlp
  have hn : PBasisAndFrobeniusFiniteness.HasPDegree p F (e + d + 1) := NextFieldConditions.hasPDegree_valuationClosure_add_trdeg hΩ K0 hK0 σ he hd
  obtain ⟨j0, hj0, hm⟩ := exists_hasPDegree_adjoin_le_rationalRank_add Sp κS κ1 l1 xn hκS hWS hres hκ1S hl1
  set C : Subfield Ω := Subfield.closure ((L : Set Ω) ∪ {ζ}) with hCdef
  have hkC : ∀ x : κ1, algebraMap κ1 Ω x ∈ C := fun x =>
    Subfield.subset_closure (Or.inl (IntermediateField.algebraMap_mem _ x))
  have hLC : LL ≤ C.toIntermediateField hkC :=
    sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
      (IntermediateField.adjoin_simple_le_iff.2 (Subfield.subset_closure (Or.inr rfl)))
  have hCL : C = LL.toSubfield := by
    refine le_antisymm ?_ (fun x hx => hLC hx)
    rw [hCdef, Subfield.closure_le]
    rintro x (hx | hx)
    · exact hl1LL x hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hζLL
  have hdense : ThickLocalUniformization.InValuationClosure w ((valuationClosure w F : Subfield Ω) : Set Ω) (C : Set Ω) := fun x hx =>
    (mem_valuationClosure w).1 (ExchangeFieldConditions.mem_valuationClosure_trans F C (fun z hz => by rw [hCL]; exact hFLL z hz) x hx)
  have hLF : L ≤ valuationClosure w F := fun x hx => le_valuationClosure w F (hl1F x hx)
  have hFF : F = valuationClosure w F := le_antisymm (le_valuationClosure w F) (valuationClosure_le w F F (fun x hx => hx) (isClosedForValuation_valuationClosure w K0))
  have hn' : PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w F) (e + d + 1) := hFF ▸ hn
  have hb := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeEqAndTranscendentalOfDense_of_prime p Ω w hΩ L (valuationClosure w F) ζ (e + d + 1) j0 hLF (le_valuationClosure w F hζF)
    (isClosedForValuation_valuationClosure w F) hdense hn' hm (by omega)
  have hc := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.thickOfDenseAdjoin_of_prime p Ω w hΩ L (valuationClosure w F) ζ (e + d + 1) j0 hLF (le_valuationClosure w F hζF)
    (isClosedForValuation_valuationClosure w F) hdense hn' hm hb.1
  have hj0e : j0 = Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c + Sp.s := by omega
  have hSL : ∀ x ∈ κS, x ∈ l1 := fun x hx => hgen _ (Or.inl (Or.inl hx))
  have hxL : ∀ k, xn k ∈ l1 := fun k => hgen _ (Or.inl (Or.inr ⟨k, rfl⟩))
  have hyL : ∀ i, y i ∈ l1 := fun i => hgen _ (Or.inr ⟨i, rfl⟩)
  have hvff : Desingularization.IsRankOneFunctionFieldValuation κ1 (Desingularization.restrict w l1) := by
    set s : Finset Ω := G ∪ Finset.univ.image xn ∪ Finset.univ.image y with hs
    refine ⟨?_, ?_, ?_⟩
    · refine IntermediateField.essFiniteType_iff.2 ⟨s, le_antisymm ?_ ?_⟩
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        simp only [hs, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union,
          Finset.mem_coe, Set.mem_range] at hx
        rcases hx with (hx | ⟨k, rfl⟩) | ⟨i, rfl⟩
        · apply hSL
          have : x ∈ (κS : Set Ω) := by rw [hG]; exact IntermediateField.subset_adjoin _ _ hx
          exact this
        · exact hxL k
        · exact hyL i
      · intro x hx
        have hx' : x ∈ (l1 : Set Ω) := hx
        rw [hl1] at hx'
        revert hx'
        refine fun hx' => (IntermediateField.adjoin_le_iff.2 ?_) hx'
        rintro x ((hx | ⟨k, rfl⟩) | ⟨i, rfl⟩)
        · have hx' : x ∈ (κS : Set Ω) := hx
          rw [hG, coe_adjoin_eq_closure_union] at hx'
          refine (Subfield.closure_le (t := (IntermediateField.adjoin κ1 (s : Set Ω)).toSubfield)).2
            (Set.union_subset ?_ ?_) hx'
          · intro z hz
            exact IntermediateField.algebraMap_mem (IntermediateField.adjoin κ1 (s : Set Ω)) (⟨z, hz⟩ : κ1)
          · intro z hz
            apply IntermediateField.subset_adjoin
            simp [hs, hz]
        · apply IntermediateField.subset_adjoin
          simp [hs]
        · apply IntermediateField.subset_adjoin
          simp [hs]
    · intro c hc
      show w (c : Ω) = 1
      exact htv1 c (fun h => hc (Subtype.ext h))
    · have hr := NextFieldConditions.rationalRank_pos σ.l σ.vff
      refine ⟨⟨xn ⟨0, hr⟩, hxL _⟩, ?_, ?_⟩
      · show w (xn ⟨0, hr⟩) ≠ 0
        exact (Valuation.ne_zero_iff w).2 (hxI.1 _)
      · show w (xn ⟨0, hr⟩) ≠ 1
        exact (hxlt _).ne
  have htr : Algebra.trdeg κ1 l1 + 1 = (n₀ : Cardinal) := by
    have : Algebra.EssFiniteType κ1 l1 := hvff.1
    have : CharP κ1 p := κ1.subtype.charP κ1.subtype.injective p
    have : CharP l1 p := (algebraMap l1 Ω).charP (algebraMap l1 Ω).injective p
    let φ : σ.κ ≃+* κ1 := nearbyRingEquiv σ.triv htv1 hg1 (fun b hb => by
      obtain ⟨a, ha, h⟩ := hg2 b hb
      exact ⟨a, ha, h⟩)
    have hke : PBasisAndFrobeniusFiniteness.HasPDegree p κ1 e := AbsoluteCoordinatePBasis.hasPDegree_of_ringEquiv φ he
    obtain ⟨d', hd'⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat l1
    have h1 : PBasisAndFrobeniusFiniteness.HasPDegree p l1 (e + d') := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p _ _ e d' hke hd'
    have hm2 : j0 = e + d := by omega
    have h2 : PBasisAndFrobeniusFiniteness.HasPDegree p l1 (e + d) := hm2 ▸ hm
    have heq := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p l1 (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p _ _ h1)).2 _ _ h1 h2
    have hdd : d' = d := by omega
    rw [hd', hdd]
    have htr := σ.trdeg
    rw [hd] at htr
    exact htr
  exact ⟨hvff, hc.1, htr, hj0e ▸ hm⟩

theorem isThick_foldBaseField [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) (hC : RamifiedStepData p w σ j a rc) :
    ThickLocalUniformization.IsThick p (Desingularization.restrict w rc.l1) := by
  obtain ⟨-, -, -, -, -, hcl, -, -, -, -, hν, hVI, hlt, hxn, hbd, hU, hκSh, hWκ, happ, hκ1S, hTV1, -, hg1, hg2, ⟨G, hG⟩,
    hl1, -⟩ := hC
  have hUL : σ.U ∈ (σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω) :=
    (le_sup_right : σ.κ⟮σ.U⟯ ≤ σ.l ⊔ σ.κ⟮σ.U⟯) (IntermediateField.mem_adjoin_simple_self σ.κ σ.U)
  have hlL : ∀ x ∈ σ.l, x ∈ (σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω) := fun x hx =>
    (le_sup_left : σ.l ≤ σ.l ⊔ σ.κ⟮σ.U⟯) hx
  have hζL : rc.ζ ∈ (σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω) := by
    obtain ⟨ν', hν'⟩ := hν
    rw [hν']
    exact div_mem (pow_mem (sub_mem hUL (hlL _ hcl)) _)
      (prod_mem fun i _ => zpow_mem (hlL _ ((rc.Sp.x i : rc.Sp.S) : σ.l).2) _)
  have hxnL : ∀ k, rc.xn k ∈ (σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω) := by
    intro k
    obtain ⟨a', b', h⟩ := hxn k
    rw [h]
    exact mul_mem (prod_mem fun i _ => zpow_mem (hlL _ ((rc.Sp.x i : rc.Sp.S) : σ.l).2) _)
      (zpow_mem (sub_mem hUL (hlL _ hcl)) _)
  have hTAY := chartCompletionApproxByPolynomials (p := p) Ω w hc σ.κ σ.l σ.ffin σ.triv σ.vff σ.thick rc.Sp rc.κS hκSh happ
  exact (isRankOneFunctionFieldValuation_and_isThick_of_dense_adjoin hc hK σ rc.Sp rc.c rc.ζ rc.xn rc.κS rc.κ1 rc.l1 G hcl hζL hVI hlt hxnL hbd
    (by obtain ⟨A, B, -, h⟩ := hU; exact ⟨A, B, h⟩) hκSh hWκ happ hκ1S hTV1 hg1 hg2 hG hl1 hTAY).2.1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
