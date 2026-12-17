import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.FunctionFieldMap
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.EtaleChartDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.LevelIdeals.FunctionFieldMaps

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B B' : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
  {F : FunctionFieldFormOver g B' K} {L : FunctionFieldFormOver g B K}

theorem functionFieldMap_prod_zpow (hU : FormLE F L) {r : ℕ} (e' : Fin r → F.FormFieldˣ) (e : Fin r → L.FormFieldˣ) (he : ∀ i, functionFieldMap hU (e' i) = e i)
    (a : Fin r → ℤ) : functionFieldMap hU ((∏ i, e' i ^ a i : F.FormFieldˣ) : F.FormField) = ((∏ i, e i ^ a i : L.FormFieldˣ) : L.FormField) := by
  have h1 : ∀ i, Units.map (functionFieldMap hU : F.FormField →* L.FormField) (e' i) = e i := fun i => Units.ext (he i)
  have h2 : Units.map (functionFieldMap hU : F.FormField →* L.FormField) (∏ i, e' i ^ a i) = ∏ i, e i ^ a i := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, h1]
  rw [← h2]
  rfl

theorem functionFieldMap_monomialTerm (hU : FormLE F L) {r : ℕ} (e' : Fin r → F.FormFieldˣ) (e : Fin r → L.FormFieldˣ) (he : ∀ i, functionFieldMap hU (e' i) = e i)
    (q : F.E × (Fin r → ℤ)) : functionFieldMap hU (monomialTerm e' q) = monomialTerm e (constantFieldMap hU q.1, q.2) := by
  unfold monomialTerm
  rw [map_mul, functionFieldMap_algebraMap, functionFieldMap_prod_zpow hU e' e he]

theorem functionFieldMap_mem_of_mem_adjoin (hU : FormLE F L) (S : Set F.FormField) (BL : Subalgebra L.valuation.integer L.FormField) (h : ∀ x ∈ S, functionFieldMap hU x ∈ BL) :
    ∀ x ∈ Algebra.adjoin F.valuation.integer S, functionFieldMap hU x ∈ BL := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => rw [functionFieldMap_algebraMap_integer]; exact BL.algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add]; exact BL.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact BL.mul_mem hx hy

theorem functionFieldMap_mem_restrictSubalgebra_iff (hU : FormLE F L) (A : Subalgebra g.vE.integer K) (x : F.FormField) : functionFieldMap hU x ∈ L.restrictSubalgebra A ↔ x ∈ F.restrictSubalgebra A := by
  show L.incl (functionFieldMap hU x) ∈ A ↔ F.incl x ∈ A
  rw [inclusion_functionFieldMap]

theorem isChartDefinedOverForm_of_adjoin_eq (hU : FormLE F L) (A : Subalgebra g.vE.integer K) (hLA : IsChartDefinedOverForm L A) (S : Set L.FormField)
    (hS : Algebra.adjoin L.valuation.integer S = L.restrictSubalgebra A) (hSubsetRange : ∀ x ∈ S, ∃ z : F.FormField, functionFieldMap hU z = x) :
    IsChartDefinedOverForm F A ∧ L.restrictSubalgebra A = Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (F.restrictSubalgebra A : Set F.FormField)) := by
  have hgen : L.restrictSubalgebra A = Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (F.restrictSubalgebra A : Set F.FormField)) := by
    apply le_antisymm
    · rw [← hS]
      apply Algebra.adjoin_le
      intro x hx
      have hxA : x ∈ L.restrictSubalgebra A := by rw [← hS]; exact Algebra.subset_adjoin hx
      obtain ⟨z, rfl⟩ := hSubsetRange x hx
      exact Algebra.subset_adjoin ⟨z, (functionFieldMap_mem_restrictSubalgebra_iff hU A z).1 hxA, rfl⟩
    · apply Algebra.adjoin_le
      rintro _ ⟨z, hz, rfl⟩
      exact (functionFieldMap_mem_restrictSubalgebra_iff hU A z).2 hz
  refine ⟨?_, hgen⟩
  show A = F.baseChangeSubalgebra (F.restrictSubalgebra A)
  apply le_antisymm
  · refine hLA.le.trans ?_
    show Algebra.adjoin g.vE.integer (L.incl '' (L.restrictSubalgebra A : Set L.FormField)) ≤ _
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (F.restrictSubalgebra A : Set F.FormField)) := by rw [← hgen]; exact hx
    clear hx
    show L.incl x ∈ F.baseChangeSubalgebra (F.restrictSubalgebra A)
    induction hx' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      rw [inclusion_functionFieldMap]
      exact Algebra.subset_adjoin ⟨z, hz, rfl⟩
    | algebraMap c =>
      have h1 : L.incl (algebraMap L.valuation.integer L.FormField c) = algebraMap g.vE.integer K ⟨((c : L.E) : g.Eb), c.2⟩ :=
        L.compat (c : L.E)
      rw [h1]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  · show Algebra.adjoin g.vE.integer (F.incl '' (F.restrictSubalgebra A : Set F.FormField)) ≤ _
    apply Algebra.adjoin_le
    rintro _ ⟨z, hz, rfl⟩
    exact hz

theorem isLogChart_of_functionFieldMap (hI : IsDiscreteValuationRingIntegerOfDiscrete.{u}) (hld : LinearIndepOverFieldFormOverSubfield.{u}) (hU : FormLE F L) (A : Subalgebra g.vE.integer K)
    (hch : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (F.restrictSubalgebra A)) (hgen : L.restrictSubalgebra A = Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (F.restrictSubalgebra A : Set F.FormField)))
    {r c d : ℕ} (e : Fin r → L.FormFieldˣ) (y : Fin c → L.FormField) (W : Fin d → L.FormField) (QL : Set (L.E × (Fin r → ℤ)))
    (a₀ : F.E × (Fin r → ℤ)) (e' : Fin r → F.FormFieldˣ) (y' : Fin c → F.FormField) (W' : Fin d → F.FormField) (QF : Set (F.E × (Fin r → ℤ)))
    (he : ∀ i, functionFieldMap hU (e' i) = e i) (hy : ∀ i, functionFieldMap hU (y' i) = y i) (hW : ∀ i, functionFieldMap hU (W' i) = W i)
    (hQ1 : ∀ q, q ∈ QF ↔ (constantFieldMap hU q.1, q.2) ∈ QL)
    (hQ2 : ∀ q ∈ QL, ∃ c' : L.valuation.integer, ∃ q' ∈ QF, q = ((c' : L.E) * constantFieldMap hU q'.1, q'.2))
    (hQ3 : IsPolytopeMonoid F.valuation QF)
    (hrad : monoidTermAlgebra (vk := F.valuation) e' QF y' W' ≤ F.restrictSubalgebra A → ∀ R ∈ spec (F.restrictSubalgebra A), radical R (F.uniformizerIdeal R) = radical R {monomialTerm e' a₀})
    (h : IsLogChart L.uniformizerIdeal (L.restrictSubalgebra A) e QL y W (constantFieldMap hU a₀.1, a₀.2)) :
    IsLogChart F.uniformizerIdeal (F.restrictSubalgebra A) e' QF y' W' a₀ := by
  obtain ⟨-, -, ⟨hPL, het⟩, hli, ha1, ha2, ha3, -⟩ := h
  have hP : ∀ x ∈ monoidTermAlgebra (vk := F.valuation) e' QF y' W', functionFieldMap hU x ∈ monoidTermAlgebra (vk := L.valuation) e QL y W := by
    apply functionFieldMap_mem_of_mem_adjoin
    rintro x ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rw [functionFieldMap_monomialTerm hU e' e he]
      exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, (hQ1 q).1 hq, rfl⟩))
    · rw [hy]
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · rw [hW]
      exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hPF : monoidTermAlgebra (vk := F.valuation) e' QF y' W' ≤ F.restrictSubalgebra A := fun x hx => (functionFieldMap_mem_restrictSubalgebra_iff hU A x).1 (hPL (hP x hx))
  have gP : monoidTermAlgebra (vk := L.valuation) e QL y W =
      Algebra.adjoin L.valuation.integer (functionFieldMap hU '' (monoidTermAlgebra (vk := F.valuation) e' QF y' W' : Set F.FormField)) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · obtain ⟨c', q', hq', rfl⟩ := hQ2 q hq
        have h1 : monomialTerm e ((c' : L.E) * constantFieldMap hU q'.1, q'.2) = algebraMap L.valuation.integer L.FormField c' * functionFieldMap hU (monomialTerm e' q') := by
          rw [functionFieldMap_monomialTerm hU e' e he]
          unfold monomialTerm
          rw [map_mul, mul_assoc]
          rfl
        rw [h1]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨q', hq', rfl⟩)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨y' i, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)), hy i⟩
      · exact Algebra.subset_adjoin ⟨W' i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), hW i⟩
    · apply Algebra.adjoin_le
      rintro _ ⟨x, hx, rfl⟩
      exact hP x hx
  refine ⟨hch, hQ3, ⟨hPF, isEtaleInclusion_of_adjoin_functionFieldMap hI hld hU _ _ _ _ hPF hPL hP (fun x hx => (functionFieldMap_mem_restrictSubalgebra_iff hU A x).2 hx) gP hgen het⟩,
    ?_, (hQ1 a₀).2 ha1, fun h0 => ha2 (by show constantFieldMap hU a₀.1 = 0; rw [h0, map_zero]), ?_, hrad hPF⟩
  · have hel : ∀ i, functionFieldMap hU (Sum.elim y' W' i) = Sum.elim y W i := by
      rintro (i | i)
      · exact hy i
      · exact hW i
    have hv : ∀ t : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ),
        functionFieldMap hU (laurentMonomial e' t.1 * t.2.prod fun i n => Sum.elim y' W' i ^ n) =
          laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n := fun t => by
      rw [map_mul, map_finsuppProd, show functionFieldMap hU (laurentMonomial e' t.1) = laurentMonomial e t.1 from functionFieldMap_prod_zpow hU e' e he t.1]
      simp only [map_pow, hel]
    unfold LogMonomialsLinearIndependent at hli ⊢
    rw [linearIndependent_iff'] at hli ⊢
    intro s γ hs t ht
    refine (map_eq_zero (constantFieldMap hU)).1 (hli s (fun t => constantFieldMap hU (γ t)) ?_ t ht)
    have h1 := congrArg (functionFieldMap hU) hs
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, functionFieldMap_algebraMap, hv]
  · intro q hq hq0
    obtain ⟨n, hn⟩ := ha3 (constantFieldMap hU q.1, q.2) ((hQ1 q).1 hq) ((map_ne_zero (constantFieldMap hU)).2 hq0)
    refine ⟨n, (hQ1 _).2 ?_⟩
    have e1 : constantFieldMap hU (a₀.1 ^ n / q.1) = constantFieldMap hU a₀.1 ^ n / constantFieldMap hU q.1 := by rw [map_div₀, map_pow]
    show (constantFieldMap hU (a₀.1 ^ n / q.1), n • a₀.2 - q.2) ∈ QL
    rw [e1]
    exact hn

end Desingularization.SemistableReduction.LevelIdeals.EtaleChartDescent
