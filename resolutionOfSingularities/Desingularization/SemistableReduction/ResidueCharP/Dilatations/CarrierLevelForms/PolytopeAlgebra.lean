import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AdjoinedChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleOfUnramified
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonoidTermAlgebraNormality
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleOfRangeEq
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
open scoped NNReal BigOperators TensorProduct
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem inclusion_monomial (L : FunctionFieldFormOver g B K) {r : ℕ} (e : Fin r → L.FormFieldˣ) (a : Fin r → ℤ) :
    L.incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (inclUnits L e) a := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial
  have : (∏ i, inclUnits L e i ^ a i : Kˣ) = Units.map (L.incl : L.FormField →* K) (∏ i, e i ^ a i) := by
    rw [map_prod]; exact Finset.prod_congr rfl fun i _ => (map_zpow _ _ _).symm
  rw [this]; rfl

theorem inclusion_monomialTerm_inclUnits (L : FunctionFieldFormOver g B K) {r : ℕ} (e : Fin r → L.FormFieldˣ) (q : L.E × (Fin r → ℤ)) :
    L.incl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) (((q.1 : L.E) : g.Eb), q.2) := by
  show L.incl (algebraMap L.E L.FormField q.1 * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e q.2) = algebraMap g.Eb K _ * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (inclUnits L e) q.2
  rw [map_mul, L.compat, inclusion_monomial]

theorem algebraMap_valuedField_mem_of_valuation_le_one (T : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ T :=
  T.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem linearIndependent_inclusion (L : FunctionFieldFormOver g B K) {ι : Type*} (F : ι → L.FormField) (hF : LinearIndependent L.E F) :
    LinearIndependent g.Eb (fun i => L.incl (F i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hne
  let σ := s.equivFin
  have h1 : ∑ j : Fin s.card, algebraMap g.Eb K (c (σ.symm j)) * L.incl (F (σ.symm j)) = 0 := by
    rw [← hc, ← Finset.sum_coe_sort s]
    refine (Fintype.sum_equiv σ.symm _ _ fun j => ?_)
    rw [Algebra.smul_def]
  obtain ⟨e', he', ⟨j0, hj0⟩, hs⟩ := L.ld s.card (fun j => F (σ.symm j)) (fun j => c (σ.symm j)) h1 ⟨σ ⟨i, hi⟩, by simpa using hne⟩
  have h2 : ∑ j : Fin s.card, (⟨e' j, he' j⟩ : L.E) • F (σ.symm j) = 0 := by
    apply L.incl.injective
    rw [map_zero, map_sum, ← hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul, L.compat]
  have h3 : LinearIndependent L.E (fun j : Fin s.card => F (σ.symm j)) :=
    hF.comp (fun j => ((σ.symm j : s) : ι)) (fun a b hab => σ.symm.injective (Subtype.ext hab))
  have h4 := Fintype.linearIndependent_iff.1 h3 (fun j => (⟨e' j, he' j⟩ : L.E)) h2 j0
  exact hj0 (congrArg Subtype.val h4)

theorem logMonomialsLinearIndependent_inclusion (L : FunctionFieldFormOver g B K) {r s : ℕ} (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField) (Q' : Set (L.E × (Fin r → ℤ)))
    (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L.E) e Q' z (Fin.elim0 : Fin 0 → L.FormField)) (Q : Set (g.Eb × (Fin r → ℤ))) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := g.Eb) (inclUnits L e) Q (L.incl ∘ z) (Fin.elim0 : Fin 0 → K) := by
  have h1 := linearIndependent_inclusion L _ h
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent
  convert h1 using 2 with t
  rw [map_mul, inclusion_monomial, Finsupp.prod, Finsupp.prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]
  rcases i with i | i
  · rfl
  · exact i.elim0

noncomputable abbrev monoidPolynomialAlgebra (L : FunctionFieldFormOver g B K) {r s m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField) :
    Subalgebra g.vE.integer K :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := g.vE) (inclUnits L e) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) (L.incl ∘ z) (Fin.elim0 : Fin 0 → K)

theorem monoidTermAlgebra_le_restrictSubalgebra_polytopeAlgebra (L : FunctionFieldFormOver g B K) {r s m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField) :
    logChartAlgebra L t e z ≤ L.restrictSubalgebra (monoidPolynomialAlgebra L t e z) := by
  refine Algebra.adjoin_le ?_
  rintro x ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · show L.incl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) ∈ monoidPolynomialAlgebra L t e z
    rw [inclusion_monomialTerm_inclUnits]
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hq, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact i.elim0

theorem polytopeAlgebra_le_adjoinMonomials (L : FunctionFieldFormOver g B K) {A' : Subalgebra L.valuation.integer L.FormField} {r s m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ)
    (z : Fin s → L.FormField) (hPA : logChartAlgebra L t e z ≤ A') : monoidPolynomialAlgebra L t e z ≤ adjoinTermsChart L A' t e := by
  refine Algebra.adjoin_le ?_
  rintro x ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl ⟨z i, hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))), rfl⟩)
  · exact i.elim0

theorem isPolytopeMonoid_polytopeMonoid {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (hm : m = 0 → r = 0) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsPolytopeMonoid g.vE (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) :=
  ⟨m, t, hm, rfl⟩

theorem polytopeAlgebra_fg (L : FunctionFieldFormOver g B K) {r s m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (hm : m = 0 → r = 0) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField) :
    (monoidPolynomialAlgebra L t e z).FG := by
  obtain ⟨G, hG1, hG2⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.exists_finset_monomialTerm_generating Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated (inclUnits L e) (isPolytopeMonoid_polytopeMonoid t hm)
  have : monoidPolynomialAlgebra L t e z = Algebra.adjoin g.vE.integer ((G : Set K) ∪ Set.range (L.incl ∘ z)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro x ((⟨q, hq, rfl⟩ | hx) | ⟨i, rfl⟩)
      · exact hG2 _ (fun t ht => Algebra.subset_adjoin (Or.inl ht)) q hq
      · exact Algebra.subset_adjoin (Or.inr hx)
      · exact i.elim0
    · rintro x (hx | hx)
      · obtain ⟨q, hq, rfl⟩ := hG1 x hx
        exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
  rw [this]
  exact Subalgebra.fg_def.2 ⟨_, (Finset.finite_toSet G).union (Set.finite_range _), rfl⟩

theorem adjoinMonomials_fg (L : FunctionFieldFormOver g B K) {A' : Subalgebra L.valuation.integer L.FormField} (hA' : A'.FG) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (hm : m = 0 → r = 0)
    (e : Fin r → L.FormFieldˣ) : (adjoinTermsChart L A' t e).FG := by
  obtain ⟨G, hG1, hG2⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.exists_finset_monomialTerm_generating Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated (inclUnits L e) (isPolytopeMonoid_polytopeMonoid t hm)
  obtain ⟨s, hs⟩ := hA'
  refine Subalgebra.fg_def.2 ⟨L.incl '' (s : Set L.FormField) ∪ (G : Set K), ((Finset.finite_toSet s).image _).union (Finset.finite_toSet G),
    le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · rintro x (⟨w, hw, rfl⟩ | hx)
    · exact Algebra.subset_adjoin (Or.inl ⟨w, hs ▸ Algebra.subset_adjoin hw, rfl⟩)
    · obtain ⟨q, hq, rfl⟩ := hG1 x hx
      exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  · rintro x (⟨w, hw, rfl⟩ | ⟨q, hq, rfl⟩)
    · have hle : A' ≤ L.restrictSubalgebra (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField) ∪ (G : Set K))) := by
        rw [← hs]
        exact Algebra.adjoin_le fun t ht => Algebra.subset_adjoin (Or.inl ⟨t, ht, rfl⟩)
      exact hle hw
    · exact hG2 _ (fun t ht => Algebra.subset_adjoin (Or.inr ht)) q hq

theorem exists_eq_div_of_inclusion_mem (L : FunctionFieldFormOver g B K) {A' : Subalgebra L.valuation.integer L.FormField} (hA' : ∀ x : L.FormField, ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧ x = a / b)
    (A'' : Subalgebra g.vE.integer K) (hin : ∀ w ∈ A', L.incl w ∈ A'') (x : K) : ∃ u ∈ A'', ∃ w ∈ A'', w ≠ 0 ∧ x = u / w := by
  have h1 : ∀ f : L.FormField, ∃ u ∈ A'', ∃ w ∈ A'', w ≠ 0 ∧ L.incl f = u / w := by
    intro f
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA' f
    exact ⟨_, hin p hp, _, hin q hq, (map_ne_zero L.incl).2 hq0, map_div₀ _ _ _⟩
  have h2 : ∀ t : g.Eb, ∃ u ∈ A'', ∃ w ∈ A'', w ≠ 0 ∧ algebraMap g.Eb K t = u / w := by
    intro t
    rcases le_or_gt (g.vE t) 1 with ht | ht
    · exact ⟨_, algebraMap_valuedField_mem_of_valuation_le_one A'' ht, 1, A''.one_mem, one_ne_zero, (div_one _).symm⟩
    · have ht0 : t ≠ 0 := fun h0 => by rw [h0, map_zero] at ht; exact absurd ht (not_lt.2 zero_le)
      refine ⟨1, A''.one_mem, algebraMap g.Eb K t⁻¹, algebraMap_valuedField_mem_of_valuation_le_one A'' ?_, (map_ne_zero _).2 (inv_ne_zero ht0), ?_⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ ht.le
      · rw [map_inv₀, one_div, inv_inv]
  obtain ⟨n, cc, f, rfl⟩ := L.gen x
  refine Finset.sum_induction _ (fun z => ∃ u ∈ A'', ∃ w ∈ A'', w ≠ 0 ∧ z = u / w) ?_ ?_ ?_
  · rintro _ _ ⟨u, hu, w, hw, hw0, rfl⟩ ⟨u', hu', w', hw', hw0', rfl⟩
    exact ⟨u * w' + w * u', A''.add_mem (A''.mul_mem hu hw') (A''.mul_mem hw hu'), w * w', A''.mul_mem hw hw',
      mul_ne_zero hw0 hw0', div_add_div _ _ hw0 hw0'⟩
  · exact ⟨0, A''.zero_mem, 1, A''.one_mem, one_ne_zero, (zero_div _).symm⟩
  · intro i _
    obtain ⟨u, hu, w, hw, hw0, e1⟩ := h2 (cc i)
    obtain ⟨u', hu', w', hw', hw0', e2⟩ := h1 (f i)
    exact ⟨u * u', A''.mul_mem hu hu', w * w', A''.mul_mem hw hw', mul_ne_zero hw0 hw0', by rw [e1, e2, div_mul_div_comm]⟩

theorem exists_pow_div_mem_polytopeMonoid {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) {ϖ : g.Eb} (hϖ1 : g.vE ϖ < 1) (q : g.Eb × (Fin r → ℤ)) :
    ∃ n : ℕ, ((ϖ ^ n / q.1, n • (0 : Fin r → ℤ) - q.2) : g.Eb × (Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t := by
  obtain ⟨C, hCpos, hC⟩ : ∃ C : NNReal, 0 < C ∧ ∀ s, g.vE (q.1⁻¹ * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb)) ≤ C :=
    ⟨∑ s, g.vE (q.1⁻¹ * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb)) + 1, add_pos_of_nonneg_of_pos zero_le zero_lt_one,
      fun s => (Finset.single_le_sum (f := fun s => g.vE (q.1⁻¹ * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb)))
        (fun _ _ => zero_le) (Finset.mem_univ s)).trans le_self_add⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hCpos) hϖ1
  refine ⟨n, fun s => ?_⟩
  show g.vE (ϖ ^ n / q.1 * ((∏ i, t s i ^ (n • (0 : Fin r → ℤ) - q.2) i : g.Ebˣ) : g.Eb)) ≤ 1
  rw [smul_zero, zero_sub, div_eq_mul_inv, mul_assoc, map_mul, map_pow]
  calc g.vE ϖ ^ n * g.vE (q.1⁻¹ * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb)) ≤ C⁻¹ * C := mul_le_mul' hn.le (hC s)
    _ = 1 := inv_mul_cancel₀ hCpos.ne'
end
end Desingularization.SemistableReduction.LevelIdeals
