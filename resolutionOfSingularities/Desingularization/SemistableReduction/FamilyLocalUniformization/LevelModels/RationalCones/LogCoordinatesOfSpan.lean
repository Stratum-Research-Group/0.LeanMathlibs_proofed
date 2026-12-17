import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.AevalCongruence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.TranscendenceDegreeLevel
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem levelForm_snoc {r m : ℕ} (τ : Fin m → Fin r → ℤ) (s : Fin m) (a : Fin r → ℤ) (n : ℤ) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (Fin.snoc (α := fun _ => ℤ) a n) = n + ∑ i, a i * τ s i := by
  simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm]

theorem monomialTerm_eq_mul (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (c : g.Eb) (a : Fin r → ℤ) (n : ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (c, a) = algebraMap g.Eb K (c / L.ϖ ^ n) *
      L.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ (Fin.snoc (α := fun _ => ℤ) a n : Fin (r + 1) → ℤ) i : L.formFieldˣ) : L.formField) := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_levelCoordinates_zpow]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (zpow_ne_zero _ L.ne)]

theorem hasLogCoordinates_of_nonUnits_eq_spanIn (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
    {r c d m : ℕ} (s0 : Fin m) (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (τ : Fin m → Fin r → ℤ)
    (y₁ : Fin c → L.formField) (W₁ : Fin d → L.formField)
    (hmaxl : Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) = Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R)
      ({f | ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, a ≠ 0 ∧ f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ a i : L.formFieldˣ) : L.formField)} ∪ Set.range y₁))
    (hres : Desingularization.LogRegularModels.IsResidueTranscendenceBasis (L.comapSubalgebra R) W₁)
    (hsep : ∀ f ∈ L.comapSubalgebra R, ∃ q : MvPolynomial (Option (Fin d)) kk,
      MvPolynomial.aeval (fun o => Option.elim o f W₁) q ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) ∧
      Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) (MvPolynomial.aeval (fun o => Option.elim o f W₁) (MvPolynomial.pderiv none q)))
    (hdim : Algebra.trdeg kk L.formField = (r + 1 + c + d : ℕ)) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R := by
  classical
  obtain ⟨M, hM⟩ := hI
  have hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := ⟨M, hM⟩
  have memM : ∀ x, x ∈ M ↔ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := fun x => by rw [← hM]; rfl
  let t : Fin m → Fin r → g.Ebˣ := fun s i => (Units.mk0 L.ϖ L.ne) ^ τ s i
  have htv : ∀ s i, ((t s i : g.Ebˣ) : g.Eb) = L.ϖ ^ τ s i := fun s i => by
    simp only [t, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have hτ : ∀ s i, g.vE (t s i : g.Eb) = g.vE L.ϖ ^ τ s i := fun s i => by rw [htv, map_zpow₀]
  have hpos : 0 < g.vE L.ϖ := by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact L.ne
  let mo : (Fin (r + 1) → ℤ) → L.formField := fun a => ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ a i : L.formFieldˣ) : L.formField)
  have hgenN : ∀ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, a ≠ 0 → mo a ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := fun a ha ha0 => by
    rw [hmaxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, ha0, rfl⟩)
  have hyN : ∀ i, y₁ i ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := fun i => by
    rw [hmaxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have hsharpQ : ∀ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, -a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ → a = 0 := by
    intro a ha hna
    by_contra ha0
    have h1 := hgenN a ha ha0
    have h2 := hgenN (-a) hna (neg_ne_zero.2 ha0)
    have h3 : mo a * mo (-a) = 1 := by
      show _ * _ = _
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_add, add_neg_cancel]; simp
    have h4 : (mo a)⁻¹ = mo (-a) := inv_eq_of_mul_eq_one_right h3
    exact h1.2 ⟨h1.1, Units.ne_zero _, by rw [h4]; exact h2.1⟩
  have hinvq : ∀ a : Fin (r + 1) → ℤ, ((L.ϖ ^ a (Fin.last r))⁻¹, -(fun i => a (Fin.castSucc i))) =
      (L.ϖ ^ (-a) (Fin.last r), fun i : Fin r => (-a) (Fin.castSucc i)) := fun a => by
    simp only [Pi.neg_apply, zpow_neg]; rfl
  have hW₁S : ∀ i, W₁ i ∈ L.comapSubalgebra R := fun i => by
    have := (hres.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)).1
    simpa using this
  have hsmallM : ∀ w ∈ Submodule.span R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smallConstants g K), w ∈ M := fun w hw => (memM w).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonunitsIn_of_mem_span_smallConstants R hV hI hw)
  have hMR : ∀ w ∈ M, w ∈ R := fun w hw => ((memM w).1 hw).1
  refine ⟨{
    r := r, c := c, d := d, m := m
    e := e
    t := t
    y := fun i => L.incl (y₁ i)
    W := fun i => L.incl (W₁ i)
    hor := fun h0 => absurd s0.2 (by omega)
    sharp := ?_
    maxl := ?_
    res := ⟨?_, ?_⟩
    sep := ?_
    dim := ?_
    bdry := ⟨g.π, g.π_ne, g.π_lt, ?_⟩ }, he, fun i => ⟨y₁ i, rfl⟩, fun i => ⟨W₁ i, rfl⟩, fun s a => ?_⟩
  · intro q hq hq1 hq'
    obtain ⟨n, hn1, hn2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_le_one_snoc_mem_levelMonoid L.toDiscretelyValuedSubfield t τ hτ s0 q.1 hq1 q.2 hq
    obtain ⟨n', hn1', hn2'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_le_one_snoc_mem_levelMonoid L.toDiscretelyValuedSubfield t τ hτ s0 q.1⁻¹ (inv_ne_zero hq1) (-q.2) hq'
    have h1 := hn2 s0
    have h2 := hn2' s0
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_snoc] at h1 h2
    have h3 : (0 : ℤ) ≤ n + n' := by
      have : ∑ i, (-q.2) i * τ s0 i = -∑ i, q.2 i * τ s0 i := by simp [Finset.sum_neg_distrib]
      rw [this] at h2; linarith
    have h4 : g.vE L.ϖ ^ (-(n + n')) ≤ 1 := by
      have h5 : g.vE (q.1 / L.ϖ ^ n) * g.vE (q.1⁻¹ / L.ϖ ^ n') = g.vE L.ϖ ^ (-(n + n')) := by
        rw [← map_mul, ← map_zpow₀]
        congr 1
        rw [zpow_neg, zpow_add₀ L.ne]; field_simp
      rw [← h5]; exact mul_le_one' hn1 hn1'
    have h6 : 0 ≤ -(n + n') := (zpow_le_one_iff_right_of_lt_one₀ hpos L.lt).1 h4
    have h7 : n' = -n := by omega
    have h8 : (Fin.snoc (α := fun _ => ℤ) (-q.2) n' : Fin (r + 1) → ℤ) = -(Fin.snoc (α := fun _ => ℤ) q.2 n) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [h7]
      · simp
    rw [h8] at hn2'
    have h9 := hsharpQ _ hn2 hn2'
    funext i
    have := congrFun h9 (Fin.castSucc i)
    simpa using this
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨x₀, hx₀, hw⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_nonUnits_sub_mem_span_smallConstants L R hV hP hI hx
      have hx' : x = (x - L.incl x₀) + L.incl x₀ := by ring
      rw [hx']
      refine Submodule.add_mem _ ?_ ?_
      · refine (Submodule.span_le).2 ?_ hw
        rintro _ ⟨c', hc', rfl⟩
        by_cases hc0 : c' = 0
        · rw [hc0, map_zero]; exact Submodule.zero_mem _
        · refine Submodule.subset_span (Or.inl ⟨(c', 0), ?_, hc0, ?_, ?_⟩)
          · intro s; simpa using hc'.le
          · intro h; have := h s0
            simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at this
            have h2 : 1 < (g.vE c')⁻¹ := (one_lt_inv₀ (by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact hc0)).2 hc'
            exact absurd this (not_le.2 h2)
          · simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]
      · rw [hmaxl] at hx₀
        clear hw hx' hx
        induction hx₀ using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩
          · refine Submodule.subset_span (Or.inl ⟨(L.ϖ ^ a (Fin.last r), fun i => a (Fin.castSucc i)),
              (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_polytopeMonoid_iff_mem_levelMonoid L.toDiscretelyValuedSubfield t τ hτ a).mpr ha, zpow_ne_zero _ L.ne, ?_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_levelCoordinates_zpow L e he a⟩)
            intro h
            rw [hinvq a] at h
            exact ha0 (hsharpQ a ha ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_polytopeMonoid_iff_mem_levelMonoid L.toDiscretelyValuedSubfield t τ hτ (-a)).mp h))
          · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul a b _ hb =>
          rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
          exact Submodule.smul_mem _ (⟨L.incl a, a.2⟩ : R) hb
    · rw [← hM]
      refine (Submodule.span_le (p := M)).2 ?_
      rintro f (⟨q, hq, hq1, hq', rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨n, hn1, hn2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_le_one_snoc_mem_levelMonoid L.toDiscretelyValuedSubfield t τ hτ s0 q.1 hq1 q.2 hq
        by_cases h0 : (Fin.snoc (α := fun _ => ℤ) q.2 n : Fin (r + 1) → ℤ) = 0
        · have hq2 : q.2 = 0 := by
            funext i; have := congrFun h0 (Fin.castSucc i); simpa using this
          have hlt : g.vE q.1 < 1 := by
            by_contra hge
            apply hq'
            intro s
            rw [hq2]
            simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀]
            exact inv_le_one_of_one_le₀ (not_lt.1 hge)
          have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = algebraMap g.Eb K q.1 := by
            unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm; rw [hq2]; simp
          rw [SetLike.mem_coe, this, memM]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonunitsIn_of_valuation_lt_one R hV hlt
        · have h1 := (memM _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_of_mem_nonUnits L R (hgenN _ hn2 h0))
          have h2 := M.smul_mem (⟨algebraMap g.Eb K (q.1 / L.ϖ ^ n), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ hn1⟩ : R) h1
          rw [Subalgebra.smul_def, smul_eq_mul] at h2
          have h3 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (q.1, q.2) := rfl
          rw [SetLike.mem_coe, h3, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialTerm_eq_mul L e he q.1 q.2 n]; exact h2
      · exact (memM _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_of_mem_nonUnits L R (hyN i))
  · intro P hPp
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.aeval_sub_reduceMvPolynomial_mem_nonunitsIn L R hV hI (fun i => L.incl (W₁ i)) W₁ (fun _ => rfl) hW₁S P hPp.1
    have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra L R (hres.1 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.reduceMvPolynomial_ne_zero P hPp))
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_sub_mem_nonunitsIn R hI ?_ h2 h1
    have := R.add_mem h1.1 h2.1
    rwa [sub_add_cancel] at this
  · intro f hf
    obtain ⟨f₀, hf₀, hw⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_comapSubalgebra_sub_mem_span_smallConstants L R hP hf
    obtain ⟨q₀, hq0, hqN⟩ := hres.2 f₀ hf₀
    refine ⟨MvPolynomial.map (algebraMap kk g.Eb) q₀, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isPrimitive_map q₀ hq0, ?_⟩
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonunitsIn_of_sub_mem_nonunitsIn R hI (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_of_mem_nonUnits L R hqN)
      ((memM _).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.aeval_elim_sub_embedding_aeval_mem L R M W₁ hW₁S hf hf₀ (hsmallM _ hw) q₀))
  · intro f hf
    obtain ⟨f₀, hf₀, hw⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_comapSubalgebra_sub_mem_span_smallConstants L R hP hf
    obtain ⟨q₀, hq1, hq2⟩ := hsep f₀ hf₀
    refine ⟨MvPolynomial.map (algebraMap kk g.Eb) q₀, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_coeff_map_le_one q₀, ?_, ?_⟩
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonunitsIn_of_sub_mem_nonunitsIn R hI (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_of_mem_nonUnits L R hq1)
        ((memM _).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.aeval_elim_sub_embedding_aeval_mem L R M W₁ hW₁S hf hf₀ (hsmallM _ hw) q₀))
    · rw [MvPolynomial.pderiv_map]
      have h1 := (memM _).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.aeval_elim_sub_embedding_aeval_mem L R M W₁ hW₁S hf hf₀ (hsmallM _ hw) (MvPolynomial.pderiv none q₀))
      have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra L R hq2
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_of_sub_mem_nonunitsIn R hI ?_ h2 h1
      have := R.add_mem h1.1 h2.1
      rwa [sub_add_cancel] at this
  · have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdegLevelEqSucc p kk g K L hF
    rw [hdim] at h1
    have h2 : ((r + c + d : ℕ) : Cardinal) + 1 = Algebra.trdeg g.Eb K + 1 := by
      rw [← h1]; push_cast; ring
    exact (Cardinal.add_one_inj.1 h2).symm
  · unfold Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    rw [Submodule.span_eq]
  · rw [htv]; exact zpow_mem L.mem _
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
